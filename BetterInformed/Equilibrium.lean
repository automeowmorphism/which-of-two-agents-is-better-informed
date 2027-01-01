module

public import BetterInformed.Identify

/-!
# Equilibria of the randomised rule

In an equilibrium, no agent gains by changing its strategy after a public history. Both agents can
secure the same value from every history on. So the outcome has this value almost surely.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter

namespace BetterInformed

variable {n : ℕ} {SD SA S : Type*} [MeasurableSpace SD] [MeasurableSpace SA] [MeasurableSpace S]
  {K : ℝ}

/-! ## Changing the strategy after a history -/

open Classical in
/-- Play like `σ` before `t₀`. From `t₀` on, play like `σ'` if the history lies in `H`, and like `σ`
otherwise. -/
def switch (t₀ : ℕ) {H : Set (Fin t₀ → Outcome n)} (hH : MeasurableSet H) (σ σ' : Strategy n S) :
    Strategy n S := fun t seen ↦
  if h : t < t₀ then σ t seen else
    ⟨fun p ↦ if (fun s : Fin t₀ ↦ p.1 ⟨s, s.2.trans_le (not_lt.1 h)⟩) ∈ H then
        (σ' t seen).val p else (σ t seen).val p, by
      refine Measurable.ite ?_ (σ' t seen).2 (σ t seen).2
      exact (show Measurable fun p : (Fin t → Outcome n) × (Fin (t + 1) → S × unitInterval) ↦
        fun s : Fin t₀ ↦ p.1 ⟨s, s.2.trans_le (not_lt.1 h)⟩ by fun_prop) hH⟩

open Classical in
lemma switch_apply {t₀ : ℕ} {H : Set (Fin t₀ → Outcome n)} (hH : MeasurableSet H)
    {σ σ' τ : Strategy n S} (o : ℕ → Outcome n) (hσ : ∀ t < t₀, σ t = τ t)
    (hτ : ∀ t, t₀ ≤ t → τ t = if (fun s : Fin t₀ ↦ o s) ∈ H then σ' t else σ t)
    (t : ℕ) (seen : Option (Fin n)) (x : Fin (t + 1) → S × unitInterval) :
    (switch t₀ hH σ σ' t seen).val (fun s ↦ o s, x) = (τ t seen).val (fun s ↦ o s, x) := by
  unfold switch
  split_ifs with h
  · rw [hσ t h]
  · rw [hτ t (not_lt.1 h)]
    dsimp only
    split_ifs <;> rfl

lemma play_congr_maker {order : MoveOrder} {maker maker' : Strategy n SD} {adviser : Strategy n SA}
    {ω : ℕ → Draw n SD SA}
    (h : ∀ t seen x, (maker t seen).val (fun s ↦ play order maker' adviser ω s, x) =
      (maker' t seen).val (fun s ↦ play order maker' adviser ω s, x)) :
    play order maker adviser ω = play order maker' adviser ω := by
  funext t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    have h1 : (fun s : Fin t ↦ play order maker adviser ω s) =
        fun s : Fin t ↦ play order maker' adviser ω s := funext fun s ↦ ih s s.2
    rw [play.eq_def order maker adviser ω t, play.eq_def order maker' adviser ω t]
    simp only [h1, h]

lemma play_congr_adviser {order : MoveOrder} {maker : Strategy n SD} {adviser adviser' : Strategy n SA}
    {ω : ℕ → Draw n SD SA}
    (h : ∀ t seen x, (adviser t seen).val (fun s ↦ play order maker adviser' ω s, x) =
      (adviser' t seen).val (fun s ↦ play order maker adviser' ω s, x)) :
    play order maker adviser ω = play order maker adviser' ω := by
  funext t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    have h1 : (fun s : Fin t ↦ play order maker adviser ω s) =
        fun s : Fin t ↦ play order maker adviser' ω s := funext fun s ↦ ih s s.2
    rw [play.eq_def order maker adviser ω t, play.eq_def order maker adviser' ω t]
    simp only [h1, h]

section

variable (order : MoveOrder) (adviser : Strategy n SA) {t₀ : ℕ}
  {H : Set (Fin t₀ → Outcome n)} (hH : MeasurableSet H) {σ σ' : Strategy n SD}
  (hσ : ∀ t < t₀, σ t = σ' t) (ω : ℕ → Draw n SD SA)

include hσ in
lemma play_history_maker (t : ℕ) (ht : t < t₀) : play order σ' adviser ω t = play order σ adviser ω t := by
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    have h1 : (fun s : Fin t ↦ play order σ' adviser ω s) = fun s : Fin t ↦ play order σ adviser ω s :=
      funext fun s ↦ ih s s.2 (by omega)
    rw [play.eq_def, play.eq_def]
    simp only [h1, hσ t ht]

include hσ in
lemma play_switch_maker_of_mem (h : (fun s : Fin t₀ ↦ play order σ adviser ω s) ∈ H) :
    play order (switch t₀ hH σ σ') adviser ω = play order σ' adviser ω := by
  classical
  have h1 : (fun s : Fin t₀ ↦ play order σ' adviser ω s) ∈ H := by
    rwa [funext fun s : Fin t₀ ↦ play_history_maker order adviser hσ ω s s.2]
  exact play_congr_maker fun t seen x ↦ switch_apply hH _ hσ (fun t _ ↦ by rw [ite_eq_left h1]) _ _ _

lemma play_switch_maker_of_notMem (h : (fun s : Fin t₀ ↦ play order σ adviser ω s) ∉ H) :
    play order (switch t₀ hH σ σ') adviser ω = play order σ adviser ω := by
  classical
  exact play_congr_maker fun t seen x ↦
    switch_apply hH _ (fun _ _ ↦ rfl) (fun t _ ↦ by rw [ite_eq_right h]) _ _ _

end

section

variable (order : MoveOrder) (maker : Strategy n SD) {t₀ : ℕ}
  {H : Set (Fin t₀ → Outcome n)} (hH : MeasurableSet H) {σ σ' : Strategy n SA}
  (hσ : ∀ t < t₀, σ t = σ' t) (ω : ℕ → Draw n SD SA)

include hσ in
lemma play_history_adviser (t : ℕ) (ht : t < t₀) : play order maker σ' ω t = play order maker σ ω t := by
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    have h1 : (fun s : Fin t ↦ play order maker σ' ω s) = fun s : Fin t ↦ play order maker σ ω s :=
      funext fun s ↦ ih s s.2 (by omega)
    rw [play.eq_def, play.eq_def]
    simp only [h1, hσ t ht]

include hσ in
lemma play_switch_adviser_of_mem (h : (fun s : Fin t₀ ↦ play order maker σ ω s) ∈ H) :
    play order maker (switch t₀ hH σ σ') ω = play order maker σ' ω := by
  classical
  have h1 : (fun s : Fin t₀ ↦ play order maker σ' ω s) ∈ H := by
    rwa [funext fun s : Fin t₀ ↦ play_history_adviser order maker hσ ω s s.2]
  exact play_congr_adviser fun t seen x ↦ switch_apply hH _ hσ (fun t _ ↦ by rw [ite_eq_left h1]) _ _ _

lemma play_switch_adviser_of_notMem (h : (fun s : Fin t₀ ↦ play order maker σ ω s) ∉ H) :
    play order maker (switch t₀ hH σ σ') ω = play order maker σ ω := by
  classical
  exact play_congr_adviser fun t seen x ↦
    switch_apply hH _ (fun _ _ ↦ rfl) (fun t _ ↦ by rw [ite_eq_right h]) _ _ _

end

/-! ## The payoff of the randomised rule -/

lemma measurable_lowerAverage {Ω : Type*} [MeasurableSpace Ω] {f : ℕ → Ω → ℝ}
    (hf : ∀ t, Measurable (f t)) : Measurable fun ω ↦ lowerAverage fun t ↦ f t ω :=
  Measurable.liminf fun _ ↦ (Finset.measurable_fun_sum _ fun t _ ↦ hf t).div_const _

lemma selectionProbability_eq (K : ℝ) (T : Set (ℕ → Outcome n)) (w : ℝ) (o : ℕ → Outcome n) :
    selectionProbability K T w o =
      T.indicator (fun _ ↦ 1 - w) o + w * unit K (longRunPayoff o) := rfl

lemma measurable_selectionProbability {T : Set (ℕ → Outcome n)} (hT : MeasurableSet T) (w : ℝ) :
    Measurable (selectionProbability K T w) := by
  have h1 : Measurable (longRunPayoff : (ℕ → Outcome n) → ℝ) :=
    measurable_lowerAverage fun t ↦ by fun_prop
  exact (measurable_const.indicator hT).add (((measurable_unit K).comp h1).const_mul w)

lemma selectionProbability_mem {T : Set (ℕ → Outcome n)} {w : ℝ} (h0 : 0 < w) (h1 : w < 1 / 2)
    (o : ℕ → Outcome n) : selectionProbability K T w o ∈ Set.Icc (0 : ℝ) 1 := by
  rw [selectionProbability_eq]
  have h2 := unit_nonneg K (longRunPayoff o)
  have h3 := unit_le_one K (longRunPayoff o)
  have h4 : w * unit K (longRunPayoff o) ≤ w := mul_le_of_le_one_right h0.le h3
  have h5 : 0 ≤ w * unit K (longRunPayoff o) := by positivity
  by_cases h : o ∈ T
  · rw [Set.indicator_of_mem h]; exact ⟨by linarith, by linarith⟩
  · rw [Set.indicator_of_notMem h]; exact ⟨by linarith, by linarith⟩

lemma lowerAverage_const (c : ℝ) : lowerAverage (fun _ ↦ c) = c := by
  unfold lowerAverage
  have h : (fun N : ℕ ↦ (∑ _t ∈ Finset.range N, c) / N) =ᶠ[atTop] fun _ ↦ c := by
    filter_upwards [eventually_gt_atTop 0] with N hN
    have : (N : ℝ) ≠ 0 := by positivity
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp
  rw [liminf_congr h, liminf_const]

lemma lowerAverage_mem (hK : 1 < K) {x : ℕ → ℝ} (hx : ∀ t, x t ∈ Set.Icc 1 K) :
    lowerAverage x ∈ Set.Icc 1 K := by
  constructor
  · have h := lowerAverage_mono (K := K) (x := fun _ ↦ 1) (fun _ ↦ ⟨le_rfl, hK.le⟩) hx
      fun δ hδ ↦ .of_forall fun t ↦ by
        have h1 : ∑ s ∈ Finset.range t, (1 : ℝ) ≤ ∑ s ∈ Finset.range t, x s :=
          Finset.sum_le_sum fun s _ ↦ (hx s).1
        have h2 : 0 ≤ δ * t := by positivity
        linarith
    rwa [lowerAverage_const] at h
  · have h := lowerAverage_mono (K := K) (y := fun _ ↦ K) hx (fun _ ↦ ⟨hK.le, le_rfl⟩)
      fun δ hδ ↦ .of_forall fun t ↦ by
        have h1 : ∑ s ∈ Finset.range t, x s ≤ ∑ s ∈ Finset.range t, K :=
          Finset.sum_le_sum fun s _ ↦ (hx s).2
        have h2 : 0 ≤ δ * t := by positivity
        linarith
    rwa [lowerAverage_const] at h

lemma unit_mono (hK : 1 < K) {x y : ℝ} (h : x ≤ y) : unit K x ≤ unit K y := by
  have hK' : 0 < K - 1 := by linarith
  unfold unit
  gcongr

variable {env : ℕ → Environment n SD SA} {order : MoveOrder} {maker : Strategy n SD}
  {adviser : Strategy n SA} {T : Set (ℕ → Outcome n)} {w : ℝ}

lemma integrable_selectionProbability (hT : MeasurableSet T) (h0 : 0 < w) (h1 : w < 1 / 2) :
    Integrable (fun ω ↦ selectionProbability K T w (play order maker adviser ω)) (gameLaw env) :=
  Integrable.of_bound ((measurable_selectionProbability hT w).comp
    (measurable_plays order maker adviser)).aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ by
      have h := selectionProbability_mem (K := K) (T := T) h0 h1 (play order maker adviser ω)
      rw [Real.norm_eq_abs, abs_of_nonneg h.1]
      exact h.2)

/-- A function on sequences with mean `c` on every event about finitely many terms is `c` almost
surely. -/
lemma ae_eq_of_histories {P : Measure (ℕ → Outcome n)} [IsProbabilityMeasure P]
    {f : (ℕ → Outcome n) → ℝ} (hf : Integrable f P) {c : ℝ}
    (h : ∀ (t₀ : ℕ) (H : Set (Fin t₀ → Outcome n)), MeasurableSet H →
      ∫ o in {o | (fun s : Fin t₀ ↦ o s) ∈ H}, (f o - c) ∂P = 0) : ∀ᵐ o ∂P, f o = c := by
  have hg : Integrable (fun o ↦ f o - c) P := hf.sub (integrable_const c)
  have hall : ∀ s, MeasurableSet s → ∫ o in s, (f o - c) ∂P = 0 := by
    intro s hs
    induction s, hs using MeasurableSpace.induction_on_inter
      (generateFrom_measurableCylinders (α := fun _ : ℕ ↦ Outcome n)).symm
      isPiSystem_measurableCylinders with
    | empty => simp
    | basic s hs =>
      obtain ⟨J, B, hB, rfl⟩ := (mem_measurableCylinders _).1 hs
      have hJ (i : J) : (i : ℕ) < J.sup id + 1 := Nat.lt_succ_of_le (Finset.le_sup (f := id) i.2)
      exact h (J.sup id + 1) ((fun q (i : J) ↦ q ⟨i, hJ i⟩) ⁻¹' B)
        ((show Measurable fun (q : Fin (J.sup id + 1) → Outcome n) (i : J) ↦ q ⟨i, hJ i⟩ by
          fun_prop) hB)
    | compl s hs ih =>
      have h1 := integral_add_compl hs hg
      have h2 := h 0 Set.univ .univ
      simp only [Set.mem_univ, Set.ofPred_true, setIntegral_univ] at h2
      rw [ih, h2, zero_add] at h1
      exact h1
    | iUnion s hd hs ih =>
      rw [integral_iUnion hs hd hg.integrableOn]
      simp [ih]
  have h1 := hg.ae_eq_zero_of_forall_setIntegral_eq_zero fun s hs _ ↦ hall s hs
  filter_upwards [h1] with o ho
  simpa [sub_eq_zero] using ho

/-! ## The value -/

open Classical in
/-- The value that both agents can secure. -/
def gameValue (K w : ℝ) (env : ℕ → Environment n SD SA) : ℝ :=
  (if Often env then 1 - w else 0) + w * unit K (lowerAverage fun t ↦ bestPayoff (env t) makerSignal)

variable [NeZero n]

lemma maker_secures (hn : 2 ≤ n) (hK : 1 < K) (henv : ∀ t, PayoffsInRange K (env t)) (h0 : 0 < w)
    (h1 : w < 1 / 2) (t₀ : ℕ) :
    ∃ R : Rule n SD, ∀ (σ : Strategy n SD) (order : MoveOrder) (adviser : Strategy n SA),
      ∀ᵐ ω ∂gameLaw env, gameValue K w env ≤
        selectionProbability K (test n K) w (play order (follow t₀ σ R) adviser ω) := by
  classical
  obtain ⟨R, hR⟩ := maker_wins hn hK henv t₀
  refine ⟨R, fun σ order adviser ↦ ?_⟩
  filter_upwards [hR σ order adviser] with ω hω
  rw [selectionProbability_eq, gameValue]
  have h2 := mul_le_mul_of_nonneg_left (unit_mono hK hω.2) h0.le
  refine add_le_add ?_ h2
  split_ifs with h
  · rw [Set.indicator_of_mem (hω.1 h)]
  · exact Set.indicator_nonneg (fun _ _ ↦ by linarith) _

lemma adviser_secures (hn : 2 ≤ n) (hK : 1 < K) (henv : ∀ t, PayoffsInRange K (env t)) (h0 : 0 < w)
    (h1 : w < 1 / 2) (t₀ : ℕ) (σ : Strategy n SA) (order : MoveOrder) (maker : Strategy n SD) :
    ∀ᵐ ω ∂gameLaw env, selectionProbability K (test n K) w
      (play order maker (follow t₀ σ (adviserPlan K env)) ω) ≤ gameValue K w env := by
  classical
  filter_upwards [adviser_wins hn hK henv t₀ σ order maker] with ω hω
  rw [selectionProbability_eq, gameValue]
  have h2 := mul_le_mul_of_nonneg_left (unit_mono hK hω.2) h0.le
  refine add_le_add ?_ h2
  split_ifs with h
  · exact Set.indicator_le_self' (fun _ _ ↦ by linarith) _
  · rw [Set.indicator_of_notMem (hω.1 h)]

omit [NeZero n] in
lemma le_value_of_ae {c : ℝ} (hT : MeasurableSet T) (h0 : 0 < w) (h1 : w < 1 / 2)
    (h : ∀ᵐ ω ∂gameLaw env, c ≤ selectionProbability K T w (play order maker adviser ω)) :
    c ≤ value K T w env order maker adviser := by
  have := integral_mono_ae (integrable_const c)
    (integrable_selectionProbability (K := K) (env := env) hT h0 h1) h
  unfold value
  simpa using this

omit [NeZero n] in
lemma value_le_of_ae {c : ℝ} (hT : MeasurableSet T) (h0 : 0 < w) (h1 : w < 1 / 2)
    (h : ∀ᵐ ω ∂gameLaw env, selectionProbability K T w (play order maker adviser ω) ≤ c) :
    value K T w env order maker adviser ≤ c := by
  have := integral_mono_ae (integrable_selectionProbability (K := K) (env := env) hT h0 h1)
    (integrable_const c) h
  unfold value
  simpa using this

theorem exists_equilibrium (hn : 2 ≤ n) (hK : 1 < K) (henv : ∀ t, PayoffsInRange K (env t))
    (h0 : 0 < w) (h1 : w < 1 / 2) (order : MoveOrder) :
    ∃ maker adviser, IsEquilibrium K (test n K) w env order maker adviser := by
  obtain ⟨R, hR⟩ := maker_secures hn hK henv h0 h1 0
  have h2 (adviser) := le_value_of_ae (K := K) measurableSet_test h0 h1
    (hR (constant SD 0) order adviser)
  have h3 (maker) := value_le_of_ae (K := K) measurableSet_test h0 h1
    (adviser_secures hn hK henv h0 h1 0 (constant SA 0) order maker)
  exact ⟨_, _, fun maker' ↦ (h3 maker').trans (h2 _), fun adviser' ↦ (h3 _).trans (h2 adviser')⟩

omit [NeZero n] in
/-- If a change after a history gives at least `c`, then an agent who cannot gain has at least `c`
after this history. -/
lemma le_setIntegral_of_switch {P : Measure (ℕ → Draw n SD SA)} [IsProbabilityMeasure P]
    {f f' g : (ℕ → Draw n SD SA) → ℝ} {E : Set (ℕ → Draw n SD SA)} (hE : MeasurableSet E)
    (hf : Integrable f P) (hf' : Integrable f' P) (hg : Integrable g P) {c : ℝ}
    (h1 : ∀ᵐ ω ∂P, c ≤ g ω) (h2 : ∀ ω ∈ E, f' ω = g ω) (h3 : ∀ ω ∉ E, f' ω = f ω)
    (h : ∫ ω, f' ω ∂P ≤ ∫ ω, f ω ∂P) : 0 ≤ ∫ ω in E, (f ω - c) ∂P := by
  rw [← integral_add_compl hE hf, ← integral_add_compl hE hf',
    setIntegral_congr_fun hE.compl (g := f) fun ω hω ↦ h3 ω hω,
    setIntegral_congr_fun hE (g := g) fun ω hω ↦ h2 ω hω] at h
  have h4 : ∫ ω in E, c ∂P ≤ ∫ ω in E, g ω ∂P :=
    integral_mono_ae (integrable_const _) hg.integrableOn (ae_restrict_of_ae h1)
  rw [integral_sub hf.integrableOn (integrable_const _)]
  linarith

theorem ae_eq_gameValue (hn : 2 ≤ n) (hK : 1 < K) (henv : ∀ t, PayoffsInRange K (env t))
    (h0 : 0 < w) (h1 : w < 1 / 2) (h : IsEquilibrium K (test n K) w env order maker adviser) :
    ∀ᵐ ω ∂gameLaw env,
      selectionProbability K (test n K) w (play order maker adviser ω) = gameValue K w env := by
  have hT : MeasurableSet (test n K) := measurableSet_test
  have hm := measurable_plays order maker adviser
  have hP : IsProbabilityMeasure ((gameLaw env).map (play order maker adviser)) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  have hi (maker : Strategy n SD) (adviser : Strategy n SA) :=
    integrable_selectionProbability (K := K) (env := env) (order := order) (maker := maker)
      (adviser := adviser) hT h0 h1
  have hf := (integrable_map_measure (μ := gameLaw env)
    (measurable_selectionProbability (K := K) hT w).aestronglyMeasurable hm.aemeasurable).2
      (hi maker adviser)
  refine ae_of_ae_map hm.aemeasurable (ae_eq_of_histories hf fun t₀ H hH ↦ ?_)
  have hE : MeasurableSet {o : ℕ → Outcome n | (fun s : Fin t₀ ↦ o s) ∈ H} :=
    (show Measurable fun (o : ℕ → Outcome n) (s : Fin t₀) ↦ o s by fun_prop) hH
  rw [setIntegral_map hE ((measurable_selectionProbability hT w).sub_const
    _).aestronglyMeasurable hm.aemeasurable]
  apply le_antisymm
  · have h2 := le_setIntegral_of_switch (hm hE) (hi maker adviser).neg
      (hi maker (switch t₀ hH adviser (follow t₀ adviser (adviserPlan K env)))).neg
      (hi maker (follow t₀ adviser (adviserPlan K env))).neg (c := -gameValue K w env)
      ((adviser_secures hn hK henv h0 h1 t₀ adviser order maker).mono fun ω hω ↦ neg_le_neg hω)
      (fun ω hω ↦ by
        simp only [Pi.neg_apply]
        rw [play_switch_adviser_of_mem order maker hH (fun t ht ↦ by
          funext seen; simp only [follow]; rw [ite_eq_left ht]) ω hω])
      (fun ω hω ↦ by
        simp only [Pi.neg_apply]
        rw [play_switch_adviser_of_notMem order maker hH ω hω])
      (by
        have h3 := h.2 (switch t₀ hH adviser (follow t₀ adviser (adviserPlan K env)))
        unfold value at h3
        simpa only [Pi.neg_apply, integral_neg, neg_le_neg_iff] using h3)
    have h3 (ω) : (-fun ω ↦ selectionProbability K (test n K) w (play order maker adviser ω)) ω -
        -gameValue K w env = -(selectionProbability K (test n K) w (play order maker adviser ω) -
          gameValue K w env) := by
      simp only [Pi.neg_apply]; ring
    simp only [h3, integral_neg] at h2
    exact neg_nonneg.1 h2
  · obtain ⟨R, hR⟩ := maker_secures hn hK henv h0 h1 t₀
    exact le_setIntegral_of_switch (hm hE) (hi maker adviser)
      (hi (switch t₀ hH maker (follow t₀ maker R)) adviser)
      (hi (follow t₀ maker R) adviser) (hR maker order adviser)
      (fun ω hω ↦ by
        rw [play_switch_maker_of_mem order adviser hH (fun t ht ↦ by
          funext seen; simp only [follow]; rw [ite_eq_left ht]) ω hω])
      (fun ω hω ↦ by rw [play_switch_maker_of_notMem order adviser hH ω hω]) (h.1 _)

omit [NeZero n] in
lemma not_both_win (h : MakerWins T env) (h' : AdviserWins T env) : False := by
  obtain ⟨maker, h⟩ := h
  obtain ⟨adviser, h'⟩ := h'
  obtain ⟨ω, h1, h2⟩ := ((h .simultaneous adviser).and (h' .simultaneous maker)).exists
  exact h2 h1

theorem equilibrium_good (hn : 2 ≤ n) (hK : 1 < K) (henv : ∀ t, PayoffsInRange K (env t))
    (h0 : 0 < w) (h1 : w < 1 / 2) (h : IsEquilibrium K (test n K) w env order maker adviser) :
    ∀ᵐ ω ∂gameLaw env,
      (Often env → play order maker adviser ω ∈ test n K) ∧
      (¬Often env → play order maker adviser ω ∉ test n K) ∧
      longRunPayoff (play order maker adviser ω) =
        lowerAverage fun t ↦ bestPayoff (env t) makerSignal := by
  classical
  filter_upwards [ae_eq_gameValue hn hK henv h0 h1 h,
    ae_payoffs_mem (order := order) (maker := maker) (adviser := adviser) henv] with ω h2 h3
  set o := play order maker adviser ω with ho
  rw [selectionProbability_eq, gameValue] at h2
  have hu (x : ℝ) : 0 ≤ w * unit K x ∧ w * unit K x ≤ w :=
    ⟨mul_nonneg h0.le (unit_nonneg K x), mul_le_of_le_one_right h0.le (unit_le_one K x)⟩
  have h4 := hu (longRunPayoff o)
  have h5 := hu (lowerAverage fun t ↦ bestPayoff (env t) makerSignal)
  have h6 : Often env ↔ o ∈ test n K := by
    by_cases h6 : Often env <;> by_cases h7 : o ∈ test n K
    · exact iff_of_true h6 h7
    · rw [Set.indicator_of_notMem h7, ite_eq_left h6] at h2; linarith
    · rw [Set.indicator_of_mem h7, ite_eq_right h6] at h2; linarith
    · exact iff_of_false h6 h7
  refine ⟨h6.1, fun h ↦ mt h6.2 h, ?_⟩
  have h7 : unit K (longRunPayoff o) =
      unit K (lowerAverage fun t ↦ bestPayoff (env t) makerSignal) := by
    refine mul_left_cancel₀ h0.ne' ?_
    by_cases h7 : Often env
    · rw [Set.indicator_of_mem (h6.1 h7), ite_eq_left h7] at h2; linarith
    · rw [Set.indicator_of_notMem (mt h6.2 h7), ite_eq_right h7] at h2; linarith
  have hK' : K - 1 ≠ 0 := by linarith
  have h8 : longRunPayoff o ∈ Set.Icc 1 K := lowerAverage_mem hK h3
  rw [unit_eq hK h8, unit_eq hK (lowerAverage_mem hK fun t ↦
    bestPayoff_mem (henv t) measurable_makerSignal), div_left_inj₀ hK'] at h7
  exact sub_left_injective h7

end BetterInformed

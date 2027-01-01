module

public import BetterInformed.Play

/-!
# One examination

A question asks the maker or the adviser whether the mean of arm `i`, given the agent's signal, is
below a threshold `c`. The answer is given through the choice of an arm and is scored.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter
open scoped Classical

namespace BetterInformed

variable {n : ℕ} {SD SA S R : Type*} [MeasurableSpace SD] [MeasurableSpace SA] [MeasurableSpace S]
  [MeasurableSpace R]

lemma indicator_preimage {α β : Type*} (f : α → ℝ) (g : α → β) (p : β → Prop) (x : α) :
    (g ⁻¹' {s | p s}).indicator f x = if p (g x) then f x else 0 := rfl

/-- The payoff, rescaled from `[1, K]` to `[0, 1]`. -/
def unit (K x : ℝ) : ℝ := max 0 (min 1 ((x - 1) / (K - 1)))

lemma unit_nonneg (K x : ℝ) : 0 ≤ unit K x := le_max_left _ _

lemma unit_le_one (K x : ℝ) : unit K x ≤ 1 := max_le zero_le_one (min_le_left _ _)

lemma measurable_unit (K : ℝ) : Measurable (unit K) := by unfold unit; fun_prop

lemma unit_eq {K x : ℝ} (hK : 1 < K) (hx : x ∈ Set.Icc 1 K) : unit K x = (x - 1) / (K - 1) := by
  have h : 0 < K - 1 := by linarith
  rw [unit, min_eq_right ((div_le_one h).2 (by linarith [hx.2])),
    max_eq_right (div_nonneg (by linarith [hx.1]) h.le)]

/-- The score of the question to the maker about arm `i` and threshold `c`. -/
def makerScore (K : ℝ) (i : Fin n) (c : ℝ) (o : Outcome n) : ℝ :=
  if o.1 = i then c - unit K o.2.2 else 0

/-- The score of the question to the adviser about arm `i` and threshold `c`. -/
def adviserScore (K : ℝ) (i : Fin n) (c : ℝ) (o : Outcome n) : ℝ :=
  if o.1 = i then if o.2.1 = i then -(c - unit K o.2.2) else 0 else -1

/-- The expected score that an agent with this signal can reach in a question. -/
def examValue (K : ℝ) (μ : Environment n SD SA) (signal : State n SD SA → S) (i : Fin n)
    (c : ℝ) : ℝ :=
  ∫ x, max 0 (c - (posteriorMean μ signal i x - 1) / (K - 1)) ∂(μ : Measure (State n SD SA))

variable {K : ℝ} {μ : Environment n SD SA}

lemma PayoffsInRange.integrable (hμ : PayoffsInRange K μ) (i : Fin n) :
    Integrable (fun x : State n SD SA ↦ x.1 i) (μ : Measure (State n SD SA)) := by
  refine Integrable.of_bound (by fun_prop) (max |1| |K|) ?_
  filter_upwards [hμ] with x hx
  exact abs_le_max_abs_abs (hx i).1 (hx i).2

/-- There is a measurable function of the signal that gives the posterior mean. -/
lemma exists_mean (μ : Environment n SD SA) (signal : State n SD SA → S) (i : Fin n) :
    ∃ g : S → ℝ, Measurable g ∧ ∀ x, posteriorMean μ signal i x = g (signal x) := by
  obtain ⟨g, hg, h⟩ := (stronglyMeasurable_condExp (m := MeasurableSpace.comap signal inferInstance)
    (μ := (μ : Measure (State n SD SA))) (f := fun x : State n SD SA ↦ x.1 i)).measurable
    |>.exists_eq_measurable_comp
  exact ⟨g, hg, fun x ↦ congrFun h x⟩

/-- The posterior mean as a function of the signal. -/
def meanOf (μ : Environment n SD SA) (signal : State n SD SA → S) (i : Fin n) : S → ℝ :=
  (exists_mean μ signal i).choose

lemma measurable_meanOf (μ : Environment n SD SA) (signal : State n SD SA → S) (i : Fin n) :
    Measurable (meanOf μ signal i) := (exists_mean μ signal i).choose_spec.1

lemma posteriorMean_eq (μ : Environment n SD SA) (signal : State n SD SA → S) (i : Fin n)
    (x : State n SD SA) : posteriorMean μ signal i x = meanOf μ signal i (signal x) :=
  (exists_mean μ signal i).choose_spec.2 x

lemma posteriorMean_mem (hμ : PayoffsInRange K μ) {signal : State n SD SA → S}
    (hs : Measurable signal) (i : Fin n) :
    ∀ᵐ x ∂(μ : Measure (State n SD SA)), posteriorMean μ signal i x ∈ Set.Icc 1 K := by
  have hm : MeasurableSpace.comap signal inferInstance ≤
      (inferInstance : MeasurableSpace (State n SD SA)) := hs.comap_le
  have h1 := condExp_mono (m := MeasurableSpace.comap signal inferInstance)
    (integrable_const (1 : ℝ)) (hμ.integrable i) (by filter_upwards [hμ] with x hx using (hx i).1)
  have h2 := condExp_mono (m := MeasurableSpace.comap signal inferInstance)
    (hμ.integrable i) (integrable_const K) (by filter_upwards [hμ] with x hx using (hx i).2)
  rw [condExp_const hm] at h1 h2
  filter_upwards [h1, h2] with x h3 h4 using ⟨h3, h4⟩

/-- Averages over sets of signals do not change if the payoff is replaced by its posterior mean. -/
lemma integral_indicator_signal (hK : 1 < K) (hμ : PayoffsInRange K μ)
    {signal : State n SD SA → S} (hs : Measurable signal) (i : Fin n) (c : ℝ) {B : Set S}
    (hB : MeasurableSet B) :
    ∫ x in signal ⁻¹' B, (c - unit K (x.1 i)) ∂(μ : Measure (State n SD SA)) =
      ∫ x in signal ⁻¹' B, (c - (posteriorMean μ signal i x - 1) / (K - 1))
        ∂(μ : Measure (State n SD SA)) := by
  have h1 := setIntegral_condExp (m := MeasurableSpace.comap signal inferInstance) hs.comap_le
    (hμ.integrable i) (s := signal ⁻¹' B) ⟨B, hB, rfl⟩
  have h2 : ∫ x in signal ⁻¹' B, (c - unit K (x.1 i)) ∂(μ : Measure (State n SD SA)) =
      ∫ x in signal ⁻¹' B, (c - (x.1 i - 1) / (K - 1)) ∂(μ : Measure (State n SD SA)) := by
    refine setIntegral_congr_ae (hs hB) ?_
    filter_upwards [hμ] with x hx _
    rw [unit_eq hK (hx i)]
  have h3 (f : State n SD SA → ℝ) (hf : Integrable f (μ : Measure (State n SD SA))) :
      ∫ x in signal ⁻¹' B, (c - (f x - 1) / (K - 1)) ∂(μ : Measure (State n SD SA)) =
      ∫ x in signal ⁻¹' B, (c + 1 / (K - 1)) ∂(μ : Measure (State n SD SA)) -
        (∫ x in signal ⁻¹' B, f x ∂(μ : Measure (State n SD SA))) / (K - 1) := by
    rw [← integral_div, ← integral_sub (integrable_const _) (hf.integrableOn.div_const _)]
    congr 1; ext x; ring
  have h4 := h3 (posteriorMean μ signal i) integrable_condExp
  rw [h2, h3 _ (hμ.integrable i), h4]
  unfold posteriorMean
  rw [h1]

lemma integrable_max (_ : PayoffsInRange K μ) (signal : State n SD SA → S) (i : Fin n) (c : ℝ) :
    Integrable (fun x ↦ max 0 (c - (posteriorMean μ signal i x - 1) / (K - 1)))
      (μ : Measure (State n SD SA)) :=
  (integrable_const (0 : ℝ)).sup ((integrable_const c).sub
    ((integrable_condExp.sub (integrable_const 1)).div_const _))

/-- An agent who decides by its signal cannot get more than the value of the question. -/
lemma setIntegral_le_examValue (hK : 1 < K) (hμ : PayoffsInRange K μ)
    {signal : State n SD SA → S} (hs : Measurable signal) (i : Fin n) (c : ℝ) {B : Set S}
    (hB : MeasurableSet B) :
    ∫ x in signal ⁻¹' B, (c - unit K (x.1 i)) ∂(μ : Measure (State n SD SA)) ≤
      examValue K μ signal i c := by
  rw [integral_indicator_signal hK hμ hs i c hB]
  refine le_trans (setIntegral_mono_on (((integrable_const c).sub
    ((integrable_condExp.sub (integrable_const 1)).div_const _)).integrableOn)
    (integrable_max hμ signal i c).integrableOn (hs hB) fun x _ ↦ le_max_right _ _) ?_
  exact setIntegral_le_integral (integrable_max hμ signal i c) (ae_of_all _ fun x ↦ le_max_left _ _)

/-- The value is reached by the agent who answers according to its posterior mean. -/
lemma setIntegral_eq_examValue (hK : 1 < K) (hμ : PayoffsInRange K μ)
    {signal : State n SD SA → S} (hs : Measurable signal) (i : Fin n) (c : ℝ) {g : S → ℝ}
    (hg : Measurable g) (h : ∀ x, posteriorMean μ signal i x = g (signal x)) :
    ∫ x in signal ⁻¹' {s | (g s - 1) / (K - 1) < c}, (c - unit K (x.1 i))
      ∂(μ : Measure (State n SD SA)) = examValue K μ signal i c := by
  have hB : MeasurableSet {s | (g s - 1) / (K - 1) < c} :=
    measurableSet_lt (by fun_prop) measurable_const
  rw [integral_indicator_signal hK hμ hs i c hB, examValue, ← integral_indicator (hs hB)]
  congr 1
  ext x
  by_cases hx : (g (signal x) - 1) / (K - 1) < c
  · rw [indicator_preimage, ite_eq_left hx, h, max_eq_right (by linarith)]
  · rw [indicator_preimage, ite_eq_right hx, h, max_eq_left (by linarith)]

lemma measurable_makerSignal : Measurable (makerSignal : State n SD SA → SD) := by
  unfold makerSignal; fun_prop

lemma measurable_adviserSignal : Measurable (adviserSignal : State n SD SA → SA) := by
  unfold adviserSignal; fun_prop

/-! ## The mean score of an examination within the play -/

lemma measurable_makerScore (K : ℝ) (i : Fin n) (c : ℝ) :
    Measurable (makerScore K i c : Outcome n → ℝ) := by
  have := measurable_unit K
  exact Measurable.ite (measurable_fst (measurableSet_singleton i)) (by fun_prop) measurable_const

lemma measurable_adviserScore (K : ℝ) (i : Fin n) (c : ℝ) :
    Measurable (adviserScore K i c : Outcome n → ℝ) := by
  have := measurable_unit K
  exact Measurable.ite (measurable_fst (measurableSet_singleton i))
    (Measurable.ite ((measurable_fst.comp measurable_snd) (measurableSet_singleton i))
      (by fun_prop) measurable_const) measurable_const

lemma abs_makerScore_le {c : ℝ} (hc : c ∈ Set.Icc (0 : ℝ) 1) (i : Fin n) (o : Outcome n) :
    |makerScore K i c o| ≤ 1 := by
  have h1 := unit_nonneg K o.2.2
  have h2 := unit_le_one K o.2.2
  unfold makerScore
  split_ifs
  · exact abs_le.2 ⟨by linarith [hc.1], by linarith [hc.2]⟩
  · simp

lemma abs_adviserScore_le {c : ℝ} (hc : c ∈ Set.Icc (0 : ℝ) 1) (i : Fin n) (o : Outcome n) :
    |adviserScore K i c o| ≤ 1 := by
  have h1 := unit_nonneg K o.2.2
  have h2 := unit_le_one K o.2.2
  unfold adviserScore
  split_ifs
  · exact abs_le.2 ⟨by linarith [hc.2], by linarith [hc.1]⟩
  · simp
  · simp

/-- An integral over the state and the coins, estimated for each value of the coins. -/
lemma le_integral_draw {f : Draw n SD SA → ℝ} (hf : Measurable f) {C b : ℝ} (hC : ∀ x, |f x| ≤ C)
    (hb : ∀ z, b ≤ ∫ x, f (x, z) ∂(μ : Measure (State n SD SA))) : b ≤ ∫ x, f x ∂drawLaw μ := by
  have hi : Integrable f (drawLaw μ) :=
    Integrable.of_bound hf.aestronglyMeasurable C (ae_of_all _ hC)
  rw [integral_prod_symm _ hi]
  calc b = ∫ _ : unitInterval × unitInterval, b ∂(volume.prod volume) := by simp
    _ ≤ _ := integral_mono (integrable_const _) hi.integral_prod_right hb

lemma integral_draw_le {f : Draw n SD SA → ℝ} (hf : Measurable f) {C b : ℝ} (hC : ∀ x, |f x| ≤ C)
    (hb : ∀ z, ∫ x, f (x, z) ∂(μ : Measure (State n SD SA)) ≤ b) : ∫ x, f x ∂drawLaw μ ≤ b := by
  have h := le_integral_draw (μ := μ) hf.neg (b := -b) (C := C) (by simpa using hC)
    (fun z ↦ by simpa [integral_neg] using hb z)
  simp only [Pi.neg_apply, integral_neg] at h
  linarith

variable {order : MoveOrder} {maker : Strategy n SD} {adviser : Strategy n SA} {t : ℕ}
  {ω : ℕ → Draw n SD SA}

lemma measurable_play_update (order : MoveOrder) (maker : Strategy n SD) (adviser : Strategy n SA)
    (t : ℕ) (ω : ℕ → Draw n SD SA) :
    Measurable fun x ↦ play order maker adviser (Function.update ω t x) t :=
  (measurable_play order maker adviser t).comp (measurable_update ω)

lemma play_update_payoff (x : Draw n SD SA) :
    (play order maker adviser (Function.update ω t x) t).2.2 =
      x.1.1 (play order maker adviser (Function.update ω t x) t).1 := by
  rw [play_payoff, Function.update_self]

/-- The maker answers its own question by its posterior mean. -/
lemma maker_makerScore (hK : 1 < K) (hμ : PayoffsInRange K μ) {i : Fin n} {c : ℝ}
    (hc : c ∈ Set.Icc (0 : ℝ) 1) {g : SD → ℝ} (hg : Measurable g)
    (h : ∀ x, posteriorMean μ makerSignal i x = g (makerSignal x))
    (hd : ∀ x, (play order maker adviser (Function.update ω t x) t).1 = i ↔
      (g x.1.2.1 - 1) / (K - 1) < c) :
    examValue K μ makerSignal i c ≤
      ∫ x, makerScore K i c (play order maker adviser (Function.update ω t x) t) ∂drawLaw μ := by
  refine le_integral_draw (C := 1) ((measurable_makerScore K i c).comp
    (measurable_play_update order maker adviser t ω)) (fun x ↦ abs_makerScore_le hc _ _)
    fun z ↦ le_of_eq ?_
  rw [← setIntegral_eq_examValue hK hμ measurable_makerSignal i c hg h, ← integral_indicator]
  swap
  · exact measurable_makerSignal (measurableSet_lt (by fun_prop) measurable_const)
  congr 1
  ext x
  have h1 := hd (x, z)
  dsimp only [Function.comp_apply]
  unfold makerScore
  rw [play_update_payoff]
  by_cases h2 : (g (makerSignal x) - 1) / (K - 1) < c
  · rw [indicator_preimage, ite_eq_left h2]
    simp only [h1.2 h2, ite_true]
  · rw [indicator_preimage, ite_eq_right h2]
    simp only [mt h1.1 h2, ite_false]

/-- In a question to the adviser, the maker always chooses the arm that is asked. -/
lemma maker_adviserScore (hK : 1 < K) (hμ : PayoffsInRange K μ) {i : Fin n} {c : ℝ}
    (hc : c ∈ Set.Icc (0 : ℝ) 1)
    (hd : ∀ x, (play order maker adviser (Function.update ω t x) t).1 = i) :
    -examValue K μ adviserSignal i c ≤
      ∫ x, adviserScore K i c (play order maker adviser (Function.update ω t x) t) ∂drawLaw μ := by
  obtain ⟨f, hf, ha⟩ := exists_adviser_response order maker adviser t ω hd
  refine le_integral_draw (C := 1) ((measurable_adviserScore K i c).comp
    (measurable_play_update order maker adviser t ω)) (fun x ↦ abs_adviserScore_le hc _ _)
    fun z ↦ ?_
  have hB : MeasurableSet {s | f (s, z.2) = i} :=
    (hf.comp measurable_prodMk_right) (measurableSet_singleton i)
  have h1 := setIntegral_le_examValue hK hμ measurable_adviserSignal i c hB
  rw [← integral_indicator (measurable_adviserSignal hB)] at h1
  rw [neg_le, ← integral_neg]
  refine le_trans (le_of_eq ?_) h1
  congr 1
  ext x
  dsimp only [Function.comp_apply]
  unfold adviserScore
  rw [play_update_payoff, ha, hd, ite_eq_left rfl]
  rw [show f ((x, z).1.2.2, (x, z).2.2) = f (adviserSignal x, z.2) from rfl]
  by_cases h2 : f (adviserSignal x, z.2) = i
  · rw [indicator_preimage, ite_eq_left h2]
    simp only [h2, ite_true, neg_neg]
  · rw [indicator_preimage, ite_eq_right h2]
    simp only [h2, ite_false, neg_zero]

/-- The adviser answers its own question by its posterior mean. -/
lemma adviser_adviserScore (hK : 1 < K) (hμ : PayoffsInRange K μ) {i : Fin n} {c : ℝ}
    (hc : c ∈ Set.Icc (0 : ℝ) 1) {g : SA → ℝ} (hg : Measurable g)
    (h : ∀ x, posteriorMean μ adviserSignal i x = g (adviserSignal x))
    (ha : ∀ x, (play order maker adviser (Function.update ω t x) t).2.1 = i ↔
      (g x.1.2.2 - 1) / (K - 1) < c) :
    ∫ x, adviserScore K i c (play order maker adviser (Function.update ω t x) t) ∂drawLaw μ ≤
      -examValue K μ adviserSignal i c := by
  have hm := (measurable_adviserScore K i c).comp (measurable_play_update order maker adviser t ω)
  refine integral_draw_le (C := 1) hm (fun x ↦ abs_adviserScore_le hc _ _) fun z ↦ ?_
  have hB : MeasurableSet {s | (g s - 1) / (K - 1) < c} :=
    measurableSet_lt (by fun_prop) measurable_const
  rw [← setIntegral_eq_examValue hK hμ measurable_adviserSignal i c hg h,
    ← integral_indicator (measurable_adviserSignal hB), le_neg, ← integral_neg]
  have hu := measurable_unit K
  refine integral_mono ?_ ?_ fun x ↦ ?_
  · refine Integrable.of_bound (C := 1) (Measurable.aestronglyMeasurable ?_) (ae_of_all _ ?_)
    · exact Measurable.indicator (by fun_prop) (measurable_adviserSignal hB)
    · intro x
      have h1 := unit_nonneg K (x.1 i)
      have h2 := unit_le_one K (x.1 i)
      rw [Real.norm_eq_abs, Set.indicator_apply]
      split_ifs
      · exact abs_le.2 ⟨by linarith [hc.1], by linarith [hc.2]⟩
      · simp
  · refine Integrable.of_bound (C := 1) (hm.comp measurable_prodMk_right).neg.aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    rw [norm_neg]
    exact abs_adviserScore_le hc _ _
  · have h1 := ha (x, z)
    have h3 := unit_nonneg K (x.1 i)
    dsimp only [Function.comp_apply]
    unfold adviserScore
    rw [play_update_payoff]
    by_cases h2 : (g (adviserSignal x) - 1) / (K - 1) < c
    · rw [indicator_preimage, ite_eq_left h2]
      split_ifs with h4 h5
      · simp only [h4, neg_neg]; exact le_rfl
      · exact absurd (h1.2 h2) h5
      · linarith [hc.2]
    · rw [indicator_preimage, ite_eq_right h2]
      split_ifs with h4 h5
      · exact absurd (h1.1 h5) h2
      · simp
      · norm_num

/-- In a question to the maker, the adviser names a constant arm. -/
lemma adviser_makerScore (hK : 1 < K) (hμ : PayoffsInRange K μ) {i a : Fin n} {c : ℝ}
    (hc : c ∈ Set.Icc (0 : ℝ) 1)
    (ha : ∀ x, (play order maker adviser (Function.update ω t x) t).2.1 = a) :
    ∫ x, makerScore K i c (play order maker adviser (Function.update ω t x) t) ∂drawLaw μ ≤
      examValue K μ makerSignal i c := by
  obtain ⟨f, hf, hd⟩ := exists_maker_response order maker adviser t ω ha
  refine integral_draw_le (C := 1) ((measurable_makerScore K i c).comp
    (measurable_play_update order maker adviser t ω)) (fun x ↦ abs_makerScore_le hc _ _)
    fun z ↦ ?_
  have hB : MeasurableSet {s | f (s, z.1) = i} :=
    (hf.comp measurable_prodMk_right) (measurableSet_singleton i)
  have h1 := setIntegral_le_examValue hK hμ measurable_makerSignal i c hB
  rw [← integral_indicator (measurable_makerSignal hB)] at h1
  refine le_trans (le_of_eq ?_) h1
  congr 1
  ext x
  dsimp only [Function.comp_apply]
  unfold makerScore
  rw [play_update_payoff, hd]
  rw [show f ((x, z).1.2.1, (x, z).2.1) = f (makerSignal x, z.1) from rfl]
  by_cases h2 : f (makerSignal x, z.1) = i
  · rw [indicator_preimage, ite_eq_left h2]
    simp only [h2, ite_true]
  · rw [indicator_preimage, ite_eq_right h2]
    simp only [h2, ite_false]

end BetterInformed

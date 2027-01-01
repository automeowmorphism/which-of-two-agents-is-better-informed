module

public import BetterInformed.Adviser
public import BetterInformed.Schedule

/-!
# The strategy of the maker
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter

namespace BetterInformed

variable {n : ℕ} {SD SA : Type*} [MeasurableSpace SD] [MeasurableSpace SA] {K : ℝ} [NeZero n]

/-- The maker takes the arm with the largest posterior mean. -/
def greedyRule (env : ℕ → Environment n SD SA) : Rule n SD := fun t ↦
  ⟨fun p ↦ greedy (meanOf (env t) makerSignal) p.2,
    (measurable_greedy (measurable_meanOf _ _)).comp measurable_snd⟩

open Classical in
/-- The rule of the maker in part `j` of the schedule. -/
def partRule (K : ℝ) (env : ℕ → Environment n SD SA) (κ₀ : ℕ) (G a : ℕ → ℕ) (j : ℕ) :
    Rule n SD := fun t ↦
  if t < a j then
    if Marked G a j t then ⟨fun _ ↦ 1, measurable_const⟩ else greedyRule env t
  else if t < a j + runLen n (κ₀ + j) then ⟨fun _ ↦ 0, measurable_const⟩
  else if t = a j + runLen n (κ₀ + j) then ⟨fun _ ↦ 1, measurable_const⟩
  else ⟨fun p ↦ makerRule (k := κ₀ + j + 1) K (a j + runLen n (κ₀ + j) + 1) (κ₀ + j + 1)
      (nameLen n (κ₀ + j))
      (qValue K (env (a j + runLen n (κ₀ + j) + 1 + examDelay n (κ₀ + j))))
      (meanOf (env t) makerSignal) t p.1 p.2, measurable_makerRule (measurable_meanOf _ _) t⟩

open Classical in
/-- The rule of the maker. -/
def makerPlan (K : ℝ) (env : ℕ → Environment n SD SA) (κ₀ : ℕ) (G a : ℕ → ℕ) : Rule n SD :=
  fun t ↦ if h : ∃ j, G j ≤ t ∧ t < G (j + 1) then partRule K env κ₀ G a h.choose t else
    ⟨fun _ ↦ 0, measurable_const⟩

variable {env : ℕ → Environment n SD SA} {order : MoveOrder} {adviser : Strategy n SA}
  {σ : Strategy n SD} {κ₀ t₀ t : ℕ} {ω : ℕ → Draw n SD SA} {good : ℕ → Prop} {G a : ℕ → ℕ}

namespace Schedule

lemma action (h : Schedule n κ₀ t₀ good G a) {j : ℕ} (h1 : G j ≤ t) (h2 : t < G (j + 1)) :
    (play order (follow t₀ σ (makerPlan K env κ₀ G a)) adviser ω t).1 =
      (partRule K env κ₀ G a j t).val
        (cut t (play order (follow t₀ σ (makerPlan K env κ₀ G a)) adviser ω), (ω t).1.2.1) := by
  have h0 : t₀ ≤ t := (h.zero ▸ h.strictMono.monotone (Nat.zero_le j) : t₀ ≤ G j).trans h1
  have h3 : ∃ j, G j ≤ t ∧ t < G (j + 1) := ⟨j, h1, h2⟩
  have h4 : h3.choose = j := h.part_unique h3.choose_spec.1 h3.choose_spec.2 h1 h2
  rw [play_follow_maker h0]
  unfold makerPlan
  rw [dite_eq_left h3, h4]

lemma isBlock_play (hn : 2 ≤ n) (h : Schedule n κ₀ t₀ good G a) (h₀ : t₀ < runLen n κ₀) (j : ℕ) :
    IsBlock (κ₀ + j) (a j + runLen n (κ₀ + j) + 1)
      (play order (follow t₀ σ (makerPlan K env κ₀ G a)) adviser ω) := by
  have h10 := one_ne_zero_arm hn
  have hs := h.succ
  unfold blockLen at hs
  refine h.isBlock h₀ (fun j t h1 h2 h3 ↦ ?_) (fun j t h1 h2 ↦ ?_) (fun j ↦ ?_) j
  · rw [h.action h1 (h2.trans (h.lt_succ j)), partRule, ite_eq_left h2, ite_eq_left h3]
    exact h10
  · rw [h.action ((h.lt j).le.trans h1) (by have := hs j; omega), partRule,
      ite_eq_right (by omega), ite_eq_left h2]
  · rw [h.action (j := j) (by have := h.lt j; omega) (by have := hs j; omega), partRule,
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
    exact h10

/-- Every examination of a kind `κ ≥ κ₀` belongs to the schedule. -/
lemma exists_of_examAt (hn : 2 ≤ n) (h : Schedule n κ₀ t₀ good G a) (h₀ : t₀ < runLen n κ₀)
    {κ r : ℕ} (hκ : κ₀ ≤ κ)
    (he : ExamAt κ r t (play order (follow t₀ σ (makerPlan K env κ₀ G a)) adviser ω)) :
    ∃ j, κ = κ₀ + j ∧ r = a j + runLen n (κ₀ + j) + 1 ∧ t = r + examDelay n (κ₀ + j) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hκ
  exact ⟨j, rfl, he.1.unique (h.isBlock_play hn h₀ j), he.2⟩

lemma action_block (h : Schedule n κ₀ t₀ good G a) {j : ℕ}
    (h1 : a j + runLen n (κ₀ + j) + 1 ≤ t)
    (h2 : t ≤ a j + runLen n (κ₀ + j) + 1 + examDelay n (κ₀ + j)) :
    (play order (follow t₀ σ (makerPlan K env κ₀ G a)) adviser ω t).1 =
      makerRule (k := κ₀ + j + 1) K (a j + runLen n (κ₀ + j) + 1) (κ₀ + j + 1) (nameLen n (κ₀ + j))
        (qValue K (env (a j + runLen n (κ₀ + j) + 1 + examDelay n (κ₀ + j))))
        (meanOf (env t) makerSignal) t
        (cut t (play order (follow t₀ σ (makerPlan K env κ₀ G a)) adviser ω)) (ω t).1.2.1 := by
  have hs := h.succ j
  unfold blockLen at hs
  rw [h.action (j := j) (by have := h.lt j; omega) (by omega), partRule,
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

/-- The mean score of an examination is at least the mean value of the questions, up to rounding. -/
lemma le_examScore (hn : 2 ≤ n) (hK : 1 < K) (henv : ∀ t, PayoffsInRange K (env t))
    (h : Schedule n κ₀ t₀ good G a) (h₀ : t₀ < runLen n κ₀) {κ r : ℕ} (hκ : κ₀ ≤ κ)
    (he : ExamAt κ r t (play order (follow t₀ σ (makerPlan K env κ₀ G a)) adviser ω)) :
    meanValue K (env t) (κ + 1) - 2 / 2 ^ (κ + 1) ≤
      ∫ x, examScore K κ r (play order (follow t₀ σ (makerPlan K env κ₀ G a)) adviser
        (Function.update ω t x)) ∂drawLaw (env t) := by
  obtain ⟨j, rfl, hr, ht⟩ := h.exists_of_examAt hn h₀ hκ he
  have ht' := ht
  unfold examDelay at ht'
  rw [integral_examScore K he]
  have h1 := le_offset_of_rule (K := K) hn (V := qValue (k := κ₀ + j + 1) K (env t))
    (abs_qValue_le hK (henv t)) (f := meanOf (env 0) makerSignal)
    (o := play order (follow t₀ σ (makerPlan K env κ₀ G a)) adviser ω) (r := r) (w := κ₀ + j + 1)
    (g := nameLen n (κ₀ + j)) fun u hu1 hu2 ↦
      ⟨cut u (play order (follow t₀ σ (makerPlan K env κ₀ G a)) adviser ω), (ω u).1.2.1, by
      rw [h.action_block (j := j) (by omega) (by omega), ← hr, ← ht]
      simp only [makerRule]
      rw [ite_eq_left hu2, ite_eq_left hu2]⟩
  have h2 := qValue_le_integral hn hK (henv t) (measurable_meanOf _ makerSignal)
    (posteriorMean_eq (env t) makerSignal)
    (question n (κ₀ + j + 1) (play order (follow t₀ σ (makerPlan K env κ₀ G a)) adviser ω) r
      (κ₀ + j + 1) (nameLen n (κ₀ + j)))
    (order := order) (maker := follow t₀ σ (makerPlan K env κ₀ G a)) (adviser := adviser) (t := t)
    (ω := ω) fun x ↦ ?_
  · unfold meanValue
    push_cast at h1 ⊢
    linarith
  · rw [h.action_block (j := j) (by omega) (by omega), ← hr]
    simp only [makerRule]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), Function.update_self,
      question_congr (t := t) (by omega) fun s hs ↦ (cut_of_lt hs _).trans
        (update_play_past ω t x s hs)]

lemma tendsto_exams (hn : 2 ≤ n) (h : Schedule n κ₀ t₀ good G a) (h₀ : t₀ < runLen n κ₀) :
    Tendsto (exams (play order (follow t₀ σ (makerPlan K env κ₀ G a)) adviser ω)) atTop atTop := by
  classical
  refine tendsto_atTop_atTop_of_monotone (exams_mono _) fun J ↦ ⟨G J, ?_⟩
  induction J with
  | zero => exact Nat.zero_le _
  | succ j ih =>
    have h1 := h.lt j
    have h2 := h.succ j
    unfold blockLen at h2
    set o := play order (follow t₀ σ (makerPlan K env κ₀ G a)) adviser ω
    have h3 : IsExam (a j + runLen n (κ₀ + j) + 1 + examDelay n (κ₀ + j)) o :=
      ⟨_, _, h.isBlock_play hn h₀ j, rfl⟩
    have h4 := exams_succ o (a j + runLen n (κ₀ + j) + 1 + examDelay n (κ₀ + j))
    rw [ite_eq_left h3] at h4
    have h5 := exams_mono o
      (show G j ≤ a j + runLen n (κ₀ + j) + 1 + examDelay n (κ₀ + j) by omega)
    rw [show G (j + 1) = a j + runLen n (κ₀ + j) + 1 + examDelay n (κ₀ + j) + 1 by omega, h4]
    omega

/-- The maker passes the test if the examinations are in periods in which it is better. -/
lemma ae_mem_test (hn : 2 ≤ n) (hK : 1 < K) (henv : ∀ t, PayoffsInRange K (env t)) {ε : ℝ}
    (hε : 0 < ε) (h : Schedule n κ₀ t₀ (fun t ↦ ε ≤ advantage K (env t)) G a)
    (h₀ : t₀ < runLen n κ₀) (σ : Strategy n SD) (order : MoveOrder) (adviser : Strategy n SA) :
    ∀ᵐ ω ∂gameLaw env, play order (follow t₀ σ (makerPlan K env κ₀ G a)) adviser ω ∈ test n K := by
  have h1 := ae_scores_le (K := K) (env := env) (order := order)
    (maker := follow t₀ σ (makerPlan K env κ₀ G a))
    (adviser := adviser) (e := -1) (by simp) (J := κ₀)
    (B := fun κ t ↦ -(meanValue K (env t) (κ + 1) - 2 / 2 ^ (κ + 1))) fun ω t κ r he hκ ↦ by
      rw [integral_const_mul, neg_one_mul]
      exact neg_le_neg (h.le_examScore hn hK henv h₀ hκ he)
  filter_upwards [h1] with ω h1
  have hN := h.tendsto_exams (K := K) (env := env) (order := order) (σ := σ) (adviser := adviser)
    (ω := ω) hn h₀
  set o := play order (follow t₀ σ (makerPlan K env κ₀ G a)) adviser ω with ho
  have hN' : Tendsto (fun t ↦ (exams o t : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hN
  obtain ⟨J, hJ⟩ := exists_nat_ge (6 / ε)
  rw [div_le_iff₀ hε] at hJ
  obtain ⟨C, hC⟩ := exists_sum_le o (b := -(ε / 2))
    (f := fun s ↦ pick (fun κ r ↦ ExamAt κ r s o) s
      fun κ _ ↦ -(meanValue K (env s) (κ + 1) - 2 / 2 ^ (κ + 1))) (by
      filter_upwards [eventually_le_kind o J, eventually_le_kind o κ₀] with t h4 h5
      refine ⟨fun ⟨κ, r, he⟩ ↦ ?_, fun h ↦ (pick_eq_zero fun κ r h' ↦ h ⟨κ, r, h'⟩).le⟩
      rw [he.pick]
      have h7 : (J : ℝ) ≤ κ := by exact_mod_cast h4 κ r he
      have hgood : ε ≤ advantage K (env t) := by
        obtain ⟨j, h8, h9, h10⟩ := h.exists_of_examAt hn h₀ (h5 κ r he) he
        rw [h10, h9]
        exact h.good_exam j
      have h6 := (abs_le.1 (abs_meanValue_sub_le (k := κ + 1) (by omega : 0 < n) hK (henv t)
        (by omega))).1
      have h8 : 1 / (4 * ((κ + 1 : ℕ) : ℝ)) + 2 / 2 ^ (κ + 1) ≤ ε / 2 := by
        have h9 : ((κ + 1 : ℕ) : ℝ) ≤ 2 ^ (κ + 1) := by exact_mod_cast Nat.lt_two_pow_self.le
        have h10 : (0 : ℝ) < ((κ + 1 : ℕ) : ℝ) := by positivity
        calc _ ≤ 1 / ((κ + 1 : ℕ) : ℝ) + 2 / ((κ + 1 : ℕ) : ℝ) := by
              gcongr
              linarith
          _ = 3 / ((κ + 1 : ℕ) : ℝ) := by ring
          _ ≤ ε / 2 := by
              rw [div_le_iff₀ h10]
              push_cast
              nlinarith
      linarith)
  obtain ⟨q, hq⟩ := exists_nat_ge (8 / ε)
  rw [div_le_iff₀ hε] at hq
  refine ⟨hN, q, ?_⟩
  filter_upwards [hC, h1 hN (ε / 4) (by positivity), hN'.eventually_ge_atTop (8 * C / ε)]
    with t h2 h3 h4
  change boundSum _ o t ≤ _ at h2
  rw [div_le_iff₀ hε] at h4
  have h5 : ε / 8 * exams o t ≤ ∑ s ∈ Finset.range t, score K o s := by linarith
  calc (exams o t : ℝ) = 8 / ε * (ε / 8 * exams o t) := by field_simp
    _ ≤ (q + 1) * (ε / 8 * exams o t) := by
        gcongr
        rw [div_le_iff₀ hε]; linarith
    _ ≤ _ := by gcongr

end Schedule

omit [NeZero n] [MeasurableSpace SD] [MeasurableSpace SA] in
lemma count_le_card {I : ℕ → Set (ℕ → Draw n SD SA)} {t : ℕ} {ω : ℕ → Draw n SD SA}
    (s : Finset ℕ) (h : ∀ r < t, ω ∈ I r → r ∈ s) : count I t ω ≤ s.card := by
  classical
  unfold count
  refine Finset.card_le_card fun r hr ↦ ?_
  have h1 := Finset.mem_filter.1 hr
  exact h r (Finset.mem_range.1 h1.1) h1.2

/-- A maker who takes the best arm in most periods gets its best payoff in the long run. -/
lemma ae_le_longRunPayoff (hK : 1 < K) (henv : ∀ t, PayoffsInRange K (env t))
    {maker : Strategy n SD} (E : Set ℕ)
    (hE : ∀ δ > (0 : ℝ), ∀ᶠ t : ℕ in atTop, ∀ ω : ℕ → Draw n SD SA,
      (count (fun s ↦ {_ω : ℕ → Draw n SD SA | s ∈ E}) t ω : ℝ) ≤ δ * t)
    (h : ∀ t ∉ E, ∀ ω, (play order maker adviser ω t).1 =
      greedy (meanOf (env t) makerSignal) (ω t).1.2.1) :
    ∀ᵐ ω ∂gameLaw env, lowerAverage (fun t ↦ bestPayoff (env t) makerSignal) ≤
      longRunPayoff (play order maker adviser ω) := by
  have h2 := ae_payoffs_le (K := K) (env := env) (order := order) (maker := maker)
    (adviser := adviser) (e := -1) (by simp) (E := fun s ↦ {_ω | s ∈ E})
    (fun t ↦ MeasurableSet.const _) (fun t s ω x hts ↦ Iff.rfl)
    (fun t ↦ bestUnit_mem hK (henv t)) fun ω t ht ↦ by
      have h3 := integral_unit_play_eq (order := order) (maker := maker) (adviser := adviser)
        (t := t) (ω := ω) hK (henv t) fun x ↦ by
          rw [h t ht, Function.update_self]
      rw [integral_const_mul]
      linarith
  filter_upwards [h2, ae_payoffs_mem (order := order) (maker := maker) (adviser := adviser) henv]
    with ω h2 h3
  refine lowerAverage_mono (fun t ↦ bestPayoff_mem (henv t) measurable_makerSignal) h3
    fun δ hδ ↦ ?_
  have hK' : 0 < K - 1 := by linarith
  have hδ' : 0 < δ / (K - 1) / 2 := by positivity
  filter_upwards [h2 _ hδ', hE _ hδ'] with t h4 h5
  have h5 := h5 ω
  rw [sum_unit_eq hK h3, sum_bestUnit_eq hK]
  have h8 : ∑ s ∈ Finset.range t, bestUnit K (env s) ≤
      ∑ s ∈ Finset.range t, unit K (play order maker adviser ω s).2.2 + δ / (K - 1) * t := by
    linarith
  have h9 := mul_le_mul_of_nonneg_left h8 hK'.le
  have h10 : (K - 1) * (δ / (K - 1) * t) = δ * t := by field_simp
  rw [mul_add, h10] at h9
  linarith

lemma exists_le_advantage (hK : 1 < K) (h : Often env) :
    ∃ ε > 0, ∃ᶠ t in atTop, ε ≤ advantage K (env t) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  have hK' : 0 < K - 1 := by linarith
  obtain ⟨ε, hε, h⟩ := h
  refine ⟨ε / (4 * n * (K - 1) ^ 2), by positivity, h.mono fun t ht ↦ ?_⟩
  unfold advantage
  gcongr
  linarith

/-- The maker is selected if it is often better, and it gets at least its best payoff in the long
run. This holds from every period `t₀` on. -/
theorem maker_wins (hn : 2 ≤ n) (hK : 1 < K) (henv : ∀ t, PayoffsInRange K (env t)) (t₀ : ℕ) :
    ∃ R : Rule n SD, ∀ (σ : Strategy n SD) (order : MoveOrder) (adviser : Strategy n SA),
      ∀ᵐ ω ∂gameLaw env, (Often env → play order (follow t₀ σ R) adviser ω ∈ test n K) ∧
        lowerAverage (fun t ↦ bestPayoff (env t) makerSignal) ≤
          longRunPayoff (play order (follow t₀ σ R) adviser ω) := by
  classical
  by_cases hoften : Often env
  · obtain ⟨ε, hε, h⟩ := exists_le_advantage hK hoften
    obtain ⟨G, a, h⟩ := exists_schedule n t₀ t₀ h
    refine ⟨makerPlan K env t₀ G a, fun σ order adviser ↦ ?_⟩
    have h1 := h.ae_mem_test hn hK henv hε (lt_runLen t₀) σ order adviser
    have h2 := ae_le_longRunPayoff (order := order) (adviser := adviser)
      (maker := follow t₀ σ (makerPlan K env t₀ G a)) hK henv {t | ¬Free G a t} (fun δ hδ ↦ by
        filter_upwards [h.eventually_busy_le hδ] with t ht ω
        have h3 : count (fun s ↦ {_ω : ℕ → Draw n SD SA | s ∈ {t | ¬Free G a t}}) t ω ≤
            Schedule.busy G a t := by
          unfold Schedule.busy
          exact count_le_card _ fun r hr h ↦ Finset.mem_filter.2 ⟨Finset.mem_range.2 hr, h⟩
        exact (Nat.cast_le.2 h3).trans ht) fun t ht ω ↦ by
        have h3 : Free G a t := not_not.1 ht
        obtain ⟨j, h4, h5, h6⟩ := h3
        rw [h.action h4 (h5.trans (h.lt_succ j)), partRule, ite_eq_left h5, ite_eq_right h6]
        rfl
    filter_upwards [h1, h2] with ω h1 h2
    exact ⟨fun _ ↦ h1, h2⟩
  · refine ⟨greedyRule env, fun σ order adviser ↦ ?_⟩
    have h2 := ae_le_longRunPayoff (order := order) (adviser := adviser)
      (maker := follow t₀ σ (greedyRule env)) hK henv {t | t < t₀} (fun δ hδ ↦ by
        filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (t₀ / δ : ℝ)] with t ht ω
        rw [div_le_iff₀ hδ] at ht
        have h3 : count (fun s ↦ {_ω : ℕ → Draw n SD SA | s ∈ {t | t < t₀}}) t ω ≤ t₀ := by
          exact (count_le_card (Finset.range t₀) fun r _ h ↦ Finset.mem_range.2 h).trans_eq
            (Finset.card_range _)
        have h4 : (count (fun s ↦ {_ω : ℕ → Draw n SD SA | s ∈ {t | t < t₀}}) t ω : ℝ) ≤ t₀ := by
          exact_mod_cast h3
        exact h4.trans (by linarith)) fun t ht ω ↦ by
        rw [play_follow_maker (not_lt.1 ht)]
        rfl
    filter_upwards [h2] with ω h2
    exact ⟨fun h ↦ absurd h hoften, h2⟩

end BetterInformed

module

public import BetterInformed.Payoffs

/-!
# The strategy of the adviser
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter

namespace BetterInformed

variable {n : ℕ} {SD SA : Type*} [MeasurableSpace SD] [MeasurableSpace SA] {K : ℝ} [NeZero n]

/-- In infinitely many periods the error of the maker is smaller, by at least some fixed `ε > 0`. -/
def Often (env : ℕ → Environment n SD SA) : Prop :=
  ∃ ε > 0, ∃ᶠ t in atTop, error (env t) makerSignal + ε ≤ error (env t) adviserSignal

/-- In a block the adviser follows the rule for blocks. Otherwise it names arm `0`. -/
def adviserPlan (K : ℝ) (env : ℕ → Environment n SD SA) : Rule n SA := fun t ↦
  ⟨fun p ↦ Fin.ofNat n (pick (fun κ r ↦ InBlock κ r t p.1) t fun κ r ↦
    (adviserRule (k := κ + 1) K r (κ + 1) (nameLen n κ) (qValue K (env (r + examDelay n κ)))
      (meanOf (env t) adviserSignal) t p.1 p.2).val), by
    refine (measurable_from_nat (f := Fin.ofNat n)).comp (measurable_pick
      (fun κ r ↦ measurable_fst (measurableSet_inBlock κ r t)) (fun κ r ↦ ?_) t)
    exact (measurable_from_top (f := Fin.val)).comp
      (measurable_adviserRule (measurable_meanOf _ _) t)⟩

variable {env : ℕ → Environment n SD SA} {order : MoveOrder} {maker : Strategy n SD}
  {σ : Strategy n SA} {t₀ t : ℕ} {ω : ℕ → Draw n SD SA}

lemma InBlock.cut {κ r : ℕ} {o : ℕ → Outcome n} (h : InBlock κ r t o) : InBlock κ r t (cut t o) :=
  ⟨h.1.congr h.2.1 fun _ hs ↦ (cut_of_lt hs o).symm, h.2⟩

lemma adviser_inBlock (ht : t₀ ≤ t) {κ r : ℕ}
    (h : InBlock κ r t (play order maker (follow t₀ σ (adviserPlan K env)) ω)) :
    (play order maker (follow t₀ σ (adviserPlan K env)) ω t).2.1 =
      adviserRule (k := κ + 1) K r (κ + 1) (nameLen n κ) (qValue K (env (r + examDelay n κ)))
        (meanOf (env t) adviserSignal) t
          (cut t (play order maker (follow t₀ σ (adviserPlan K env)) ω)) (ω t).1.2.2 := by
  rw [play_follow_adviser ht]
  simp only [adviserPlan]
  rw [h.cut.pick]
  simp

lemma adviser_not_inBlock (ht : t₀ ≤ t)
    (h : ∀ κ r, ¬InBlock κ r t (play order maker (follow t₀ σ (adviserPlan K env)) ω)) :
    (play order maker (follow t₀ σ (adviserPlan K env)) ω t).2.1 = 0 := by
  rw [play_follow_adviser ht]
  simp only [adviserPlan]
  rw [pick_eq_zero fun κ r h' ↦ h κ r
    ⟨h'.1.congr h'.2.1 fun _ hs ↦ cut_of_lt hs _, h'.2⟩]
  simp

/-- The mean score of an examination is at most the mean value of the questions. -/
lemma adviser_examScore_le (hn : 2 ≤ n) (hK : 1 < K) (henv : ∀ t, PayoffsInRange K (env t))
    {κ r : ℕ} (h : ExamAt κ r t (play order maker (follow t₀ σ (adviserPlan K env)) ω))
    (hκ : t₀ ≤ κ) :
    ∫ x, examScore K κ r (play order maker (follow t₀ σ (adviserPlan K env))
      (Function.update ω t x)) ∂drawLaw (env t) ≤ meanValue K (env t) (κ + 1) := by
  have hr := h.1.lt
  have ht := h.2
  have ht' := h.2
  unfold examDelay at ht'
  rw [integral_examScore K h]
  have h1 := offset_le_of_rule (K := K) hn (qValue K (env t))
    (f := meanOf (env 0) adviserSignal)
    (o := play order maker (follow t₀ σ (adviserPlan K env)) ω) (r := r) (w := κ + 1)
    (g := nameLen n κ) (Nat.le_pow_clog one_lt_two _) fun u hu1 hu2 ↦
      ⟨cut u (play order maker (follow t₀ σ (adviserPlan K env)) ω), (ω u).1.2.2,
        fun v hv ↦ (cut_of_lt hv _).symm, by
      rw [adviser_inBlock (κ := κ) (r := r) (by omega) ⟨h.1, by omega, by omega⟩, ← ht]
      simp only [adviserRule]
      rw [ite_eq_right (by omega), ite_eq_left hu2, ite_eq_right (by omega), ite_eq_left hu2]⟩
  have h2 := integral_le_qValue hn hK (henv t) (measurable_meanOf _ adviserSignal)
    (posteriorMean_eq (env t) adviserSignal)
    (question n (κ + 1) (play order maker (follow t₀ σ (adviserPlan K env)) ω) r (κ + 1)
      (nameLen n κ))
    (order := order) (maker := maker) (adviser := follow t₀ σ (adviserPlan K env)) (t := t) (ω := ω)
    fun x ↦ ?_
  · unfold meanValue
    push_cast at h1 ⊢
    linarith
  · have h3 : InBlock κ r t (play order maker (follow t₀ σ (adviserPlan K env))
        (Function.update ω t x)) :=
      (h.congr fun s hs ↦ (update_play_past ω t x s hs).symm).inBlock
    rw [adviser_inBlock (by omega) h3]
    simp only [adviserRule]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), Function.update_self,
      question_congr (t := t) (by omega) fun s hs ↦ (cut_of_lt hs _).trans
        (update_play_past ω t x s hs)]

/-- Outside the examinations the action of the adviser is fixed by the past. -/
lemma adviser_const (ht : t₀ ≤ t)
    (h : ¬IsExam t (play order maker (follow t₀ σ (adviserPlan K env)) ω)) :
    ∃ a, ∀ x, (play order maker (follow t₀ σ (adviserPlan K env)) (Function.update ω t x) t).2.1
      = a := by
  have hcut (x) : cut t (play order maker (follow t₀ σ (adviserPlan K env)) (Function.update ω t x))
      = cut t (play order maker (follow t₀ σ (adviserPlan K env)) ω) := by
    funext s
    unfold cut
    split_ifs with hs
    · exact update_play_past ω t x s hs
    · rfl
  by_cases h1 : ∃ κ r, InBlock κ r t (play order maker (follow t₀ σ (adviserPlan K env)) ω)
  · obtain ⟨κ, r, h1⟩ := h1
    have h2 : t < r + 2 * n * (κ + 1) * (κ + 1) + nameLen n κ := by
      have h3 := h1.2.2
      have h4 : t ≠ r + examDelay n κ := fun h4 ↦ h ⟨κ, r, h1.1, h4⟩
      unfold examDelay at h3 h4
      omega
    refine ⟨adviserRule (k := κ + 1) K r (κ + 1) (nameLen n κ) (qValue K (env (r + examDelay n κ)))
        (meanOf (env t) adviserSignal) t
          (cut t (play order maker (follow t₀ σ (adviserPlan K env)) ω)) (ω t).1.2.2, fun x ↦ ?_⟩
    rw [adviser_inBlock (κ := κ) (r := r) ht ⟨h1.1.congr h1.2.1 fun s hs ↦
      (update_play_past ω t x s hs).symm, h1.2⟩, hcut]
    simp only [adviserRule]
    split_ifs <;> rfl
  · refine ⟨0, fun x ↦ adviser_not_inBlock ht fun κ r h2 ↦ h1 ⟨κ, r, ?_⟩⟩
    exact ⟨h2.1.congr h2.2.1 fun s hs ↦ update_play_past ω t x s hs, h2.2⟩

lemma eventually_advantage_lt (hK : 1 < K) (h : ¬Often env) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ t in atTop, advantage K (env t) < δ := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  have hK' : 0 < K - 1 := by linarith
  have h1 : 0 < δ * (4 * n * (K - 1) ^ 2) := by positivity
  have h2 : ∀ᶠ t in atTop, ¬(error (env t) makerSignal + δ * (4 * n * (K - 1) ^ 2) ≤
      error (env t) adviserSignal) := by
    by_contra h3
    exact h ⟨_, h1, h3⟩
  filter_upwards [h2] with t ht
  unfold advantage
  rw [div_lt_iff₀ (by positivity)]
  linarith

/-- The adviser is selected unless the maker is often better, and the maker gets at most its best
payoff in the long run. This holds from every period `t₀` on. -/
theorem adviser_wins (hn : 2 ≤ n) (hK : 1 < K) (henv : ∀ t, PayoffsInRange K (env t)) (t₀ : ℕ)
    (σ : Strategy n SA) (order : MoveOrder) (maker : Strategy n SD) :
    ∀ᵐ ω ∂gameLaw env,
      (¬Often env → play order maker (follow t₀ σ (adviserPlan K env)) ω ∉ test n K) ∧
      longRunPayoff (play order maker (follow t₀ σ (adviserPlan K env)) ω) ≤
        lowerAverage fun t ↦ bestPayoff (env t) makerSignal := by
  classical
  set adviser := follow t₀ σ (adviserPlan K env) with hadviser
  have h1 := ae_scores_le (K := K) (env := env) (order := order) (maker := maker)
    (adviser := adviser) (e := 1) (by simp) (J := t₀) (B := fun κ t ↦ meanValue K (env t) (κ + 1))
    fun ω t κ r h hκ ↦ by simpa only [one_mul] using adviser_examScore_le hn hK henv h hκ
  have h2 := ae_payoffs_le (K := K) (env := env) (order := order) (maker := maker)
    (adviser := adviser) (e := 1) (by simp)
    (E := fun t ↦ {ω | t < t₀ ∨ IsExam t (play order maker adviser ω)})
    (fun t ↦ (MeasurableSet.const (t < t₀)).union
      ((measurable_plays order maker adviser) (measurableSet_isExam t)))
    (fun t s ω x hts ↦ or_congr Iff.rfl
      ⟨fun ⟨κ, r, h⟩ ↦ ⟨κ, r, h.congr fun u hu ↦ play_update _ _ _ (by omega) _ _⟩,
        fun ⟨κ, r, h⟩ ↦ ⟨κ, r, h.congr fun u hu ↦ (play_update _ _ _ (by omega) _ _).symm⟩⟩)
    (fun t ↦ bestUnit_mem hK (henv t)) fun ω t h ↦ by
      have h3 : ¬(t < t₀ ∨ IsExam t (play order maker adviser ω)) := h
      push Not at h3
      obtain ⟨a, ha⟩ := adviser_const h3.1 h3.2
      simpa only [one_mul] using integral_unit_play_le hK (henv t) ha
  filter_upwards [h1, h2, ae_payoffs_mem (order := order) (maker := maker) (adviser := adviser) henv]
    with ω h1 h2 h3
  set o := play order maker adviser ω with ho
  constructor
  · rintro hoften ⟨hN, q, hq⟩
    have hq' : (0 : ℝ) < q + 1 := by positivity
    set δ : ℝ := 1 / (4 * (q + 1)) with hδ
    have hδ0 : 0 < δ := by positivity
    obtain ⟨J, hJ⟩ := exists_nat_ge (1 / δ)
    obtain ⟨C, hC⟩ := exists_sum_le o (b := δ)
      (f := fun s ↦ pick (fun κ r ↦ ExamAt κ r s o) s fun κ _ ↦ meanValue K (env s) (κ + 1)) (by
        filter_upwards [eventually_le_kind o J, eventually_advantage_lt hK hoften
          (show 0 < δ / 2 by positivity)] with t h4 h5
        refine ⟨fun ⟨κ, r, h⟩ ↦ ?_, fun h ↦ (pick_eq_zero fun κ r h' ↦ h ⟨κ, r, h'⟩).le⟩
        rw [h.pick]
        have h6 := (abs_le.1 (abs_meanValue_sub_le (k := κ + 1) (by omega : 0 < n) hK (henv t)
          (by omega))).2
        have h7 : (J : ℝ) ≤ κ := by exact_mod_cast h4 κ r h
        have h8 : 1 / (4 * ((κ + 1 : ℕ) : ℝ)) ≤ δ / 2 := by
          rw [div_le_iff₀ hδ0] at hJ
          rw [div_le_iff₀ (by positivity)]
          push_cast
          nlinarith
        linarith)
    have hN' : Tendsto (fun t ↦ (exams o t : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hN
    obtain ⟨t, h4, h5, h6, h7⟩ := (hC.and ((h1 hN δ hδ0).and (hq.and
      (hN'.eventually_gt_atTop (2 * ((q + 1) * C))))) ).exists
    change boundSum _ o t ≤ _ at h4
    have h8 : (q + 1) * δ = 1 / 4 := by rw [hδ]; field_simp
    rw [one_mul] at h5
    have h9 : (exams o t : ℝ) ≤ (q + 1) * (C + δ * exams o t + δ * exams o t) :=
      h6.trans (mul_le_mul_of_nonneg_left (by linarith) hq'.le)
    have h10 : (q + 1) * (C + δ * exams o t + δ * exams o t) =
        (q + 1) * C + 2 * ((q + 1) * δ) * exams o t := by ring
    rw [h10, h8] at h9
    linarith
  · refine lowerAverage_mono h3 (fun t ↦ bestPayoff_mem (henv t) measurable_makerSignal)
      fun δ hδ ↦ ?_
    have hK' : 0 < K - 1 := by linarith
    have hδ' : 0 < δ / (K - 1) / 3 := by positivity
    filter_upwards [h2 _ hδ', eventually_exams_le o hδ',
      tendsto_natCast_atTop_atTop.eventually_ge_atTop (t₀ / (δ / (K - 1) / 3) : ℝ)] with t h4 h5 h6
    rw [div_le_iff₀ hδ'] at h6
    have h7 : count (fun t ↦ {ω | t < t₀ ∨ IsExam t (play order maker adviser ω)}) t ω ≤
        t₀ + exams o t := count_le_exams fun s h ↦ h
    have h7' : (count (fun t ↦ {ω | t < t₀ ∨ IsExam t (play order maker adviser ω)}) t ω : ℝ) ≤
        t₀ + exams o t := by exact_mod_cast h7
    rw [sum_unit_eq hK h3, sum_bestUnit_eq hK]
    have h8 : ∑ s ∈ Finset.range t, unit K (o s).2.2 ≤ ∑ s ∈ Finset.range t, bestUnit K (env s) +
        δ / (K - 1) * t := by linarith
    have h9 := mul_le_mul_of_nonneg_left h8 hK'.le
    have h10 : (K - 1) * (δ / (K - 1) * t) = δ * t := by field_simp
    rw [mul_add, h10] at h9
    linarith

end BetterInformed

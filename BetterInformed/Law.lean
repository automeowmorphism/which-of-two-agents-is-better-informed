module

public import BetterInformed.Finite
public import BetterInformed.Test

/-!
# Laws of large numbers for the play

One for the scores of the examinations, and one for the payoffs.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter

namespace BetterInformed

variable {n : ℕ} {SD SA : Type*} [MeasurableSpace SD] [MeasurableSpace SA] {K : ℝ} [NeZero n]
  {env : ℕ → Environment n SD SA} {order : MoveOrder} {maker : Strategy n SD}
  {adviser : Strategy n SA}

/-! ## Sums over examinations -/

lemma exams_mono (o : ℕ → Outcome n) : Monotone (exams o) := by
  classical
  exact monotone_nat_of_le_succ fun t ↦ by rw [exams_succ]; omega

/-- If from some time on `f` is at most `b` at the examinations and at most `0` otherwise, then its
sums are at most `b` times the number of examinations, up to a constant. -/
lemma exists_sum_le (o : ℕ → Outcome n) {f : ℕ → ℝ} {b : ℝ}
    (h : ∀ᶠ t in atTop, (IsExam t o → f t ≤ b) ∧ (¬IsExam t o → f t ≤ 0)) :
    ∃ C, ∀ᶠ t in atTop, ∑ s ∈ Finset.range t, f s ≤ C + b * exams o t := by
  classical
  obtain ⟨M, hM⟩ := eventually_atTop.1 h
  refine ⟨∑ s ∈ Finset.range M, f s - b * exams o M, eventually_atTop.2 ⟨M, ?_⟩⟩
  refine Nat.le_induction (by linarith) fun t ht ih ↦ ?_
  rw [Finset.sum_range_succ, exams_succ]
  split_ifs with h1
  · have := (hM t ht).1 h1
    push_cast; linarith
  · have := (hM t ht).2 h1
    push_cast; linarith

/-- There are few examinations. -/
lemma eventually_exams_le (o : ℕ → Outcome n) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ t : ℕ in atTop, (exams o t : ℝ) ≤ δ * t := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (2 / δ ^ 2)] with t ht
  have h1 : (exams o t : ℝ) ^ 2 ≤ 2 * t := by exact_mod_cast exams_sq_le o t
  rw [div_le_iff₀ (by positivity)] at ht
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  nlinarith [mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (α := ℝ) t)]

omit [MeasurableSpace SD] [MeasurableSpace SA] in
lemma count_le_exams {o : ℕ → Outcome n} {E : ℕ → Set (ℕ → Draw n SD SA)} {ω : ℕ → Draw n SD SA}
    {t₀ t : ℕ} (h : ∀ s, ω ∈ E s → s < t₀ ∨ IsExam s o) : count E t ω ≤ t₀ + exams o t := by
  classical
  unfold count exams
  calc _ ≤ (Finset.range t₀ ∪ (Finset.range t).filter fun s ↦ IsExam s o).card := by
        refine Finset.card_le_card fun s hs ↦ ?_
        obtain ⟨h8, h9⟩ := Finset.mem_filter.1 hs
        rw [Finset.mem_union, Finset.mem_range, Finset.mem_filter]
        exact (h s h9).imp id fun h ↦ ⟨h8, h⟩
    _ ≤ _ := (Finset.card_union_le _ _).trans (by simp)

/-! ## The scores -/

/-- The sum of the bounds `B κ t` over the examinations before `t`. -/
def boundSum (B : ℕ → ℕ → ℝ) (o : ℕ → Outcome n) (t : ℕ) : ℝ :=
  ∑ s ∈ Finset.range t, pick (fun κ r ↦ ExamAt κ r s o) s fun κ _ ↦ B κ s

/-- The mean score of an examination, given the past. -/
lemma integral_examScore (K : ℝ) {ω : ℕ → Draw n SD SA} {κ r t : ℕ}
    (h : ExamAt κ r t (play order maker adviser ω)) (μ : Environment n SD SA) :
    ∫ x, examScore K κ r (play order maker adviser (Function.update ω t x)) ∂drawLaw μ =
      ∫ x, qScore K (question n (κ + 1) (play order maker adviser ω) r (κ + 1) (nameLen n κ))
        (play order maker adviser (Function.update ω t x) t) ∂drawLaw μ +
          offset n (κ + 1) (play order maker adviser ω) r (κ + 1) (nameLen n κ) := by
  have h1 := h.2
  unfold examDelay at h1
  have h2 (x) : examScore K κ r (play order maker adviser (Function.update ω t x)) =
      qScore K (question n (κ + 1) (play order maker adviser ω) r (κ + 1) (nameLen n κ))
        (play order maker adviser (Function.update ω t x) t) +
          offset n (κ + 1) (play order maker adviser ω) r (κ + 1) (nameLen n κ) := by
    unfold examScore
    rw [question_congr (t := t) (by omega) (update_play_past ω t x),
      offset_congr (t := t) (by omega) (update_play_past ω t x), ← h.2]
  simp only [h2]
  rw [integral_add _ (integrable_const _)]
  · simp
  · exact Integrable.of_bound ((measurable_qScore K _).comp
      (measurable_play_update order maker adviser t ω)).aestronglyMeasurable 1
        (ae_of_all _ fun x ↦ abs_qScore_le _ _)

open Classical in
/-- The scores at the examinations of the kinds `κ ≥ J`, compared with bounds for their means. -/
lemma isScore_exams {e : ℝ} (he : |e| = 1) {J : ℕ} {B : ℕ → ℕ → ℝ}
    (h : ∀ ω t κ r, ExamAt κ r t (play order maker adviser ω) → J ≤ κ →
      ∫ x, e * examScore K κ r (play order maker adviser (Function.update ω t x))
        ∂drawLaw (env t) ≤ B κ t) :
    IsScore (fun t ↦ drawLaw (env t))
      (fun t ↦ {ω | ∃ κ r, J ≤ κ ∧ ExamAt κ r t (play order maker adviser ω)})
      (fun t ω ↦ pick (fun κ r ↦ J ≤ κ ∧ ExamAt κ r t (play order maker adviser ω)) t
        fun κ r ↦ e * examScore K κ r (play order maker adviser ω) - B κ t) 1 := by
  have hpick {t κ r : ℕ} {o : ℕ → Outcome n} (F : ℕ → ℕ → ℝ) (h1 : J ≤ κ) (h2 : ExamAt κ r t o) :
      pick (fun κ r ↦ J ≤ κ ∧ ExamAt κ r t o) t F = F κ r :=
    pick_eq ⟨h1, h2⟩ (h2.1.lt.le.trans h2.inBlock.2.1) h2.inBlock.2.1 fun _ _ h' ↦
      h2.inBlock.unique h'.2.inBlock
  have hexam (t κ r s : ℕ) (ω : ℕ → Draw n SD SA) (x) (hts : t ≤ s) :
      ExamAt κ r t (play order maker adviser (Function.update ω s x)) ↔
        ExamAt κ r t (play order maker adviser ω) :=
    ⟨fun h ↦ h.congr fun u hu ↦ play_update _ _ _ (by omega) _ _,
      fun h ↦ h.congr fun u hu ↦ (play_update _ _ _ (by omega) _ _).symm⟩
  have hm (t κ r : ℕ) :
      MeasurableSet {ω : ℕ → Draw n SD SA | J ≤ κ ∧ ExamAt κ r t (play order maker adviser ω)} :=
    (MeasurableSet.const (J ≤ κ)).inter
      ((measurable_plays order maker adviser) (measurableSet_examAt κ r t))
  constructor
  · intro t
    simp only [Set.ofPred_exists]
    exact .iUnion fun κ ↦ .iUnion fun r ↦ hm t κ r
  · intro t
    exact measurable_pick (hm t) (fun κ r ↦ (((measurable_examScore κ r).comp
      (measurable_plays order maker adviser)).const_mul e).sub_const _) t
  · intro t s ω x hts
    simp only [Set.mem_ofPred_eq, hexam t _ _ s ω x hts]
  · intro t s ω x hts
    simp only [hexam t _ _ s ω x hts.le]
    by_cases h1 : ∃ κ r, J ≤ κ ∧ ExamAt κ r t (play order maker adviser ω)
    · obtain ⟨κ, r, h1, h2⟩ := h1
      rw [hpick _ h1 h2, hpick _ h1 h2]
      have h3 : ∀ u < t + 1, play order maker adviser (Function.update ω s x) u =
          play order maker adviser ω u := fun u hu ↦ play_update _ _ _ (by omega) _ _
      have h4 := h2.2
      unfold examDelay at h4
      unfold examScore
      rw [question_congr (t := t + 1) (by omega) h3, offset_congr (t := t + 1) (by omega) h3,
        ← h2.2, h3 t (by omega)]
    · push Not at h1
      rw [pick_eq_zero fun κ r h ↦ h1 κ r h.1 h.2, pick_eq_zero fun κ r h ↦ h1 κ r h.1 h.2]
  · rintro t ω ⟨κ, r, h1, h2⟩
    refine ⟨e * offset n (κ + 1) (play order maker adviser ω) r (κ + 1) (nameLen n κ) - B κ t,
      fun x ↦ ?_⟩
    simp only [hexam t _ _ t ω x le_rfl]
    rw [hpick _ h1 h2]
    have h4 := h2.2
    unfold examDelay at h4
    unfold examScore
    rw [offset_congr (t := t) (by omega) (update_play_past ω t x)]
    refine le_trans (le_of_eq ?_) (abs_qScore_le (K := K)
      (question n (κ + 1) (play order maker adviser (Function.update ω t x)) r (κ + 1)
        (nameLen n κ)) (play order maker adviser (Function.update ω t x) (r + examDelay n κ)))
    rw [← one_mul |qScore K _ _|, ← he, ← abs_mul]
    congr 1; ring
  · intro t ω h1
    exact pick_eq_zero fun κ r h ↦ h1 ⟨κ, r, h⟩
  · rintro t ω ⟨κ, r, h1, h2⟩
    simp only [hexam t _ _ t ω _ le_rfl]
    simp only [hpick _ h1 h2]
    have h3 : Measurable fun x ↦ e * examScore K κ r
        (play order maker adviser (Function.update ω t x)) :=
      ((measurable_examScore κ r).comp ((measurable_plays order maker adviser).comp
        (measurable_update ω))).const_mul e
    rw [integral_sub _ (integrable_const _)]
    · have := h ω t κ r h2 h1
      simp only [integral_const, probReal_univ, one_smul]
      linarith
    · refine Integrable.of_bound h3.aestronglyMeasurable 3 (ae_of_all _ fun x ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, he, one_mul]
      unfold examScore
      refine (abs_add_le _ _).trans ?_
      have h5 := abs_qScore_le (K := K) (question n (κ + 1)
        (play order maker adviser (Function.update ω t x)) r (κ + 1) (nameLen n κ))
          (play order maker adviser (Function.update ω t x) (r + examDelay n κ))
      have h6 := abs_offset_le (n := n) (k := κ + 1)
        (play order maker adviser (Function.update ω t x)) r (κ + 1) (nameLen n κ)
      linarith

/-- In the long run the scores exceed the bounds for their means by at most `δ` per examination. -/
theorem ae_scores_le {e : ℝ} (he : |e| = 1) {J : ℕ} {B : ℕ → ℕ → ℝ}
    (h : ∀ ω t κ r, ExamAt κ r t (play order maker adviser ω) → J ≤ κ →
      ∫ x, e * examScore K κ r (play order maker adviser (Function.update ω t x))
        ∂drawLaw (env t) ≤ B κ t) :
    ∀ᵐ ω ∂gameLaw env, Tendsto (exams (play order maker adviser ω)) atTop atTop →
      ∀ δ > (0 : ℝ), ∀ᶠ t in atTop,
        e * ∑ s ∈ Finset.range t, score K (play order maker adviser ω) s ≤
          boundSum B (play order maker adviser ω) t + δ * exams (play order maker adviser ω) t := by
  classical
  have hs := isScore_exams (K := K) (env := env) he h
  filter_upwards [hs.ae_eventually_le one_pos] with ω hω hN δ hδ
  set o := play order maker adviser ω with ho
  obtain ⟨M, hM⟩ := eventually_atTop.1 (eventually_le_kind o J)
  have h1 (t : ℕ) (ht : M ≤ t) : (∃ κ r, J ≤ κ ∧ ExamAt κ r t o) ↔ IsExam t o :=
    ⟨fun ⟨κ, r, _, h⟩ ↦ ⟨κ, r, h⟩, fun ⟨κ, r, h⟩ ↦ ⟨κ, r, hM t ht κ r h, h⟩⟩
  have h2 (t : ℕ) (ht : M ≤ t) (F : ℕ → ℕ → ℝ) : pick (fun κ r ↦ J ≤ κ ∧ ExamAt κ r t o) t F =
      pick (fun κ r ↦ ExamAt κ r t o) t F := by
    congr 1
    ext κ r
    exact and_iff_right_of_imp (hM t ht κ r)
  set I : ℕ → Set (ℕ → Draw n SD SA) :=
    fun t ↦ {ω | ∃ κ r, J ≤ κ ∧ ExamAt κ r t (play order maker adviser ω)} with hI
  set Y : ℕ → ℝ := fun t ↦ pick (fun κ r ↦ J ≤ κ ∧ ExamAt κ r t o) t
        fun κ r ↦ e * examScore K κ r o - B κ t with hY
  have h3 : ∀ t, M ≤ t → (count I t ω : ℝ) - count I M ω = exams o t - exams o M := by
    refine Nat.le_induction (by ring) fun t ht ih ↦ ?_
    have h4 : ω ∈ I t ↔ IsExam t o := h1 t ht
    rw [count_succ, exams_succ]
    simp only [h4]
    push_cast; linarith
  have h5 : ∀ t, M ≤ t → e * ∑ s ∈ Finset.range t, score K o s - boundSum B o t -
      (e * ∑ s ∈ Finset.range M, score K o s - boundSum B o M) =
      ∑ s ∈ Finset.range t, Y s - ∑ s ∈ Finset.range M, Y s := by
    refine Nat.le_induction (by ring) fun t ht ih ↦ ?_
    have h6 : Y t = e * score K o t - pick (fun κ r ↦ ExamAt κ r t o) t fun κ _ ↦ B κ t := by
      rw [hY]
      simp only [h2 t ht]
      by_cases h7 : IsExam t o
      · obtain ⟨κ, r, h7⟩ := h7
        rw [h7.pick, score, h7.pick, h7.pick]
      · rw [score, pick_eq_zero fun κ r h ↦ h7 ⟨κ, r, h⟩, pick_eq_zero fun κ r h ↦ h7 ⟨κ, r, h⟩,
          pick_eq_zero fun κ r h ↦ h7 ⟨κ, r, h⟩]
        ring
    unfold boundSum at ih ⊢
    rw [Finset.sum_range_succ _ t, Finset.sum_range_succ _ t, Finset.sum_range_succ _ t, h6]
    linarith
  have hN' : Tendsto (fun t ↦ (exams o t : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hN
  have h8 : Tendsto (fun t ↦ count I t ω) atTop atTop := by
    refine (tendsto_natCast_atTop_iff (R := ℝ)).1 ?_
    refine (tendsto_atTop_add_const_right atTop (count I M ω - exams o M : ℝ) hN').congr' ?_
    filter_upwards [eventually_ge_atTop M] with t ht
    linarith [h3 t ht]
  filter_upwards [hω h8 (δ / 2) (by positivity), eventually_ge_atTop M,
    hN'.eventually_ge_atTop ((e * ∑ s ∈ Finset.range M, score K o s - boundSum B o M -
      ∑ s ∈ Finset.range M, Y s + δ / 2 * (count I M ω - exams o M)) / (δ / 2))] with t h9 ht h10
  rw [div_le_iff₀ (by positivity)] at h10
  have h11 := h3 t ht
  have h12 := h5 t ht
  have h13 : (count I t ω : ℝ) = exams o t + (count I M ω - exams o M) := by linarith
  change ∑ s ∈ Finset.range t, Y s ≤ _ at h9
  rw [h13] at h9
  linarith

/-! ## The payoffs -/

/-- The best expected payoff of the maker, rescaled from `[1, K]` to `[0, 1]`. -/
def bestUnit (K : ℝ) (μ : Environment n SD SA) : ℝ := (bestPayoff μ makerSignal - 1) / (K - 1)

omit [NeZero n] in
open Classical in
/-- The payoffs, compared with their best mean, except at the times in `E`. -/
lemma isScore_payoffs {e : ℝ} (he : |e| = 1) {E : ℕ → Set (ℕ → Draw n SD SA)}
    (hE : ∀ t, MeasurableSet (E t))
    (hE' : ∀ t s ω x, t ≤ s → (Function.update ω s x ∈ E t ↔ ω ∈ E t))
    (h1 : ∀ t, bestUnit K (env t) ∈ Set.Icc (0 : ℝ) 1)
    (h : ∀ ω t, ω ∉ E t → ∫ x, e * unit K
        (play order maker adviser (Function.update ω t x) t).2.2 ∂drawLaw (env t) ≤
          e * bestUnit K (env t)) :
    IsScore (fun t ↦ drawLaw (env t)) (fun _ ↦ Set.univ)
      (fun t ω ↦ e * unit K (play order maker adviser ω t).2.2 - e * bestUnit K (env t) -
        if ω ∈ E t then 1 else 0) 1 := by
  have hu := measurable_unit K
  have hm (t : ℕ) (ω : ℕ → Draw n SD SA) : Measurable fun x ↦ e * unit K
      (play order maker adviser (Function.update ω t x) t).2.2 :=
    (hu.comp ((measurable_snd.comp measurable_snd).comp
      (measurable_play_update order maker adviser t ω))).const_mul e
  have hb (y : ℝ) : |e * unit K y| ≤ 1 := by
    rw [abs_mul, he, one_mul, abs_of_nonneg (unit_nonneg _ _)]
    exact unit_le_one _ _
  constructor
  · exact fun _ ↦ .univ
  · intro t
    exact (((hu.comp ((measurable_snd.comp measurable_snd).comp
      (measurable_play order maker adviser t))).const_mul e).sub_const _).sub
        (Measurable.ite (hE t) measurable_const measurable_const)
  · simp
  · intro t s ω x hts
    simp only [hE' t s ω x hts.le, play_update _ _ _ hts]
  · intro t ω _
    refine ⟨-(e * bestUnit K (env t)) - if ω ∈ E t then 1 else 0, fun x ↦ ?_⟩
    simp only [hE' t t ω x le_rfl]
    refine le_trans (le_of_eq ?_) (hb (play order maker adviser (Function.update ω t x) t).2.2)
    congr 1; ring
  · simp
  · intro t ω _
    simp only [hE' t t ω _ le_rfl]
    have hi := Integrable.of_bound (hm t ω).aestronglyMeasurable 1
      (ae_of_all (drawLaw (env t)) fun x ↦ hb _)
    simp only [sub_sub]
    rw [integral_sub hi (integrable_const _)]
    simp only [integral_const, probReal_univ, one_smul, ← sub_sub]
    split_ifs with h2
    · have h3 : ∫ x, e * unit K (play order maker adviser (Function.update ω t x) t).2.2
          ∂drawLaw (env t) - e * bestUnit K (env t) ≤ 1 := by
        rw [integral_const_mul, ← mul_sub]
        have h4 : ∫ x, unit K (play order maker adviser (Function.update ω t x) t).2.2
            ∂drawLaw (env t) ∈ Set.Icc (0 : ℝ) 1 := by
          refine ⟨integral_nonneg fun x ↦ unit_nonneg _ _, ?_⟩
          refine (integral_mono_of_nonneg (ae_of_all _ fun x ↦ unit_nonneg _ _)
            (integrable_const (1 : ℝ)) (ae_of_all _ fun x ↦ unit_le_one _ _)).trans (by simp)
        refine (le_abs_self _).trans ?_
        rw [abs_mul, he, one_mul]
        exact abs_le.2 ⟨by linarith [h4.1, (h1 t).2], by linarith [h4.2, (h1 t).1]⟩
      linarith
    · linarith [h ω t h2]

omit [NeZero n] in
/-- In the long run the payoffs differ from their best mean by at most `δ` per period, not counting
the times in `E`. -/
theorem ae_payoffs_le {e : ℝ} (he : |e| = 1) {E : ℕ → Set (ℕ → Draw n SD SA)}
    (hE : ∀ t, MeasurableSet (E t))
    (hE' : ∀ t s ω x, t ≤ s → (Function.update ω s x ∈ E t ↔ ω ∈ E t))
    (h1 : ∀ t, bestUnit K (env t) ∈ Set.Icc (0 : ℝ) 1)
    (h : ∀ ω t, ω ∉ E t → ∫ x, e * unit K
        (play order maker adviser (Function.update ω t x) t).2.2 ∂drawLaw (env t) ≤
          e * bestUnit K (env t)) :
    ∀ᵐ ω ∂gameLaw env, ∀ δ > (0 : ℝ), ∀ᶠ t in atTop,
      e * ∑ s ∈ Finset.range t, unit K (play order maker adviser ω s).2.2 -
        e * ∑ s ∈ Finset.range t, bestUnit K (env s) ≤ count E t ω + δ * t := by
  classical
  filter_upwards [(isScore_payoffs (K := K) (env := env) he hE hE' h1 h).ae_eventually_le one_pos]
    with ω hω δ hδ
  have h2 (t : ℕ) : count (fun _ ↦ (Set.univ : Set (ℕ → Draw n SD SA))) t ω = t := by
    simp [count]
  have h3 := hω (by simp only [h2]; exact tendsto_id) δ hδ
  filter_upwards [h3] with t ht
  rw [h2, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at ht
  have h4 : ∑ s ∈ Finset.range t, (if ω ∈ E s then (1 : ℝ) else 0) = count E t ω := by
    unfold count
    rw [Finset.sum_boole]
  rw [h4] at ht
  linarith

end BetterInformed

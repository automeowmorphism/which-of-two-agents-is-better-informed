module

public import BetterInformed.Block

/-!
# The rules for a block

A block starts at `r`. First the maker announces a number with `w` digits for each of the
`2 * n * k` questions. In the next `g` periods the adviser names a question. After that both agents
answer this question.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter

namespace BetterInformed

variable {n : ℕ} {SD SA : Type*} [MeasurableSpace SD] [MeasurableSpace SA] {K : ℝ}
  {k : ℕ} [NeZero n] [NeZero k]

/-- The rule of the maker. The numbers `V` are announced, and `f` gives the posterior means. -/
def makerRule (K : ℝ) (r w g : ℕ) (V : Fin (2 * n * k) → ℝ) (f : Fin n → SD → ℝ) (t : ℕ)
    (o : ℕ → Outcome n) (s : SD) : Fin n :=
  if t < r + 2 * n * k * w then
    bitArm n (level (V (Fin.ofNat (2 * n * k) ((t - r) / w))) w) ((t - r) % w)
  else if t < r + 2 * n * k * w + g then 0
  else makerAnswer K f (question n k o r w g) s

/-- The rule of the adviser. -/
def adviserRule (K : ℝ) (r w g : ℕ) (V : Fin (2 * n * k) → ℝ) (f : Fin n → SA → ℝ) (t : ℕ)
    (o : ℕ → Outcome n) (s : SA) : Fin n :=
  if t < r + 2 * n * k * w then 0
  else if t < r + 2 * n * k * w + g then
    bitArm n (bestQuestion V o r w).val (t - (r + 2 * n * k * w))
  else adviserAnswer K f (question n k o r w g) s

/-! ## What the rules read -/

lemma report_congr {o o' : ℕ → Outcome n} {r w x : ℕ}
    (h : ∀ i < w, o (r + x * w + i) = o' (r + x * w + i)) : report o r w x = report o' r w x := by
  unfold report
  rw [num_congr (b := fun t ↦ (o' t).1) fun i hi ↦ by rw [h i hi]]

lemma index_lt {m w x i : ℕ} (hx : x < m) (hi : i < w) : x * w + i < m * w := by
  calc x * w + i < (x + 1) * w := by rw [add_one_mul]; omega
    _ ≤ m * w := Nat.mul_le_mul_right _ hx

omit [NeZero k] in
lemma report_congr_of_lt {o o' : ℕ → Outcome n} {r w t : ℕ} (ht : r + 2 * n * k * w ≤ t)
    (h : ∀ s < t, o s = o' s) (x : Fin (2 * n * k)) : report o r w x = report o' r w x :=
  report_congr fun i hi ↦ h _ (by have := index_lt x.isLt hi; omega)

lemma question_congr {o o' : ℕ → Outcome n} {r w g t : ℕ} (ht : r + 2 * n * k * w + g ≤ t)
    (h : ∀ s < t, o s = o' s) : question n k o r w g = question n k o' r w g := by
  unfold question
  rw [num_congr (b := fun t ↦ (o' t).2.1) fun i hi ↦ by rw [h _ (by omega)]]

lemma offset_congr {o o' : ℕ → Outcome n} {r w g t : ℕ} (ht : r + 2 * n * k * w + g ≤ t)
    (h : ∀ s < t, o s = o' s) : offset n k o r w g = offset n k o' r w g := by
  unfold offset
  rw [question_congr ht h, Finset.sum_congr rfl fun x _ ↦
    report_congr_of_lt (t := t) (by omega) h x, report_congr_of_lt (t := t) (by omega) h]

lemma bestQuestion_congr {V : Fin (2 * n * k) → ℝ} {o o' : ℕ → Outcome n} {r w t : ℕ}
    (ht : r + 2 * n * k * w ≤ t) (h : ∀ s < t, o s = o' s) :
    bestQuestion V o r w = bestQuestion V o' r w := by
  unfold bestQuestion
  congr 1
  ext x
  simp only [report_congr_of_lt ht h]

/-! ## Following the rules -/

omit [MeasurableSpace SD] in
/-- What `le_offset` gives for a maker who follows the rule. -/
lemma le_offset_of_rule (hn : 2 ≤ n) {V : Fin (2 * n * k) → ℝ} (hV : ∀ x, |V x| ≤ 1)
    {f : Fin n → SD → ℝ} {o : ℕ → Outcome n} {r w g : ℕ}
    (h : ∀ t, r ≤ t → t < r + 2 * n * k * w →
      ∃ o' s, (o t).1 = makerRule K r w g V f t o' s) :
    (∑ x, V x) / (2 * n * k) - 2 / 2 ^ w ≤
      V (question n k o r w g) + offset n k o r w g := by
  refine le_offset hn hV fun x i hi ↦ ?_
  have h1 := index_lt x.isLt hi
  obtain ⟨o', s, h2⟩ := h (r + x * w + i) (by omega) (by omega)
  have h3 : r + x * w + i - r = i + x * w := by omega
  rw [h2, makerRule, ite_eq_left (by omega), h3, Nat.add_mul_div_right _ _ (by omega),
    Nat.add_mul_mod_self_right, Nat.div_eq_of_lt hi, Nat.mod_eq_of_lt hi, zero_add]
  congr 3
  ext
  simp

omit [MeasurableSpace SA] in
/-- What `offset_le` gives for an adviser who follows the rule. -/
lemma offset_le_of_rule (hn : 2 ≤ n) (V : Fin (2 * n * k) → ℝ) {f : Fin n → SA → ℝ}
    {o : ℕ → Outcome n} {r w g : ℕ} (hg : 2 * n * k ≤ 2 ^ g)
    (h : ∀ t, r + 2 * n * k * w ≤ t → t < r + 2 * n * k * w + g →
      ∃ o' s, (∀ u < t, o u = o' u) ∧ (o t).2.1 = adviserRule K r w g V f t o' s) :
    V (question n k o r w g) + offset n k o r w g ≤ (∑ x, V x) / (2 * n * k) := by
  refine offset_le hn V hg fun i hi ↦ ?_
  obtain ⟨o', s, h1, h2⟩ := h (r + 2 * n * k * w + i) (by omega) (by omega)
  rw [h2, adviserRule, ite_eq_right (by omega), ite_eq_left (by omega),
    ← bestQuestion_congr (t := r + 2 * n * k * w + i) (by omega) h1, Nat.add_sub_cancel_left]

/-! ## Measurability -/

lemma measurable_choose {Ω ι β : Type*} [MeasurableSpace Ω] [MeasurableSpace β] [Countable ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] {F : ι → Ω → β} (hF : ∀ i, Measurable (F i))
    {x : Ω → ι} (hx : Measurable x) : Measurable fun ω ↦ F (x ω) ω :=
  (measurable_from_prod_countable_right (f := fun p : ι × Ω ↦ F p.1 p.2) hF).comp
    (hx.prodMk measurable_id)

lemma measurable_num {Ω : Type*} [MeasurableSpace Ω] {a : Ω → ℕ → Fin n} (ha : Measurable a)
    (r w : ℕ) : Measurable fun ω ↦ num (a ω) r w := by
  unfold num
  refine Finset.measurable_fun_sum _ fun i _ ↦ Measurable.ite ?_ measurable_const measurable_const
  exact ((measurable_pi_apply (r + i)).comp ha) (measurableSet_singleton 0)

lemma measurable_num_maker (r w : ℕ) :
    Measurable fun o : ℕ → Outcome n ↦ num (fun t ↦ (o t).1) r w :=
  measurable_num (measurable_pi_iff.2 fun t ↦ measurable_fst.comp (measurable_pi_apply t)) r w

lemma measurable_question (r w g : ℕ) :
    Measurable fun o : ℕ → Outcome n ↦ question n k o r w g :=
  (measurable_from_nat (f := fun z ↦ Fin.ofNat (2 * n * k) z)).comp (measurable_num
    (measurable_pi_iff.2 fun t ↦ (measurable_fst.comp measurable_snd).comp
      (measurable_pi_apply t)) _ g)

lemma measurable_report (r w x : ℕ) : Measurable fun o : ℕ → Outcome n ↦ report o r w x :=
  (measurable_from_nat (f := fun z : ℕ ↦ (-1 + 2 * z / 2 ^ w : ℝ))).comp
    (measurable_num_maker (r + x * w) w)

lemma measurable_offset (r w g : ℕ) :
    Measurable fun o : ℕ → Outcome n ↦ offset n k o r w g := by
  unfold offset
  refine Measurable.sub ((Finset.measurable_fun_sum _ fun x _ ↦
    measurable_report r w x.val).div_const _) ?_
  exact measurable_choose (F := fun (x : Fin (2 * n * k)) o ↦ report o r w x.val)
    (fun x ↦ measurable_report r w x.val) (measurable_question r w g)

lemma measurable_bestQuestion (V : Fin (2 * n * k) → ℝ) (r w : ℕ) :
    Measurable fun o : ℕ → Outcome n ↦ bestQuestion V o r w := by
  let F : (Fin (2 * n * k) → ℕ) → Fin (2 * n * k) := fun z ↦
    (Finite.exists_min fun x : Fin (2 * n * k) ↦ V x - (-1 + 2 * z x / 2 ^ w)).choose
  exact (measurable_of_countable F).comp
    (measurable_pi_iff.2 fun x ↦ measurable_num_maker (n := n) (r + x * w) w)

lemma measurable_makerRule {r w g : ℕ} {V : Fin (2 * n * k) → ℝ} {f : Fin n → SD → ℝ}
    (hf : ∀ i, Measurable (f i)) (t : ℕ) :
    Measurable fun p : (ℕ → Outcome n) × SD ↦ makerRule K r w g V f t p.1 p.2 := by
  unfold makerRule
  split_ifs
  · exact measurable_const
  · exact measurable_const
  · refine measurable_choose (F := fun (x : Fin (2 * n * k)) (p : (ℕ → Outcome n) × SD) ↦
      makerAnswer K f x p.2) (fun x ↦ ?_) ((measurable_question r w g).comp measurable_fst)
    unfold makerAnswer
    refine Measurable.ite ?_ measurable_const measurable_const
    by_cases hx : ForMaker x
    · simp only [hx, not_true, false_or]
      exact measurableSet_lt ((((hf _).comp measurable_snd).sub_const _).div_const _)
        measurable_const
    · simp [hx]

lemma measurable_adviserRule {r w g : ℕ} {V : Fin (2 * n * k) → ℝ} {f : Fin n → SA → ℝ}
    (hf : ∀ i, Measurable (f i)) (t : ℕ) :
    Measurable fun p : (ℕ → Outcome n) × SA ↦ adviserRule K r w g V f t p.1 p.2 := by
  unfold adviserRule
  split_ifs
  · exact measurable_const
  · exact (measurable_from_top (f := fun x : Fin (2 * n * k) ↦ bitArm n x.val _)).comp
      ((measurable_bestQuestion V r w).comp measurable_fst)
  · refine measurable_choose (F := fun (x : Fin (2 * n * k)) (p : (ℕ → Outcome n) × SA) ↦
      adviserAnswer K f x p.2) (fun x ↦ ?_) ((measurable_question r w g).comp measurable_fst)
    unfold adviserAnswer
    by_cases hx : ForMaker x
    · simp only [hx, ite_true]; exact measurable_const
    · simp only [hx, ite_false]
      exact Measurable.ite (measurableSet_lt ((((hf _).comp measurable_snd).sub_const _).div_const _)
        measurable_const) measurable_const measurable_const

/-- The score of the question that was asked. -/
lemma measurable_askedScore (K : ℝ) (r w g t : ℕ) :
    Measurable fun o : ℕ → Outcome n ↦ qScore K (question n k o r w g) (o t) :=
  measurable_choose (F := fun (x : Fin (2 * n * k)) (o : ℕ → Outcome n) ↦ qScore K x (o t))
    (fun x ↦ (measurable_qScore K x).comp (measurable_pi_apply t)) (measurable_question r w g)

end BetterInformed

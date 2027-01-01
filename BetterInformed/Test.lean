module

public import BetterInformed.Rules

/-!
# The test

For every `κ` there is at most one block. It starts after the first run of `runLen n κ` choices of
arm `0`, if another arm follows at once. A block of kind `κ` uses `κ + 1` thresholds for every arm and
`κ + 1` digits for every number, and it ends with one examination.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter

namespace BetterInformed

variable {n : ℕ} {K : ℝ}

/-- The number of periods in which the adviser names the question. -/
def nameLen (n κ : ℕ) : ℕ := Nat.clog 2 (2 * n * (κ + 1))

/-- The number of periods between the start of a block and its examination. -/
def examDelay (n κ : ℕ) : ℕ := 2 * n * (κ + 1) * (κ + 1) + nameLen n κ

/-- The length of the run that announces a block. -/
def runLen (n κ : ℕ) : ℕ := (κ + 1) * (examDelay n κ + 1)

lemma examDelay_mono {κ κ' : ℕ} (h : κ ≤ κ') : examDelay n κ ≤ examDelay n κ' := by
  unfold examDelay nameLen
  gcongr

lemma runLen_strictMono : StrictMono (runLen n) := fun κ κ' h ↦ by
  unfold runLen
  have := examDelay_mono (n := n) h.le
  exact Nat.mul_lt_mul_of_lt_of_le (by omega) (by omega) (by omega)

lemma examDelay_lt_runLen (κ : ℕ) : examDelay n κ < runLen n κ := by
  unfold runLen
  nlinarith

lemma lt_runLen (κ : ℕ) : κ < runLen n κ := by
  unfold runLen
  nlinarith

variable [NeZero n]

/-- A block of kind `κ` starts at `r`. -/
def IsBlock (κ r : ℕ) (o : ℕ → Outcome n) : Prop :=
  ∃ a, r = a + runLen n κ + 1 ∧ (∀ i < runLen n κ, (o (a + i)).1 = 0) ∧
    (o (a + runLen n κ)).1 ≠ 0 ∧ ∀ b < a, ∃ i < runLen n κ, (o (b + i)).1 ≠ 0

lemma IsBlock.congr {κ r t : ℕ} {o o' : ℕ → Outcome n} (h : IsBlock κ r o) (hr : r ≤ t)
    (ho : ∀ s < t, o s = o' s) : IsBlock κ r o' := by
  obtain ⟨a, h1, h2, h3, h4⟩ := h
  refine ⟨a, h1, fun i hi ↦ ?_, ?_, fun b hb ↦ ?_⟩
  · rw [← ho _ (by omega)]; exact h2 i hi
  · rw [← ho _ (by omega)]; exact h3
  · obtain ⟨i, hi, h5⟩ := h4 b hb
    exact ⟨i, hi, by rw [← ho _ (by omega)]; exact h5⟩

lemma isBlock_congr {κ r t : ℕ} {o o' : ℕ → Outcome n} (hr : r ≤ t) (ho : ∀ s < t, o s = o' s) :
    IsBlock κ r o ↔ IsBlock κ r o' :=
  ⟨fun h ↦ h.congr hr ho, fun h ↦ h.congr hr fun s hs ↦ (ho s hs).symm⟩

lemma IsBlock.lt {κ r : ℕ} {o : ℕ → Outcome n} (h : IsBlock κ r o) : κ < r := by
  obtain ⟨a, h1, -⟩ := h
  have := lt_runLen (n := n) κ
  omega

lemma IsBlock.unique {κ r r' : ℕ} {o : ℕ → Outcome n} (h : IsBlock κ r o) (h' : IsBlock κ r' o) :
    r = r' := by
  obtain ⟨a, h1, h2, -, h4⟩ := h
  obtain ⟨a', h1', h2', -, h4'⟩ := h'
  rcases lt_trichotomy a a' with h | h | h
  · obtain ⟨i, hi, h5⟩ := h4' a h
    exact absurd (h2 i hi) h5
  · omega
  · obtain ⟨i, hi, h5⟩ := h4 a' h
    exact absurd (h2' i hi) h5

/-- A block has ended when a block of a larger kind starts. -/
lemma IsBlock.lt_of_lt {κ κ' r r' : ℕ} {o : ℕ → Outcome n} (h : IsBlock κ r o)
    (h' : IsBlock κ' r' o) (hκ : κ < κ') : r + examDelay n κ < r' := by
  obtain ⟨a, h1, h2, h3, h4⟩ := h
  obtain ⟨a', h1', h2', h3', h4'⟩ := h'
  have hr := runLen_strictMono (n := n) hκ
  have hd := examDelay_lt_runLen (n := n) κ
  have h5 : ¬ a' < a := fun h ↦ by
    obtain ⟨i, hi, h5⟩ := h4 a' h
    exact h5 (h2' i (by omega))
  have h6 : a + runLen n κ < a' := by
    by_contra h6
    refine h3 ?_
    have := h2' (a + runLen n κ - a') (by omega)
    rwa [show a' + (a + runLen n κ - a') = a + runLen n κ by omega] at this
  omega

/-- The period `t` lies in the block of kind `κ` that starts at `r`. -/
def InBlock (κ r t : ℕ) (o : ℕ → Outcome n) : Prop :=
  IsBlock κ r o ∧ r ≤ t ∧ t ≤ r + examDelay n κ

lemma InBlock.unique {κ κ' r r' t : ℕ} {o : ℕ → Outcome n} (h : InBlock κ r t o)
    (h' : InBlock κ' r' t o) : κ' = κ ∧ r' = r := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨h1', h2', h3'⟩ := h'
  rcases lt_trichotomy κ κ' with h | h | h
  · have := h1.lt_of_lt h1' h; omega
  · subst h; exact ⟨rfl, h1'.unique h1⟩
  · have := h1'.lt_of_lt h1 h; omega

/-- The examination of the block of kind `κ` that starts at `r` is in period `t`. -/
def ExamAt (κ r t : ℕ) (o : ℕ → Outcome n) : Prop :=
  IsBlock κ r o ∧ t = r + examDelay n κ

lemma ExamAt.inBlock {κ r t : ℕ} {o : ℕ → Outcome n} (h : ExamAt κ r t o) : InBlock κ r t o :=
  ⟨h.1, by have := h.2; omega, h.2.le⟩

lemma ExamAt.congr {κ r t : ℕ} {o o' : ℕ → Outcome n} (h : ExamAt κ r t o)
    (ho : ∀ s < t, o s = o' s) : ExamAt κ r t o' :=
  ⟨h.1.congr (t := t) (by have := h.2; omega) ho, h.2⟩

/-- The value of `F` at the pair for which `P` holds, and `0` if there is no such pair. -/
def pick {M : Type*} [AddCommMonoid M] (P : ℕ → ℕ → Prop) (t : ℕ) (F : ℕ → ℕ → M) : M :=
  open Classical in
  ∑ κ ∈ Finset.range (t + 1), ∑ r ∈ Finset.range (t + 1), if P κ r then F κ r else 0

lemma pick_eq {M : Type*} [AddCommMonoid M] {P : ℕ → ℕ → Prop} {t κ r : ℕ} {F : ℕ → ℕ → M}
    (h : P κ r) (hκ : κ ≤ t) (hr : r ≤ t) (hu : ∀ κ' r', P κ' r' → κ' = κ ∧ r' = r) :
    pick P t F = F κ r := by
  classical
  unfold pick
  rw [Finset.sum_eq_single_of_mem κ (Finset.mem_range.2 (by omega)) fun κ' _ hne ↦
    Finset.sum_eq_zero fun r' _ ↦ ite_eq_right fun h' ↦ hne (hu _ _ h').1,
    Finset.sum_eq_single_of_mem r (Finset.mem_range.2 (by omega)) fun r' _ hne ↦
      ite_eq_right fun h' ↦ hne (hu _ _ h').2, ite_eq_left h]

lemma pick_eq_zero {M : Type*} [AddCommMonoid M] {P : ℕ → ℕ → Prop} {t : ℕ} {F : ℕ → ℕ → M}
    (h : ∀ κ r, ¬P κ r) : pick P t F = 0 := by
  classical
  exact Finset.sum_eq_zero fun κ _ ↦ Finset.sum_eq_zero fun r _ ↦ ite_eq_right (h κ r)

lemma InBlock.pick {M : Type*} [AddCommMonoid M] {κ r t : ℕ} {o : ℕ → Outcome n}
    (h : InBlock κ r t o) (F : ℕ → ℕ → M) :
    pick (fun κ r ↦ InBlock κ r t o) t F = F κ r :=
  pick_eq h (h.1.lt.le.trans h.2.1) h.2.1 fun _ _ h' ↦ h.unique h'

lemma ExamAt.pick {M : Type*} [AddCommMonoid M] {κ r t : ℕ} {o : ℕ → Outcome n}
    (h : ExamAt κ r t o) (F : ℕ → ℕ → M) :
    pick (fun κ r ↦ ExamAt κ r t o) t F = F κ r :=
  pick_eq h (h.1.lt.le.trans h.inBlock.2.1) h.inBlock.2.1 fun _ _ h' ↦
    h.inBlock.unique h'.inBlock

/-- The score of the examination of a block. -/
def examScore (K : ℝ) (κ r : ℕ) (o : ℕ → Outcome n) : ℝ :=
  qScore K (question n (κ + 1) o r (κ + 1) (nameLen n κ)) (o (r + examDelay n κ)) +
    offset n (κ + 1) o r (κ + 1) (nameLen n κ)

/-- The score of period `t`. It is `0` if there is no examination. -/
def score (K : ℝ) (o : ℕ → Outcome n) (t : ℕ) : ℝ :=
  pick (fun κ r ↦ ExamAt κ r t o) t fun κ r ↦ examScore K κ r o

/-- There is an examination in period `t`. -/
def IsExam (t : ℕ) (o : ℕ → Outcome n) : Prop := ∃ κ r, ExamAt κ r t o

/-- The number of examinations before `t`. -/
def exams (o : ℕ → Outcome n) (t : ℕ) : ℕ :=
  open Classical in ((Finset.range t).filter fun s ↦ IsExam s o).card

/-- There are infinitely many terms, and in the long run their average is bounded below by a positive
number. -/
def Passes (N : ℕ → ℕ) (S : ℕ → ℝ) : Prop :=
  Tendsto N atTop atTop ∧ ∃ q : ℕ, ∀ᶠ t in atTop, (N t : ℝ) ≤ (q + 1) * S t

/-- The test. -/
def test (n : ℕ) [NeZero n] (K : ℝ) : Set (ℕ → Outcome n) :=
  {o | Passes (exams o) fun t ↦ ∑ s ∈ Finset.range t, score K o s}

/-! ## Measurability -/

lemma measurableSet_isBlock (κ r : ℕ) : MeasurableSet {o : ℕ → Outcome n | IsBlock κ r o} := by
  have h (t : ℕ) : MeasurableSet {o : ℕ → Outcome n | (o t).1 = 0} :=
    (measurable_fst.comp (measurable_pi_apply t)) (measurableSet_singleton 0)
  unfold IsBlock
  simp only [Set.ofPred_exists]
  refine .iUnion fun a ↦ ?_
  have h1 : MeasurableSet {o : ℕ → Outcome n | ∀ i < runLen n κ, (o (a + i)).1 = 0} := by
    simp only [Set.ofPred_forall]
    exact .iInter fun i ↦ .iInter fun _ ↦ h _
  have h2 : MeasurableSet
      {o : ℕ → Outcome n | ∀ b < a, ∃ i < runLen n κ, (o (b + i)).1 ≠ 0} := by
    simp only [Set.ofPred_forall, Set.ofPred_exists]
    refine .iInter fun b ↦ .iInter fun _ ↦ .iUnion fun i ↦ ?_
    exact (MeasurableSet.const (i < runLen n κ)).inter (h (b + i)).compl
  exact (MeasurableSet.const (r = a + runLen n κ + 1)).inter
    (h1.inter ((h (a + runLen n κ)).compl.inter h2))

lemma measurableSet_examAt (κ r t : ℕ) : MeasurableSet {o : ℕ → Outcome n | ExamAt κ r t o} :=
  (measurableSet_isBlock κ r).inter (MeasurableSet.const _)

lemma measurableSet_inBlock (κ r t : ℕ) : MeasurableSet {o : ℕ → Outcome n | InBlock κ r t o} :=
  (measurableSet_isBlock κ r).inter (MeasurableSet.const _)

lemma measurableSet_isExam (t : ℕ) : MeasurableSet {o : ℕ → Outcome n | IsExam t o} := by
  unfold IsExam
  simp only [Set.ofPred_exists]
  exact .iUnion fun κ ↦ .iUnion fun r ↦ measurableSet_examAt κ r t

lemma measurable_pick {Ω M : Type*} [MeasurableSpace Ω] [AddCommMonoid M] [MeasurableSpace M]
    [MeasurableAdd₂ M] {P : Ω → ℕ → ℕ → Prop} {F : Ω → ℕ → ℕ → M}
    (hP : ∀ κ r, MeasurableSet {ω | P ω κ r}) (hF : ∀ κ r, Measurable fun ω ↦ F ω κ r) (t : ℕ) :
    Measurable fun ω ↦ pick (P ω) t (F ω) := by
  classical
  unfold pick
  exact Finset.measurable_fun_sum _ fun κ _ ↦ Finset.measurable_fun_sum _ fun r _ ↦
    Measurable.ite (hP κ r) (hF κ r) measurable_const

lemma measurable_examScore (κ r : ℕ) : Measurable (examScore (n := n) K κ r) :=
  (measurable_askedScore K r (κ + 1) (nameLen n κ) (r + examDelay n κ)).add
    (measurable_offset r (κ + 1) (nameLen n κ))

lemma measurable_score (t : ℕ) : Measurable fun o : ℕ → Outcome n ↦ score K o t :=
  measurable_pick (fun κ r ↦ measurableSet_examAt κ r t) (fun κ r ↦ measurable_examScore κ r) t

lemma exams_succ (o : ℕ → Outcome n) (t : ℕ) [Decidable (IsExam t o)] :
    exams o (t + 1) = exams o t + if IsExam t o then 1 else 0 := by
  classical
  unfold exams
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]
  · simp

lemma measurable_exams (t : ℕ) : Measurable fun o : ℕ → Outcome n ↦ exams o t := by
  classical
  induction t with
  | zero => simp [exams]
  | succ t ih =>
    simp only [exams_succ]
    exact ih.add (Measurable.ite (measurableSet_isExam t) measurable_const measurable_const)

theorem measurableSet_test : MeasurableSet (test n K) := by
  have h1 : MeasurableSet {o : ℕ → Outcome n | Tendsto (exams o) atTop atTop} :=
    measurableSet_tendsto (l := atTop) atTop (f := fun t o ↦ exams o t) measurable_exams
  have h2 : MeasurableSet {o : ℕ → Outcome n | ∃ q : ℕ, ∀ᶠ t in atTop,
      (exams o t : ℝ) ≤ (q + 1) * ∑ s ∈ Finset.range t, score K o s} := by
    simp only [eventually_atTop, Set.ofPred_exists, Set.ofPred_forall]
    refine .iUnion fun q ↦ .iUnion fun a ↦ .iInter fun t ↦ .iInter fun _ ↦ measurableSet_le
      (measurable_from_nat.comp (measurable_exams t)) (Measurable.const_mul ?_ _)
    exact Finset.measurable_fun_sum _ fun s _ ↦ measurable_score s
  exact h1.inter h2

/-! ## Every kind occurs at most once -/

lemma eventually_le_kind (o : ℕ → Outcome n) (J : ℕ) :
    ∀ᶠ t in atTop, ∀ κ r, ExamAt κ r t o → J ≤ κ := by
  induction J with
  | zero => exact .of_forall fun _ _ _ _ ↦ Nat.zero_le _
  | succ J ih =>
    by_cases h : ∃ r, IsBlock J r o
    · obtain ⟨r, hr⟩ := h
      filter_upwards [ih, eventually_gt_atTop (r + examDelay n J)] with t h1 h2 κ r' h3
      refine Nat.lt_of_le_of_ne (h1 κ r' h3) fun h4 ↦ ?_
      subst h4
      have := hr.unique h3.1
      have := h3.2
      omega
    · filter_upwards [ih] with t h1 κ r' h3
      exact Nat.lt_of_le_of_ne (h1 κ r' h3) fun h4 ↦ h ⟨r', h4 ▸ h3.1⟩

/-! ## Shifts -/

lemma isBlock_shift {κ r p : ℕ} {o : ℕ → Outcome n} (hp : (o p).1 ≠ 0) (hκ : p < runLen n κ) :
    IsBlock κ (r + 1) o ↔ IsBlock κ r fun t ↦ o (t + 1) := by
  constructor
  · rintro ⟨a, h1, h2, h3, h4⟩
    have h5 : p < a := by
      by_contra h5
      have := h2 (p - a) (by omega)
      rw [show a + (p - a) = p by omega] at this
      exact hp this
    obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
    refine ⟨b, by omega, fun i hi ↦ ?_, ?_, fun c hc ↦ ?_⟩
    · have := h2 i hi; rwa [add_right_comm] at this
    · rwa [add_right_comm] at h3
    · obtain ⟨i, hi, h6⟩ := h4 (c + 1) (by omega)
      exact ⟨i, hi, by rwa [add_right_comm] at h6⟩
  · rintro ⟨a, h1, h2, h3, h4⟩
    refine ⟨a + 1, by omega, fun i hi ↦ ?_, ?_, fun c hc ↦ ?_⟩
    · rw [add_right_comm]; exact h2 i hi
    · rw [add_right_comm]; exact h3
    · rcases Nat.eq_zero_or_pos c with rfl | hc0
      · exact ⟨p, hκ, by simpa using hp⟩
      · obtain ⟨i, hi, h6⟩ := h4 (c - 1) (by omega)
        exact ⟨i, hi, by rw [show c + i = c - 1 + i + 1 by omega]; exact h6⟩

lemma examScore_shift (κ r : ℕ) (o : ℕ → Outcome n) :
    examScore K κ (r + 1) o = examScore K κ r fun t ↦ o (t + 1) := by
  have h1 (x : ℕ) : report o (r + 1) (κ + 1) x = report (fun t ↦ o (t + 1)) r (κ + 1) x := by
    unfold report num
    simp only [show ∀ i, r + 1 + x * (κ + 1) + i = r + x * (κ + 1) + i + 1 from fun i ↦ by omega]
  have h2 : question n (κ + 1) o (r + 1) (κ + 1) (nameLen n κ) =
      question n (κ + 1) (fun t ↦ o (t + 1)) r (κ + 1) (nameLen n κ) := by
    unfold question num
    simp only [show ∀ i, r + 1 + 2 * n * (κ + 1) * (κ + 1) + i =
      r + 2 * n * (κ + 1) * (κ + 1) + i + 1 from fun i ↦ by omega]
  unfold examScore offset
  simp only [h1, h2, add_right_comm r 1]

lemma Passes.congr {N N' : ℕ → ℕ} {S S' : ℕ → ℝ} (h : Passes N S) {c d : ℝ}
    (hN : ∀ᶠ t in atTop, (N' t : ℝ) = N t + c) (hS : ∀ᶠ t in atTop, S' t = S t + d) :
    Passes N' S' := by
  obtain ⟨h1, q, h2⟩ := h
  have h1' : Tendsto (fun t ↦ (N t : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp h1
  refine ⟨?_, q + 1, ?_⟩
  · refine (tendsto_natCast_atTop_iff (R := ℝ)).1 ?_
    exact (tendsto_atTop_add_const_right _ c h1').congr' (hN.mono fun t ht ↦ ht.symm)
  · filter_upwards [hN, hS, h2, h1'.eventually_ge_atTop ((q + 1) * (c - (q + 2) * d)),
      h1'.eventually_ge_atTop 0] with t h3 h4 h5 h6 h7
    rw [h3, h4]
    have hq : (0 : ℝ) < q + 1 := by positivity
    have h8 : c - (q + 2) * d ≤ N t / (q + 1) := by rw [le_div_iff₀ hq]; linarith
    have h9 : (N t : ℝ) / (q + 1) ≤ S t := by rw [div_le_iff₀ hq]; linarith
    push_cast
    nlinarith

lemma passes_shift {N : ℕ → ℕ} {S : ℕ → ℝ} :
    Passes (fun t ↦ N (t + 1)) (fun t ↦ S (t + 1)) ↔ Passes N S := by
  unfold Passes
  rw [tendsto_add_atTop_iff_nat (f := N) 1]
  refine and_congr Iff.rfl (exists_congr fun q ↦ ?_)
  constructor
  · intro h
    obtain ⟨M, hM⟩ := eventually_atTop.1 h
    filter_upwards [eventually_ge_atTop (M + 1)] with t ht
    obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
    exact hM s (by omega)
  · exact fun h ↦ (tendsto_add_atTop_nat 1).eventually h

theorem shiftInvariant_test : ShiftInvariant (test n K) := by
  classical
  intro o
  set o' : ℕ → Outcome n := fun t ↦ o (t + 1) with ho'
  by_cases h : ∀ p, (o p).1 = 0
  · have h1 (o : ℕ → Outcome n) (h : ∀ p, (o p).1 = 0) : o ∉ test n K := by
      rintro ⟨h2, -⟩
      have h3 (t : ℕ) : exams o t = 0 := by
        refine Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 ?_)
        rintro s - ⟨κ, r, ⟨a, -, -, h4, -⟩, -⟩
        exact h4 (h _)
      simp only [funext h3] at h2
      obtain ⟨t, ht⟩ := (h2.eventually_gt_atTop 0).exists
      exact lt_irrefl _ ht
    exact iff_of_false (h1 _ fun p ↦ h _) (h1 _ h)
  push Not at h
  obtain ⟨p, hp⟩ := h
  have h1 := (eventually_le_kind o' p).and
    ((tendsto_add_atTop_nat 1).eventually (eventually_le_kind o p))
  obtain ⟨M, hM⟩ := eventually_atTop.1 h1
  have h2 (t : ℕ) (ht : M ≤ t) (κ r : ℕ) : ExamAt κ (r + 1) (t + 1) o ↔ ExamAt κ r t o' := by
    constructor
    · intro h
      exact ⟨(isBlock_shift hp (((hM t ht).2 _ _ h).trans_lt (lt_runLen κ))).1 h.1,
        by have := h.2; omega⟩
    · intro h
      exact ⟨(isBlock_shift hp (((hM t ht).1 _ _ h).trans_lt (lt_runLen κ))).2 h.1,
        by have := h.2; omega⟩
  have h3 (t : ℕ) (ht : M ≤ t) : IsExam (t + 1) o ↔ IsExam t o' := by
    constructor
    · rintro ⟨κ, r, h⟩
      obtain ⟨r, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by have := h.1.lt; omega⟩
      exact ⟨κ, r, (h2 t ht κ r).1 h⟩
    · rintro ⟨κ, r, h⟩
      exact ⟨κ, r + 1, (h2 t ht κ r).2 h⟩
  have h4 (t : ℕ) (ht : M ≤ t) : score K o (t + 1) = score K o' t := by
    by_cases h : IsExam t o'
    · obtain ⟨κ, r, h⟩ := h
      unfold score
      rw [h.pick, ((h2 t ht κ r).2 h).pick, examScore_shift]
    · unfold score
      rw [pick_eq_zero fun κ r h' ↦ h ⟨κ, r, h'⟩,
        pick_eq_zero fun κ r h' ↦ h ((h3 t ht).1 ⟨κ, r, h'⟩)]
  have h5 : ∀ t, M ≤ t → (exams o (t + 1) : ℝ) = exams o' t + (exams o (M + 1) - exams o' M) ∧
      ∑ s ∈ Finset.range (t + 1), score K o s = ∑ s ∈ Finset.range t, score K o' s +
        (∑ s ∈ Finset.range (M + 1), score K o s - ∑ s ∈ Finset.range M, score K o' s) := by
    refine Nat.le_induction ⟨by ring, by ring⟩ fun t ht ih ↦ ⟨?_, ?_⟩
    · rw [exams_succ o (t + 1), exams_succ o' t, h3 t ht]
      push_cast
      rw [ih.1]; ring
    · rw [Finset.sum_range_succ _ (t + 1), ih.2, Finset.sum_range_succ _ t, h4 t ht]; ring
  change Passes _ _ ↔ Passes _ _
  rw [← passes_shift (N := exams o)]
  constructor
  · intro h
    exact h.congr ((eventually_ge_atTop M).mono fun t ht ↦ (h5 t ht).1)
      ((eventually_ge_atTop M).mono fun t ht ↦ (h5 t ht).2)
  · intro h
    refine h.congr (c := -(exams o (M + 1) - exams o' M))
      (d := -(∑ s ∈ Finset.range (M + 1), score K o s - ∑ s ∈ Finset.range M, score K o' s))
      ((eventually_ge_atTop M).mono fun t ht ↦ ?_) ((eventually_ge_atTop M).mono fun t ht ↦ ?_)
    · rw [(h5 t ht).1]; ring
    · rw [(h5 t ht).2]; ring

/-! ## Examinations are rare -/

lemma exams_le (o : ℕ → Outcome n) (t : ℕ) : ∀ J, (∀ s < t, ∀ κ r, ExamAt κ r s o → κ < J) →
    exams o t ≤ J := by
  classical
  induction t with
  | zero => intro J _; simp [exams]
  | succ t ih =>
    intro J hJ
    rw [exams_succ]
    split_ifs with h
    · obtain ⟨κ, r, h⟩ := h
      have h1 := hJ t (by omega) κ r h
      have h2 := ih κ fun s hs κ' r' h' ↦ by
        by_contra h3
        rcases Nat.lt_or_eq_of_le (not_lt.1 h3) with h4 | h4
        · have := h.1.lt_of_lt h'.1 h4
          have := h.2; have := h'.2; omega
        · subst h4
          have := h.1.unique h'.1
          have := h.2; have := h'.2; omega
      omega
    · exact ih J fun s hs ↦ hJ s (by omega)

lemma exams_sq_le (o : ℕ → Outcome n) (t : ℕ) : exams o t ^ 2 ≤ 2 * t := by
  classical
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · simp [exams]
    obtain ⟨t, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
    rw [exams_succ]
    split_ifs with h
    · obtain ⟨κ, r, h⟩ := h
      have hlt : ∀ s < t, ∀ κ' r', ExamAt κ' r' s o → κ' < κ := fun s hs κ' r' h' ↦ by
        by_contra h3
        rcases Nat.lt_or_eq_of_le (not_lt.1 h3) with h4 | h4
        · have := h.1.lt_of_lt h'.1 h4
          have := h.2; have := h'.2; omega
        · subst h4
          have := h.1.unique h'.1
          have := h.2; have := h'.2; omega
      have h1 := exams_le o t κ hlt
      have h2 : exams o t = exams o r := by
        unfold exams
        congr 1
        ext s
        simp only [Finset.mem_filter, Finset.mem_range]
        refine ⟨fun ⟨h3, h4⟩ ↦ ⟨?_, h4⟩, fun ⟨h3, h4⟩ ↦ ⟨by have := h.2; omega, h4⟩⟩
        obtain ⟨κ', r', h5⟩ := h4
        have := h5.1.lt_of_lt h.1 (hlt s h3 _ _ h5)
        have := h5.2; omega
      have h3 := ih r (by have := h.2; omega)
      have h4 : κ + 1 ≤ examDelay n κ := by
        have : 0 < n := NeZero.pos n
        unfold examDelay
        nlinarith [Nat.mul_le_mul_right ((κ + 1) * (κ + 1)) (show 1 ≤ 2 * n by omega)]
      rw [h2] at h1 ⊢
      have := h.2
      nlinarith
    · have := ih t (by omega)
      rw [add_zero]
      omega

end BetterInformed

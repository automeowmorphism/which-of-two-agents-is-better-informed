module

public import BetterInformed.Values

/-!
# Announcing numbers and choosing a question

The maker announces a number for every question, in binary, through its choices. The adviser then
names a question in binary.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter

namespace BetterInformed

variable {n : ℕ} {SD SA : Type*} [MeasurableSpace SD] [MeasurableSpace SA] {K : ℝ}
  {μ : Environment n SD SA} {k : ℕ}

/-! ## Questions -/

/-- A question is asked to the maker (`0`) or the adviser (`1`). It has an arm and the number of a
threshold. -/
def questionEquiv (n k : ℕ) : Fin (2 * n * k) ≃ (Fin 2 × Fin n) × Fin k :=
  finProdFinEquiv.symm.trans (Equiv.prodCongr finProdFinEquiv.symm (Equiv.refl _))

/-- Whether the question is for the maker. -/
def ForMaker (x : Fin (2 * n * k)) : Prop := (questionEquiv n k x).1.1 = 0

instance (x : Fin (2 * n * k)) : Decidable (ForMaker x) := by unfold ForMaker; infer_instance

/-- The arm of the question. -/
def arm (x : Fin (2 * n * k)) : Fin n := (questionEquiv n k x).1.2

/-- The threshold of the question. -/
def threshold (x : Fin (2 * n * k)) : ℝ := (((questionEquiv n k x).2.val + 1 : ℕ) : ℝ) / k

/-- The score of a question. -/
def qScore (K : ℝ) (x : Fin (2 * n * k)) (o : Outcome n) : ℝ :=
  if ForMaker x then makerScore K (arm x) (threshold x) o
  else adviserScore K (arm x) (threshold x) o

/-- The expected score of a question if both agents play well. -/
def qValue (K : ℝ) (μ : Environment n SD SA) (x : Fin (2 * n * k)) : ℝ :=
  if ForMaker x then examValue K μ makerSignal (arm x) (threshold x)
  else -examValue K μ adviserSignal (arm x) (threshold x)

lemma threshold_mem (x : Fin (2 * n * k)) : threshold x ∈ Set.Icc (0 : ℝ) 1 := by
  have h := (questionEquiv n k x).2.isLt
  have hk : (0 : ℝ) < k := by exact_mod_cast (Nat.zero_le _).trans_lt h
  exact ⟨by unfold threshold; positivity, (div_le_one hk).2 (by exact_mod_cast h)⟩

lemma abs_qScore_le (x : Fin (2 * n * k)) (o : Outcome n) : |qScore K x o| ≤ 1 := by
  unfold qScore
  split_ifs
  · exact abs_makerScore_le (threshold_mem x) _ _
  · exact abs_adviserScore_le (threshold_mem x) _ _

lemma measurable_qScore (K : ℝ) (x : Fin (2 * n * k)) :
    Measurable (qScore K x : Outcome n → ℝ) := by
  unfold qScore
  split_ifs
  · exact measurable_makerScore K _ _
  · exact measurable_adviserScore K _ _

lemma examValue_mem (hK : 1 < K) (hμ : PayoffsInRange K μ) {S : Type*} [MeasurableSpace S]
    {signal : State n SD SA → S} (hs : Measurable signal) (i : Fin n) {c : ℝ}
    (hc : c ∈ Set.Icc (0 : ℝ) 1) : examValue K μ signal i c ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨integral_nonneg fun x ↦ le_max_left _ _, ?_⟩
  calc _ ≤ ∫ _ : State n SD SA, (1 : ℝ) ∂(μ : Measure (State n SD SA)) := by
        refine integral_mono_ae (integrable_max hμ signal i c) (integrable_const _) ?_
        filter_upwards [posteriorMean_mem hμ hs i] with x hx
        have : 0 ≤ (posteriorMean μ signal i x - 1) / (K - 1) :=
          div_nonneg (by linarith [hx.1]) (by linarith)
        exact max_le zero_le_one (by linarith [hc.2])
    _ = 1 := by simp

lemma abs_qValue_le (hK : 1 < K) (hμ : PayoffsInRange K μ) (x : Fin (2 * n * k)) :
    |qValue K μ x| ≤ 1 := by
  unfold qValue
  split_ifs
  · have h := examValue_mem hK hμ measurable_makerSignal (arm x) (threshold_mem x)
    exact abs_le.2 ⟨by linarith [h.1], h.2⟩
  · have h := examValue_mem hK hμ measurable_adviserSignal (arm x) (threshold_mem x)
    exact abs_le.2 ⟨by linarith [h.2], by linarith [h.1]⟩

/-- The mean value of all questions. -/
def meanValue (K : ℝ) (μ : Environment n SD SA) (k : ℕ) : ℝ :=
  (∑ x : Fin (2 * n * k), qValue K μ x) / (2 * n * k)

/-- The difference of the errors, in the scale of the scores. -/
def advantage (K : ℝ) (μ : Environment n SD SA) : ℝ :=
  (error μ adviserSignal - error μ makerSignal) / (4 * n * (K - 1) ^ 2)

theorem abs_meanValue_sub_le (hn : 0 < n) (hK : 1 < K) (hμ : PayoffsInRange K μ) (hk : 0 < k) :
    |meanValue K μ k - advantage K μ| ≤ 1 / (4 * (k : ℝ)) := by
  have h := mean_examValue hn hK hμ hk
  have h1 : ∑ x : Fin (2 * n * k), qValue K μ x = ∑ i, ∑ l ∈ Finset.range k,
      (examValue K μ makerSignal i (((l + 1 : ℕ) : ℝ) / k) -
        examValue K μ adviserSignal i (((l + 1 : ℕ) : ℝ) / k)) := by
    let F : (Fin 2 × Fin n) × Fin k → ℝ := fun q ↦
      if q.1.1 = 0 then examValue K μ makerSignal q.1.2 (((q.2.val + 1 : ℕ) : ℝ) / k)
      else -examValue K μ adviserSignal q.1.2 (((q.2.val + 1 : ℕ) : ℝ) / k)
    have h2 : ∑ x : Fin (2 * n * k), qValue K μ x = ∑ q, F q :=
      Equiv.sum_comp (questionEquiv n k) F
    rw [h2]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, F, ite_true, one_ne_zero, ite_false]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib, Finset.sum_range fun l ↦
      (examValue K μ makerSignal i (((l + 1 : ℕ) : ℝ) / k) -
        examValue K μ adviserSignal i (((l + 1 : ℕ) : ℝ) / k))]
    exact Finset.sum_congr rfl fun l _ ↦ by ring
  rw [← h1] at h
  exact h

/-! ## Numbers written by actions -/

variable [NeZero n]

lemma one_ne_zero_arm (hn : 2 ≤ n) : (1 : Fin n) ≠ 0 := by
  intro h
  have h1 := congrArg Fin.val h
  rw [Fin.val_one', Nat.mod_eq_of_lt (by omega), Fin.val_zero] at h1
  exact one_ne_zero h1

/-- The arm that stands for the binary digit `i` of `z`. -/
def bitArm (n z i : ℕ) [NeZero n] : Fin n := if z.testBit i then 1 else 0

/-- The number that the arms `a r, …, a (r + w - 1)` spell. Arm `0` stands for the digit `0`. -/
def num (a : ℕ → Fin n) (r w : ℕ) : ℕ :=
  ∑ i ∈ Finset.range w, if a (r + i) = 0 then 0 else 2 ^ i

lemma num_congr {a b : ℕ → Fin n} {r w : ℕ} (h : ∀ i < w, a (r + i) = b (r + i)) :
    num a r w = num b r w :=
  Finset.sum_congr rfl fun i hi ↦ by rw [h i (Finset.mem_range.1 hi)]

lemma num_eq (hn : 2 ≤ n) {a : ℕ → Fin n} {r w z : ℕ} (hz : z < 2 ^ w)
    (h : ∀ i < w, a (r + i) = bitArm n z i) : num a r w = z := by
  have h10 := one_ne_zero_arm hn
  have key (v : ℕ) (hv : v ≤ w) : num a r v = z % 2 ^ v := by
    induction v with
    | zero => simp [num, Nat.mod_one]
    | succ v ih =>
      have h1 := ih (by omega)
      unfold num at h1 ⊢
      rw [Finset.sum_range_succ, h1, h v (by omega), Nat.mod_pow_succ, bitArm,
        Nat.testBit_eq_decide_div_mod_eq]
      rcases Nat.mod_two_eq_zero_or_one (z / 2 ^ v) with h2 | h2 <;> simp [h2, h10]
  rw [key w le_rfl, Nat.mod_eq_of_lt hz]

/-- The announced number for the question `x`, in a block that starts at `r`, with `w` digits. -/
def report (o : ℕ → Outcome n) (r w x : ℕ) : ℝ :=
  -1 + 2 * num (fun t ↦ (o t).1) (r + x * w) w / 2 ^ w

lemma num_lt (a : ℕ → Fin n) (r w : ℕ) : num a r w < 2 ^ w := by
  induction w with
  | zero => simp [num]
  | succ w ih =>
    unfold num at ih ⊢
    rw [Finset.sum_range_succ, pow_succ]
    split_ifs <;> omega

lemma abs_report_le (o : ℕ → Outcome n) (r w x : ℕ) : |report o r w x| ≤ 1 := by
  have h : (num (fun t ↦ (o t).1) (r + x * w) w : ℝ) ≤ 2 ^ w := by
    exact_mod_cast (num_lt _ _ _).le
  have h1 : (num (fun t ↦ (o t).1) (r + x * w) w : ℝ) / 2 ^ w ≤ 1 :=
    (div_le_one (by positivity)).2 h
  have h2 : 0 ≤ (num (fun t ↦ (o t).1) (r + x * w) w : ℝ) / 2 ^ w := by positivity
  unfold report
  rw [mul_div_assoc]
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- The number that is written to announce the value `v`, rounded down. -/
def level (v : ℝ) (w : ℕ) : ℕ := min ⌊(v + 1) / 2 * 2 ^ w⌋₊ (2 ^ w - 1)

lemma level_lt (v : ℝ) (w : ℕ) : level v w < 2 ^ w :=
  (min_le_right _ _).trans_lt (Nat.sub_lt (by positivity) one_pos)

lemma report_level {v : ℝ} (hv : |v| ≤ 1) (w : ℕ) :
    -1 + 2 * (level v w : ℝ) / 2 ^ w ≤ v ∧ v ≤ -1 + 2 * (level v w : ℝ) / 2 ^ w + 2 / 2 ^ w := by
  have h1 := abs_le.1 hv
  have hp : (0 : ℝ) < 2 ^ w := by positivity
  have h2 : (0 : ℝ) ≤ (v + 1) / 2 * 2 ^ w := mul_nonneg (by linarith [h1.1]) hp.le
  constructor
  · have h3 : (level v w : ℝ) ≤ (v + 1) / 2 * 2 ^ w :=
      (Nat.cast_le.2 (min_le_left _ _)).trans (Nat.floor_le h2)
    have h4 : 2 * (level v w : ℝ) / 2 ^ w ≤ v + 1 := by rw [div_le_iff₀ hp]; linarith
    linarith
  · have h3 : (v + 1) / 2 * 2 ^ w ≤ (level v w : ℝ) + 1 := by
      unfold level
      rcases le_total ⌊(v + 1) / 2 * 2 ^ w⌋₊ (2 ^ w - 1) with h | h
      · rw [min_eq_left h]; exact (Nat.lt_floor_add_one _).le
      · rw [min_eq_right h]
        have h5 : ((2 ^ w - 1 : ℕ) : ℝ) + 1 = 2 ^ w := by
          rw [Nat.cast_sub Nat.one_le_two_pow]; push_cast; ring
        rw [h5]
        nlinarith [h1.2]
    have h4 : v + 1 ≤ 2 * (level v w : ℝ) / 2 ^ w + 2 / 2 ^ w := by
      rw [← add_div, le_div_iff₀ hp]; linarith
    linarith

variable [NeZero k]

/-- The question that the adviser names. -/
def question (n k : ℕ) [NeZero n] [NeZero k] (o : ℕ → Outcome n) (r w g : ℕ) : Fin (2 * n * k) :=
  Fin.ofNat (2 * n * k) (num (fun t ↦ (o t).2.1) (r + 2 * n * k * w) g)

/-- The number that is added to the score of the question: the mean of all announced numbers minus
the one for this question. -/
def offset (n k : ℕ) [NeZero n] [NeZero k] (o : ℕ → Outcome n) (r w g : ℕ) : ℝ :=
  (∑ x : Fin (2 * n * k), report o r w x) / (2 * n * k) - report o r w (question n k o r w g)

lemma card_pos (n k : ℕ) [NeZero n] [NeZero k] : (0 : ℝ) < 2 * n * k := by
  have h1 : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  have h2 : (0 : ℝ) < k := by exact_mod_cast NeZero.pos k
  positivity

lemma abs_mean_le {f : Fin (2 * n * k) → ℝ} (hf : ∀ x, |f x| ≤ 1) :
    |(∑ x, f x) / (2 * n * k)| ≤ 1 := by
  have h := card_pos n k
  rw [abs_div, abs_of_pos h, div_le_one h]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ 1 fun x _ ↦ hf x).trans ?_)
  simp

lemma abs_offset_le (o : ℕ → Outcome n) (r w g : ℕ) : |offset n k o r w g| ≤ 2 := by
  have h1 := abs_le.1 (abs_mean_le (n := n) (k := k) fun x ↦ abs_report_le o r w x)
  have h2 := abs_le.1 (abs_report_le o r w (question n k o r w g))
  exact abs_le.2 ⟨by unfold offset; linarith, by unfold offset; linarith⟩

/-- If the maker announces the numbers `V x`, rounded down, then every choice of the question gives at
least the mean of all `V x`, up to the rounding. -/
lemma le_offset (hn : 2 ≤ n) {V : Fin (2 * n * k) → ℝ} (hV : ∀ x, |V x| ≤ 1)
    {o : ℕ → Outcome n} {r w g : ℕ}
    (h : ∀ x : Fin (2 * n * k), ∀ i < w, (o (r + x * w + i)).1 = bitArm n (level (V x) w) i) :
    (∑ x, V x) / (2 * n * k) - 2 / 2 ^ w ≤
      V (question n k o r w g) + offset n k o r w g := by
  have hm := card_pos n k
  have h1 (x : Fin (2 * n * k)) : report o r w x = -1 + 2 * (level (V x) w : ℝ) / 2 ^ w := by
    rw [report, num_eq hn (level_lt (V x) w) (h x)]
  have h2 (x) := report_level (hV x) w
  simp only [← h1] at h2
  have h3 : ∑ x, V x ≤ ∑ x : Fin (2 * n * k), (report o r w x + 2 / 2 ^ w) :=
    Finset.sum_le_sum fun x _ ↦ (h2 x).2
  have h4 : (∑ x, V x) / (2 * n * k) ≤
      (∑ x : Fin (2 * n * k), report o r w x) / (2 * n * k) + 2 / 2 ^ w := by
    rw [div_add' _ _ _ hm.ne']
    refine div_le_div_of_nonneg_right (h3.trans (le_of_eq ?_)) hm.le
    rw [Finset.sum_add_distrib]; simp; ring
  have h5 := (h2 (question n k o r w g)).1
  unfold offset
  linarith

/-- The question with the smallest value of `V x` minus the announced number. -/
def bestQuestion (V : Fin (2 * n * k) → ℝ) (o : ℕ → Outcome n) (r w : ℕ) : Fin (2 * n * k) :=
  (Finite.exists_min fun x : Fin (2 * n * k) ↦ V x - report o r w x).choose

/-- If the adviser names the best question, then the maker gets at most the mean of all `V x`. -/
lemma offset_le (hn : 2 ≤ n) (V : Fin (2 * n * k) → ℝ) {o : ℕ → Outcome n} {r w g : ℕ}
    (hg : 2 * n * k ≤ 2 ^ g)
    (h : ∀ i < g, (o (r + 2 * n * k * w + i)).2.1 = bitArm n (bestQuestion V o r w).val i) :
    V (question n k o r w g) + offset n k o r w g ≤ (∑ x, V x) / (2 * n * k) := by
  have hm := card_pos n k
  have h1 : question n k o r w g = bestQuestion V o r w := by
    rw [question, num_eq hn ((bestQuestion V o r w).isLt.trans_le hg) h]
    ext
    simp
  have h2 (x) := (Finite.exists_min fun x : Fin (2 * n * k) ↦ V x - report o r w x).choose_spec x
  have h3 : ∑ _x : Fin (2 * n * k), (V (bestQuestion V o r w) - report o r w (bestQuestion V o r w))
      ≤ ∑ x : Fin (2 * n * k), (V x - report o r w x) := Finset.sum_le_sum fun x _ ↦ h2 x
  rw [Finset.sum_sub_distrib (s := Finset.univ) (f := V)] at h3
  have h4 : V (bestQuestion V o r w) - report o r w (bestQuestion V o r w) ≤
      (∑ x, V x) / (2 * n * k) - (∑ x : Fin (2 * n * k), report o r w x) / (2 * n * k) := by
    rw [← sub_div, le_div_iff₀ hm]
    refine le_trans (le_of_eq ?_) h3
    rw [Finset.sum_const, nsmul_eq_mul]
    simp only [Finset.card_univ, Fintype.card_fin]
    push_cast
    ring
  unfold offset
  rw [h1]
  linarith

/-! ## Answers -/

/-- The answer of the maker to a question. Here `f i` gives the posterior mean of arm `i`. -/
def makerAnswer (K : ℝ) (f : Fin n → SD → ℝ) (x : Fin (2 * n * k)) (s : SD) : Fin n :=
  open Classical in
  if ¬ForMaker x ∨ (f (arm x) s - 1) / (K - 1) < threshold x then arm x else arm x + 1

/-- The answer of the adviser to a question. -/
def adviserAnswer (K : ℝ) (f : Fin n → SA → ℝ) (x : Fin (2 * n * k)) (s : SA) : Fin n :=
  open Classical in
  if ForMaker x then 0 else
    if (f (arm x) s - 1) / (K - 1) < threshold x then arm x else arm x + 1

lemma add_one_ne (hn : 2 ≤ n) (i : Fin n) : i + 1 ≠ i := by
  simpa using one_ne_zero_arm hn

variable {order : MoveOrder} {maker : Strategy n SD} {adviser : Strategy n SA} {t : ℕ}
  {ω : ℕ → Draw n SD SA}

omit [NeZero k] in
lemma qValue_le_integral (hn : 2 ≤ n) (hK : 1 < K) (hμ : PayoffsInRange K μ) {f : Fin n → SD → ℝ}
    (hf : ∀ i, Measurable (f i))
    (h : ∀ i x, posteriorMean μ makerSignal i x = f i (makerSignal x)) (q : Fin (2 * n * k))
    (hd : ∀ x, (play order maker adviser (Function.update ω t x) t).1 =
      makerAnswer K f q x.1.2.1) :
    qValue K μ q ≤
      ∫ x, qScore K q (play order maker adviser (Function.update ω t x) t) ∂drawLaw μ := by
  unfold qValue qScore
  split_ifs with hq
  · refine maker_makerScore hK hμ (threshold_mem q) (hf _) (h _) fun x ↦ ?_
    rw [hd, makerAnswer]
    split_ifs with h1
    · simpa [hq] using h1
    · simpa [hq, add_one_ne hn] using h1
  · refine maker_adviserScore hK hμ (threshold_mem q) fun x ↦ ?_
    rw [hd, makerAnswer]
    simp [hq]

omit [NeZero k] in
lemma integral_le_qValue (hn : 2 ≤ n) (hK : 1 < K) (hμ : PayoffsInRange K μ) {f : Fin n → SA → ℝ}
    (hf : ∀ i, Measurable (f i))
    (h : ∀ i x, posteriorMean μ adviserSignal i x = f i (adviserSignal x)) (q : Fin (2 * n * k))
    (ha : ∀ x, (play order maker adviser (Function.update ω t x) t).2.1 =
      adviserAnswer K f q x.1.2.2) :
    ∫ x, qScore K q (play order maker adviser (Function.update ω t x) t) ∂drawLaw μ ≤
      qValue K μ q := by
  unfold qValue qScore
  split_ifs with hq
  · exact adviser_makerScore hK hμ (a := 0) (threshold_mem q) fun x ↦ by
      rw [ha, adviserAnswer]; simp [hq]
  · refine adviser_adviserScore hK hμ (threshold_mem q) (hf _) (h _) fun x ↦ ?_
    rw [ha, adviserAnswer, ite_eq_right hq]
    split_ifs with h1
    · simpa using h1
    · simpa [add_one_ne hn] using h1

end BetterInformed

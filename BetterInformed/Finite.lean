module

public import BetterInformed.Rules

/-!
# The finite test
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter

namespace BetterInformed

variable {n : ℕ} {SD SA : Type*} [MeasurableSpace SD] [MeasurableSpace SA] {K : ℝ}
  {k : ℕ} [NeZero n] [NeZero k]

/-- The score of one block at time `0` with `N` examinations. -/
def finiteScore (n k : ℕ) [NeZero n] [NeZero k] (K : ℝ) (w g N : ℕ) (o : ℕ → Outcome n) : ℝ :=
  (∑ j ∈ Finset.range N, qScore K (question n k o 0 w g) (o (2 * n * k * w + g + j))) / N +
    offset n k o 0 w g

lemma finiteScore_congr {o o' : ℕ → Outcome n} {w g N : ℕ}
    (h : ∀ t < 2 * n * k * w + g + N, o t = o' t) :
    finiteScore n k K w g N o = finiteScore n k K w g N o' := by
  unfold finiteScore
  have h1 : ∀ s < 2 * n * k * w + g, o s = o' s := fun s hs ↦ h s (by omega)
  rw [question_congr (t := 2 * n * k * w + g) (by omega) h1,
    offset_congr (t := 2 * n * k * w + g) (by omega) h1]
  congr 2
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [h _ (by have := Finset.mem_range.1 hj; omega)]

lemma measurable_finiteScore (w g N : ℕ) :
    Measurable (finiteScore n k K w g N) :=
  ((Finset.measurable_fun_sum _ fun _ _ ↦ measurable_askedScore K 0 w g _).div_const _).add
    (measurable_offset 0 w g)

/-- The periods of the examinations. -/
def examPeriods (X : Type*) (E N t : ℕ) : Set X := {_x | E ≤ t ∧ t < E + N}

lemma count_examPeriods {X : ℕ → Type*} [∀ t, MeasurableSpace (X t)] (E N : ℕ) (ω : ∀ t, X t) :
    count (examPeriods (∀ t, X t) E N) (E + N) ω = N := by
  classical
  unfold count
  have : (Finset.range (E + N)).filter (fun s ↦ ω ∈ examPeriods (∀ t, X t) E N s) =
      Finset.Ico E (E + N) := by
    ext s
    rw [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.2, h⟩⟩
  rw [this]; simp

lemma sum_examPeriods {E N : ℕ} {y : ℕ → ℝ} (h : ∀ t < E, y t = 0) :
    ∑ s ∈ Finset.range (E + N), y s = ∑ j ∈ Finset.range N, y (E + j) := by
  rw [Finset.sum_range_add, Finset.sum_eq_zero fun s hs ↦ h s (Finset.mem_range.1 hs), zero_add]

variable (env : ℕ → Environment n SD SA) (w g N : ℕ)

/-- The mean value of a question over the periods of the examinations. -/
def finiteValue (K : ℝ) (k : ℕ) (x : Fin (2 * n * k)) : ℝ :=
  (∑ j ∈ Finset.range N, qValue K (env (2 * n * k * w + g + j)) x) / N

omit [NeZero n] [NeZero k] in
lemma abs_finiteValue_le (hK : 1 < K)
    (henv : ∀ t < 2 * n * k * w + g + N, PayoffsInRange K (env t)) (x : Fin (2 * n * k)) :
    |finiteValue env w g N K k x| ≤ 1 := by
  unfold finiteValue
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  rw [abs_div, abs_of_pos hN', div_le_one hN']
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ 1 fun j hj ↦
    abs_qValue_le hK (henv _ (by have := Finset.mem_range.1 hj; omega)) x).trans ?_)
  simp

omit [NeZero n] [NeZero k] in
lemma mean_finiteValue : (∑ x, finiteValue env w g N K k x) / (2 * n * k) =
    (∑ j ∈ Finset.range N, meanValue K (env (2 * n * k * w + g + j)) k) / N := by
  unfold finiteValue meanValue
  rw [← Finset.sum_div, Finset.sum_comm, ← Finset.sum_div]
  ring

variable {env w g N}

omit [NeZero n] in
lemma update_play_past {order : MoveOrder} {maker : Strategy n SD} {adviser : Strategy n SA}
    (ω : ℕ → Draw n SD SA) (t : ℕ) (x : Draw n SD SA) :
    ∀ s < t, play order maker adviser (Function.update ω t x) s = play order maker adviser ω s :=
  fun _ hs ↦ play_update _ _ _ hs _ _

open Classical in
/-- The scores of one agent in the examinations form a sequence of scores with mean at most zero.
Here `e` is `1` for the adviser and `-1` for the maker. -/
lemma isScore_finite {order : MoveOrder} {maker : Strategy n SD} {adviser : Strategy n SA} (e : ℝ)
    (he : |e| = 1)
    (h : ∀ t, 2 * n * k * w + g ≤ t → t < 2 * n * k * w + g + N → ∀ ω,
      e * ∫ x, qScore K (question n k (play order maker adviser ω) 0 w g)
        (play order maker adviser (Function.update ω t x) t) ∂drawLaw (env t) ≤
      e * qValue K (env t) (question n k (play order maker adviser ω) 0 w g)) :
    IsScore (fun t ↦ drawLaw (env t)) (examPeriods (ℕ → Draw n SD SA) (2 * n * k * w + g) N)
      (fun t ω ↦ if 2 * n * k * w + g ≤ t ∧ t < 2 * n * k * w + g + N then
        e * (qScore K (question n k (play order maker adviser ω) 0 w g)
          (play order maker adviser ω t) -
            qValue K (env t) (question n k (play order maker adviser ω) 0 w g)) else 0) 1 where
  measurableSet t := MeasurableSet.const _
  measurable t := by
    refine Measurable.ite (MeasurableSet.const _) ?_ measurable_const
    refine Measurable.const_mul (Measurable.sub ?_ ?_) _
    · exact (measurable_askedScore K 0 w g t).comp (measurable_plays order maker adviser)
    · exact (measurable_from_top (f := qValue K (env t))).comp
        ((measurable_question 0 w g).comp (measurable_plays order maker adviser))
  known t s ω x _ := Iff.rfl
  past t s ω x hts := by
    by_cases ht : 2 * n * k * w + g ≤ t ∧ t < 2 * n * k * w + g + N
    · simp only [ht, and_self, ite_true]
      rw [question_congr (t := s) (by omega) (update_play_past ω s x), update_play_past ω s x t hts]
    · simp only [ht, ite_false]
  bound t ω ht := by
    refine ⟨-(e * qValue K (env t) (question n k (play order maker adviser ω) 0 w g)), fun x ↦ ?_⟩
    have ht' : 2 * n * k * w + g ≤ t ∧ t < 2 * n * k * w + g + N := ht
    simp only [ht', and_self, ite_true]
    rw [question_congr (t := t) (by omega) (update_play_past ω t x)]
    refine le_trans (le_of_eq ?_) (abs_qScore_le (K := K)
      (question n k (play order maker adviser ω) 0 w g)
      (play order maker adviser (Function.update ω t x) t))
    rw [← one_mul |qScore K _ _|, ← he, ← abs_mul]
    congr 1; ring
  zero t ω ht := ite_eq_right ht
  mean t ω ht := by
    have ht' : 2 * n * k * w + g ≤ t ∧ t < 2 * n * k * w + g + N := ht
    simp only [ht', and_self, ite_true]
    have h1 (x) : question n k (play order maker adviser (Function.update ω t x)) 0 w g =
        question n k (play order maker adviser ω) 0 w g :=
      question_congr (t := t) (by omega) (update_play_past ω t x)
    simp only [h1]
    rw [integral_const_mul, integral_sub _ (integrable_const _)]
    · have := h t ht'.1 ht'.2 ω
      simp only [integral_const, probReal_univ, one_smul]
      linarith
    · exact Integrable.of_bound ((measurable_qScore K _).comp
        (measurable_play_update order maker adviser t ω)).aestronglyMeasurable 1
        (ae_of_all _ fun x ↦ abs_qScore_le _ _)

/-- The bound for both agents. -/
lemma finite_bound {order : MoveOrder} {maker : Strategy n SD} {adviser : Strategy n SA} (e : ℝ)
    (he : |e| = 1) {δ : ℝ} (hδ : 0 ≤ δ) (hN : 0 < N)
    (h : ∀ t, 2 * n * k * w + g ≤ t → t < 2 * n * k * w + g + N → ∀ ω,
      e * ∫ x, qScore K (question n k (play order maker adviser ω) 0 w g)
        (play order maker adviser (Function.update ω t x) t) ∂drawLaw (env t) ≤
      e * qValue K (env t) (question n k (play order maker adviser ω) 0 w g))
    (hoff : ∀ ω, δ ≤ -e * (finiteValue env w g N K k
      (question n k (play order maker adviser ω) 0 w g) +
        offset n k (play order maker adviser ω) 0 w g)) :
    (gameLaw env).real {ω | 0 ≤ e * finiteScore n k K w g N (play order maker adviser ω)} ≤
      Real.exp (-N * δ ^ 2 / 2) := by
  classical
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have h1 := (isScore_finite e he h).measureReal_le one_pos hδ
    (count_examPeriods (X := fun _ ↦ Draw n SD SA) (2 * n * k * w + g) N)
  refine le_trans (measureReal_mono ?_ (measure_ne_top _ _)) (h1.trans (le_of_eq (by norm_num)))
  intro ω hω
  have h2 : 0 ≤ e * finiteScore n k K w g N (play order maker adviser ω) := hω
  have h3 := hoff ω
  change δ * N ≤ _
  rw [sum_examPeriods fun t ht ↦ ite_eq_right (by omega)]
  have h4 : ∀ j ∈ Finset.range N, (if 2 * n * k * w + g ≤ 2 * n * k * w + g + j ∧
      2 * n * k * w + g + j < 2 * n * k * w + g + N then
        e * (qScore K (question n k (play order maker adviser ω) 0 w g)
          (play order maker adviser ω (2 * n * k * w + g + j)) -
            qValue K (env (2 * n * k * w + g + j))
              (question n k (play order maker adviser ω) 0 w g)) else 0) =
        e * (qScore K (question n k (play order maker adviser ω) 0 w g)
          (play order maker adviser ω (2 * n * k * w + g + j)) -
            qValue K (env (2 * n * k * w + g + j))
              (question n k (play order maker adviser ω) 0 w g)) := fun j hj ↦
    ite_eq_left ⟨by omega, by have := Finset.mem_range.1 hj; omega⟩
  rw [Finset.sum_congr rfl h4, ← Finset.mul_sum, Finset.sum_sub_distrib]
  unfold finiteScore at h2
  unfold finiteValue at h3
  have h5 : δ ≤ e * ((∑ j ∈ Finset.range N, qScore K (question n k (play order maker adviser ω) 0 w g)
      (play order maker adviser ω (2 * n * k * w + g + j))) / N -
      (∑ j ∈ Finset.range N, qValue K (env (2 * n * k * w + g + j))
        (question n k (play order maker adviser ω) 0 w g)) / N) := by linarith
  rw [← sub_div, ← mul_div_assoc, le_div_iff₀ hN'] at h5
  exact h5

/-- The first periods of a sequence, continued by a constant. -/
def extend {T : ℕ} (o : Fin T → Outcome n) : ℕ → Outcome n :=
  fun t ↦ if h : t < T then o ⟨t, h⟩ else (0, 0, 0)

lemma measurable_extend {T : ℕ} : Measurable (extend : (Fin T → Outcome n) → ℕ → Outcome n) := by
  refine measurable_pi_iff.2 fun t ↦ ?_
  by_cases h : t < T <;> simp only [extend, h, dite_true, dite_false] <;> fun_prop

lemma finiteScore_extend {T : ℕ} (hT : T = 2 * n * k * w + g + N) (o : ℕ → Outcome n) :
    finiteScore n k K w g N (extend fun t : Fin T ↦ o t) = finiteScore n k K w g N o :=
  finiteScore_congr fun t ht ↦ by simp [extend, hT ▸ ht]

omit [NeZero n] in
lemma le_advantage (hn : 0 < n) (hK : 1 < K) {μ : Environment n SD SA} {ε : ℝ}
    (h : error μ makerSignal + ε * (K - 1) ^ 2 ≤ error μ adviserSignal) :
    ε / (4 * n) ≤ advantage K μ := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hK' : 0 < K - 1 := by linarith
  unfold advantage
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right h (show (0 : ℝ) ≤ 4 * n by positivity)]

omit [NeZero n] in
lemma advantage_le (hn : 0 < n) (hK : 1 < K) {μ : Environment n SD SA} {ε : ℝ}
    (h : error μ adviserSignal + ε * (K - 1) ^ 2 ≤ error μ makerSignal) :
    advantage K μ ≤ -(ε / (4 * n)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hK' : 0 < K - 1 := by linarith
  unfold advantage
  rw [← neg_div, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right h (show (0 : ℝ) ≤ 4 * n by positivity)]

universe u v

theorem finite_test_aux (hn : 2 ≤ n) (hK : 1 < K) {ε : ℝ} (hε : 0 < ε) (N : ℕ) :
    ∃ T : Set (Fin (horizon n ε N) → Outcome n), MeasurableSet T ∧
      ∀ (SD : Type u) (SA : Type v) [MeasurableSpace SD] [MeasurableSpace SA]
        (env : ℕ → Environment n SD SA), (∀ t < horizon n ε N, PayoffsInRange K (env t)) →
        ((∀ t < horizon n ε N,
            error (env t) makerSignal + ε * (K - 1) ^ 2 ≤ error (env t) adviserSignal) →
          ∃ maker : Strategy n SD, ∀ (order : MoveOrder) (adviser : Strategy n SA),
            (gameLaw env).real
                {ω | (fun t : Fin (horizon n ε N) ↦ play order maker adviser ω t) ∉ T} ≤
              Real.exp (-N * ε ^ 2 / (128 * n ^ 2))) ∧
        ((∀ t < horizon n ε N,
            error (env t) adviserSignal + ε * (K - 1) ^ 2 ≤ error (env t) makerSignal) →
          ∃ adviser : Strategy n SA, ∀ (order : MoveOrder) (maker : Strategy n SD),
            (gameLaw env).real
                {ω | (fun t : Fin (horizon n ε N) ↦ play order maker adviser ω t) ∈ T} ≤
              Real.exp (-N * ε ^ 2 / (128 * n ^ 2))) := by
  have hn0 : 0 < n := by omega
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  have hK' : 0 < K - 1 := by linarith
  set k := ⌈4 * n / ε⌉₊ with hk
  have hk0 : 0 < k := Nat.ceil_pos.2 (by positivity)
  have : NeZero k := ⟨hk0.ne'⟩
  set w := Nat.clog 2 ⌈32 * n / ε⌉₊ with hw
  set g := Nat.clog 2 (2 * n * k) with hg
  have hT : horizon n ε N = 2 * n * k * w + g + N := rfl
  have hgm : 2 * n * k ≤ 2 ^ g := Nat.le_pow_clog one_lt_two _
  have hk1 : 1 / (4 * (k : ℝ)) ≤ ε / (16 * n) := by
    have h1 : 4 * n / ε ≤ k := Nat.le_ceil _
    rw [div_le_iff₀ hε] at h1
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have hw1 : 2 / (2 : ℝ) ^ w ≤ ε / (16 * n) := by
    have h1 : 32 * n / ε ≤ (2 : ℝ) ^ w := (Nat.le_ceil _).trans (by
      have := Nat.le_pow_clog one_lt_two ⌈32 * n / ε⌉₊
      rw [← hw] at this
      exact_mod_cast this)
    rw [div_le_iff₀ hε] at h1
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have hexp : -(N : ℝ) * (ε / (8 * n)) ^ 2 / 2 = -N * ε ^ 2 / (128 * n ^ 2) := by
    field_simp; ring
  refine ⟨{o | 0 < finiteScore n k K w g N (extend o)},
    measurableSet_lt measurable_const ((measurable_finiteScore w g N).comp measurable_extend),
    fun SD SA _ _ env henv ↦ ?_⟩
  rcases Nat.eq_zero_or_pos N with hN | hN
  · have h1 : Real.exp (-(N : ℝ) * ε ^ 2 / (128 * n ^ 2)) = 1 := by simp [hN]
    simp only [h1]
    exact ⟨fun _ ↦ ⟨constant SD 0, fun _ _ ↦ measureReal_le_one⟩,
      fun _ ↦ ⟨constant SA 0, fun _ _ ↦ measureReal_le_one⟩⟩
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have henv' : ∀ j ∈ Finset.range N, PayoffsInRange K (env (2 * n * k * w + g + j)) :=
    fun j hj ↦ henv _ (by have := Finset.mem_range.1 hj; omega)
  constructor
  · intro herr
    let R : Rule n SD := fun t ↦ ⟨fun p ↦ makerRule K 0 w g (finiteValue env w g N K k)
      (meanOf (env t) makerSignal) t p.1 p.2, measurable_makerRule (measurable_meanOf _ _) t⟩
    refine ⟨follow 0 (constant SD 0) R, fun order adviser ↦ ?_⟩
    have hplay (ω : ℕ → Draw n SD SA) (t : ℕ) :=
      play_follow_maker (Nat.zero_le t) order (constant SD 0) R adviser ω
    have hmean : ε / (4 * n) - ε / (16 * n) ≤
        (∑ x, finiteValue env w g N K k x) / (2 * n * k) := by
      rw [mean_finiteValue, le_div_iff₀ hN']
      refine le_trans (le_of_eq ?_) (Finset.card_nsmul_le_sum (Finset.range N) _
        (ε / (4 * n) - ε / (16 * n)) fun j hj ↦ ?_)
      · simp [mul_comm]
      · have h1 := (abs_le.1 (abs_meanValue_sub_le hn0 hK (henv' j hj) hk0)).1
        have h2 := le_advantage hn0 hK (herr (2 * n * k * w + g + j)
          (by have := Finset.mem_range.1 hj; omega))
        linarith
    have h1 := finite_bound (K := K) (env := env) (w := w) (g := g) (N := N) (k := k)
      (order := order) (maker := follow 0 (constant SD 0) R) (adviser := adviser) (-1) (by simp)
      (δ := ε / (8 * n)) (by positivity) hN (fun t ht1 ht2 ω ↦ ?_) (fun ω ↦ ?_)
    · rw [hexp] at h1
      refine le_trans (measureReal_mono ?_ (measure_ne_top _ _)) h1
      intro ω hω
      have h2 : ¬ 0 < finiteScore n k K w g N (extend fun t : Fin (horizon n ε N) ↦
        play order (follow 0 (constant SD 0) R) adviser ω t) := hω
      rw [finiteScore_extend hT, not_lt] at h2
      change 0 ≤ _
      linarith
    · have h2 := qValue_le_integral hn hK (henv t (by omega)) (measurable_meanOf _ makerSignal)
        (posteriorMean_eq (env t) makerSignal)
        (question n k (play order (follow 0 (constant SD 0) R) adviser ω) 0 w g)
        (order := order) (maker := follow 0 (constant SD 0) R) (adviser := adviser) (t := t) (ω := ω)
        fun x ↦ ?_
      · linarith
      · rw [hplay]
        simp only [R, makerRule]
        rw [ite_eq_right (by omega), ite_eq_right (by omega), Function.update_self,
          question_congr (t := t) (by omega) fun s hs ↦ (cut_of_lt hs _).trans
            (update_play_past ω t x s hs)]
    · have h2 := le_offset_of_rule (K := K) hn (V := finiteValue env w g N K k)
        (abs_finiteValue_le env w g N hK fun t ht ↦ henv t (by omega))
        (f := meanOf (env 0) makerSignal)
        (o := play order (follow 0 (constant SD 0) R) adviser ω) (r := 0) (w := w) (g := g)
        fun t _ ht ↦ ⟨cut t (play order (follow 0 (constant SD 0) R) adviser ω), (ω t).1.2.1, by
          rw [hplay]
          simp only [R, makerRule]
          rw [ite_eq_left ht, ite_eq_left ht]⟩
      have h3 : ε / (8 * n) = ε / (4 * n) - ε / (16 * n) - ε / (16 * n) := by field_simp; norm_num
      linarith
  · intro herr
    let R : Rule n SA := fun t ↦ ⟨fun p ↦ adviserRule K 0 w g (finiteValue env w g N K k)
      (meanOf (env t) adviserSignal) t p.1 p.2, measurable_adviserRule (measurable_meanOf _ _) t⟩
    refine ⟨follow 0 (constant SA 0) R, fun order maker ↦ ?_⟩
    have hplay (ω : ℕ → Draw n SD SA) (t : ℕ) :=
      play_follow_adviser (Nat.zero_le t) order (constant SA 0) R maker ω
    have hmean : (∑ x, finiteValue env w g N K k x) / (2 * n * k) ≤
        -(ε / (4 * n)) + ε / (16 * n) := by
      rw [mean_finiteValue, div_le_iff₀ hN']
      refine (Finset.sum_le_card_nsmul (Finset.range N) _
        (-(ε / (4 * n)) + ε / (16 * n)) fun j hj ↦ ?_).trans (le_of_eq ?_)
      · have h1 := (abs_le.1 (abs_meanValue_sub_le hn0 hK (henv' j hj) hk0)).2
        have h2 := advantage_le hn0 hK (herr (2 * n * k * w + g + j)
          (by have := Finset.mem_range.1 hj; omega))
        linarith
      · rw [nsmul_eq_mul, Finset.card_range, mul_comm]
    have h1 := finite_bound (K := K) (env := env) (w := w) (g := g) (N := N) (k := k)
      (order := order) (maker := maker) (adviser := follow 0 (constant SA 0) R) 1 (by simp)
      (δ := ε / (8 * n)) (by positivity) hN (fun t ht1 ht2 ω ↦ ?_) (fun ω ↦ ?_)
    · rw [hexp] at h1
      refine le_trans (measureReal_mono ?_ (measure_ne_top _ _)) h1
      intro ω hω
      have h2 : 0 < finiteScore n k K w g N (extend fun t : Fin (horizon n ε N) ↦
        play order maker (follow 0 (constant SA 0) R) ω t) := hω
      rw [finiteScore_extend hT] at h2
      change 0 ≤ _
      linarith
    · have h2 := integral_le_qValue hn hK (henv t (by omega)) (measurable_meanOf _ adviserSignal)
        (posteriorMean_eq (env t) adviserSignal)
        (question n k (play order maker (follow 0 (constant SA 0) R) ω) 0 w g)
        (order := order) (maker := maker) (adviser := follow 0 (constant SA 0) R) (t := t) (ω := ω)
        fun x ↦ ?_
      · linarith
      · rw [hplay]
        simp only [R, adviserRule]
        rw [ite_eq_right (by omega), ite_eq_right (by omega), Function.update_self,
          question_congr (t := t) (by omega) fun s hs ↦ (cut_of_lt hs _).trans
            (update_play_past ω t x s hs)]
    · have h2 := offset_le_of_rule (K := K) hn (finiteValue env w g N K k)
        (f := meanOf (env 0) adviserSignal)
        (o := play order maker (follow 0 (constant SA 0) R) ω) (r := 0) (w := w) (g := g) hgm
        fun t ht1 ht2 ↦ ⟨cut t (play order maker (follow 0 (constant SA 0) R) ω), (ω t).1.2.2,
          fun u hu ↦ (cut_of_lt hu _).symm, by
          rw [hplay]
          simp only [R, adviserRule]
          rw [ite_eq_right (by omega), ite_eq_left ht2, ite_eq_right (by omega),
            ite_eq_left ht2]⟩
      have h3 : ε / (8 * n) ≤ ε / (4 * n) - ε / (16 * n) := by
        have h4 : ε / (4 * n) - ε / (16 * n) - ε / (8 * n) = ε / (16 * n) := by
          field_simp; norm_num
        have h5 : 0 < ε / (16 * n) := by positivity
        linarith
      linarith

end BetterInformed

module

public import BetterInformed.Exam

/-!
# Errors, thresholds and nested information

The values of the questions, averaged over a grid of thresholds, give the difference of the errors.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter

namespace BetterInformed

variable {n : ℕ} {SD SA S R : Type*} [MeasurableSpace SD] [MeasurableSpace SA] [MeasurableSpace S]
  [MeasurableSpace R] {K : ℝ} {μ : Environment n SD SA}

lemma integral_sub_add {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {a b c : Ω → ℝ}
    (ha : Integrable a P) (hb : Integrable b P) (hc : Integrable c P) :
    ∫ x, (a x - b x + c x) ∂P = ∫ x, a x ∂P - ∫ x, b x ∂P + ∫ x, c x ∂P := by
  rw [integral_add (f := fun x ↦ a x - b x) (ha.sub hb) hc, integral_sub ha hb]

lemma measurable_posteriorMean (μ : Environment n SD SA) {signal : State n SD SA → S}
    (hs : Measurable signal) (i : Fin n) : Measurable (posteriorMean μ signal i) :=
  (stronglyMeasurable_condExp.mono hs.comap_le).measurable

lemma memLp_of_mem {f : State n SD SA → ℝ} (hf : Measurable f)
    (h : ∀ᵐ x ∂(μ : Measure (State n SD SA)), f x ∈ Set.Icc 1 K) :
    MemLp f 2 (μ : Measure (State n SD SA)) := by
  refine MemLp.of_bound hf.aestronglyMeasurable (max |1| |K|) ?_
  filter_upwards [h] with x hx
  exact abs_le_max_abs_abs hx.1 hx.2

lemma PayoffsInRange.memLp (hμ : PayoffsInRange K μ) (i : Fin n) :
    MemLp (fun x : State n SD SA ↦ x.1 i) 2 (μ : Measure (State n SD SA)) :=
  memLp_of_mem (by fun_prop) (by filter_upwards [hμ] with x hx using hx i)

lemma memLp_posteriorMean (hμ : PayoffsInRange K μ) {signal : State n SD SA → S}
    (hs : Measurable signal) (i : Fin n) :
    MemLp (posteriorMean μ signal i) 2 (μ : Measure (State n SD SA)) :=
  memLp_of_mem (measurable_posteriorMean μ hs i) (posteriorMean_mem hμ hs i)

/-- The payoff may be replaced by its posterior mean in a product with a function of the signal. -/
lemma integral_mul_posteriorMean (hμ : PayoffsInRange K μ) {signal : State n SD SA → S}
    (hs : Measurable signal) (i : Fin n) {f : S → ℝ} (hf : Measurable f)
    (hf2 : MemLp (fun x ↦ f (signal x)) 2 (μ : Measure (State n SD SA))) :
    ∫ x, f (signal x) * posteriorMean μ signal i x ∂(μ : Measure (State n SD SA)) =
      ∫ x, f (signal x) * x.1 i ∂(μ : Measure (State n SD SA)) := by
  have hm : StronglyMeasurable[MeasurableSpace.comap signal inferInstance]
      (fun x ↦ f (signal x)) :=
    (hf.comp (comap_measurable signal)).stronglyMeasurable
  have h1 := condExp_mul_of_stronglyMeasurable_left hm
    (hf2.integrable_mul (hμ.memLp i)) (hμ.integrable i)
  rw [← integral_condExp hs.comap_le (f := fun x ↦ f (signal x) * x.1 i)]
  exact (integral_congr_ae h1).symm

lemma integral_posteriorMean_sq (hμ : PayoffsInRange K μ) {signal : State n SD SA → S}
    (hs : Measurable signal) (i : Fin n) :
    ∫ x, posteriorMean μ signal i x * x.1 i ∂(μ : Measure (State n SD SA)) =
      ∫ x, posteriorMean μ signal i x ^ 2 ∂(μ : Measure (State n SD SA)) := by
  obtain ⟨g, hg, h⟩ := exists_mean μ signal i
  have h2 : MemLp (fun x ↦ g (signal x)) 2 (μ : Measure (State n SD SA)) := by
    have := memLp_posteriorMean hμ hs i
    rwa [show posteriorMean μ signal i = fun x ↦ g (signal x) from funext h] at this
  have h3 := integral_mul_posteriorMean hμ hs i hg h2
  simp only [h] at h3 ⊢
  rw [← h3]
  simp only [sq]

lemma error_eq (hμ : PayoffsInRange K μ) {signal : State n SD SA → S} (hs : Measurable signal) :
    error μ signal = ∑ i, (∫ x, x.1 i ^ 2 ∂(μ : Measure (State n SD SA)) -
      ∫ x, posteriorMean μ signal i x ^ 2 ∂(μ : Measure (State n SD SA))) := by
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h1 := hμ.memLp i
  have h2 := memLp_posteriorMean hμ hs i
  have h3 : ∀ x : State n SD SA, (x.1 i - posteriorMean μ signal i x) ^ 2 =
      x.1 i ^ 2 - 2 * (posteriorMean μ signal i x * x.1 i) + posteriorMean μ signal i x ^ 2 :=
    fun x ↦ by ring
  simp only [h3]
  rw [integral_sub_add (b := fun x ↦ 2 * (posteriorMean μ signal i x * x.1 i)) h1.integrable_sq
    ((h2.integrable_mul h1).const_mul 2) h2.integrable_sq, integral_const_mul]
  have := integral_posteriorMean_sq hμ hs i
  linarith

/-! ## The grid of thresholds -/

lemma grid_step {u h p : ℝ} (hh : 0 ≤ h) :
    max 0 (u + h - p) ^ 2 / 2 - max 0 (u - p) ^ 2 / 2 ≤ h * max 0 (u + h - p) ∧
    h * max 0 (u + h - p) ≤
      max 0 (u + h - p) ^ 2 / 2 - max 0 (u - p) ^ 2 / 2 + h ^ 2 / 2 := by
  rcases le_total (u + h - p) 0 with h1 | h1
  · rw [max_eq_left h1, max_eq_left (by linarith)]
    constructor <;> nlinarith [sq_nonneg h]
  · rw [max_eq_right h1]
    rcases le_total (u - p) 0 with h2 | h2
    · rw [max_eq_left h2]
      constructor <;> nlinarith [sq_nonneg (h - (u + h - p)), sq_nonneg (u + h - p)]
    · rw [max_eq_right h2]
      constructor <;> nlinarith [sq_nonneg h]

/-- The mean of `(c - p)⁺` over the grid `1 / k, …, 1` is close to the integral over `[0, 1]`. -/
lemma grid_sum {k : ℕ} (hk : 0 < k) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    (1 - p) ^ 2 / 2 ≤ (∑ l ∈ Finset.range k, max 0 (((l + 1 : ℕ) : ℝ) / k - p)) / k ∧
    (∑ l ∈ Finset.range k, max 0 (((l + 1 : ℕ) : ℝ) / k - p)) / k ≤
      (1 - p) ^ 2 / 2 + 1 / (2 * k) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have key (r : ℕ) : max 0 ((r : ℝ) / k - p) ^ 2 / 2 ≤
      (∑ l ∈ Finset.range r, max 0 (((l + 1 : ℕ) : ℝ) / k - p)) / k ∧
      (∑ l ∈ Finset.range r, max 0 (((l + 1 : ℕ) : ℝ) / k - p)) / k ≤
        max 0 ((r : ℝ) / k - p) ^ 2 / 2 + r / (2 * k ^ 2) := by
    induction r with
    | zero => simp [max_eq_left (show -p ≤ 0 by linarith [hp.1])]
    | succ r ih =>
      have h := grid_step (u := (r : ℝ) / k) (h := 1 / k) (p := p) (by positivity)
      have h1 : (r : ℝ) / k + 1 / k - p = ((r + 1 : ℕ) : ℝ) / k - p := by push_cast; ring
      rw [h1] at h
      rw [Finset.sum_range_succ, add_div]
      have h2 : max 0 (((r + 1 : ℕ) : ℝ) / k - p) / k = 1 / k * max 0 (((r + 1 : ℕ) : ℝ) / k - p) := by
        ring
      have h3 : ((r + 1 : ℕ) : ℝ) / (2 * k ^ 2) = r / (2 * k ^ 2) + (1 / k) ^ 2 / 2 := by
        push_cast; field_simp
      rw [h2, h3]
      constructor <;> linarith [ih.1, ih.2, h.1, h.2]
  have h := key k
  rw [div_self hk0.ne', max_eq_right (by linarith [hp.2])] at h
  have h4 : (k : ℝ) / (2 * k ^ 2) = 1 / (2 * k) := by field_simp
  rwa [h4] at h

/-- The mean value of the questions about arm `i` over the grid. -/
lemma examValue_grid (hK : 1 < K) (hμ : PayoffsInRange K μ) {signal : State n SD SA → S}
    (hs : Measurable signal) (i : Fin n) {k : ℕ} (hk : 0 < k) :
    (∫ x, (K - posteriorMean μ signal i x) ^ 2 ∂(μ : Measure (State n SD SA))) / (2 * (K - 1) ^ 2) ≤
        (∑ l ∈ Finset.range k, examValue K μ signal i (((l + 1 : ℕ) : ℝ) / k)) / k ∧
    (∑ l ∈ Finset.range k, examValue K μ signal i (((l + 1 : ℕ) : ℝ) / k)) / k ≤
      (∫ x, (K - posteriorMean μ signal i x) ^ 2 ∂(μ : Measure (State n SD SA))) /
        (2 * (K - 1) ^ 2) + 1 / (2 * k) := by
  have hK0 : 0 < K - 1 := by linarith
  have h1 : (∑ l ∈ Finset.range k, examValue K μ signal i (((l + 1 : ℕ) : ℝ) / k)) / k =
      ∫ x, (∑ l ∈ Finset.range k, max 0 (((l + 1 : ℕ) : ℝ) / k -
        (posteriorMean μ signal i x - 1) / (K - 1))) / k ∂(μ : Measure (State n SD SA)) := by
    unfold examValue
    rw [integral_div, integral_finsetSum _ fun l _ ↦ integrable_max hμ signal i _]
  have hi1 : Integrable (fun x ↦ (∑ l ∈ Finset.range k, max 0 (((l + 1 : ℕ) : ℝ) / k -
      (posteriorMean μ signal i x - 1) / (K - 1))) / k) (μ : Measure (State n SD SA)) :=
    (integrable_finsetSum _ fun l _ ↦ integrable_max hμ signal i _).div_const _
  have hi2 : Integrable (fun x ↦ (K - posteriorMean μ signal i x) ^ 2)
      (μ : Measure (State n SD SA)) :=
    ((memLp_const K).sub (memLp_posteriorMean hμ hs i)).integrable_sq
  have h2 (x : State n SD SA) : (1 - (posteriorMean μ signal i x - 1) / (K - 1)) ^ 2 / 2 =
      (K - posteriorMean μ signal i x) ^ 2 / (2 * (K - 1) ^ 2) := by
    field_simp; ring
  have h3 : ∀ᵐ x ∂(μ : Measure (State n SD SA)),
      (posteriorMean μ signal i x - 1) / (K - 1) ∈ Set.Icc (0 : ℝ) 1 := by
    filter_upwards [posteriorMean_mem hμ hs i] with x hx
    exact ⟨div_nonneg (by linarith [hx.1]) hK0.le, (div_le_one hK0).2 (by linarith [hx.2])⟩
  rw [h1, ← integral_div]
  constructor
  · refine integral_mono_ae (hi2.div_const _) hi1 ?_
    filter_upwards [h3] with x hx
    rw [← h2]
    exact (grid_sum hk hx).1
  · have h4 : ∫ x, (K - posteriorMean μ signal i x) ^ 2 / (2 * (K - 1) ^ 2)
        ∂(μ : Measure (State n SD SA)) + 1 / (2 * (k : ℝ)) =
        ∫ x, ((K - posteriorMean μ signal i x) ^ 2 / (2 * (K - 1) ^ 2) + 1 / (2 * k))
          ∂(μ : Measure (State n SD SA)) := by
      rw [integral_add (hi2.div_const _) (integrable_const _)]
      simp
    rw [h4]
    refine integral_mono_ae hi1 ((hi2.div_const _).add (integrable_const _)) ?_
    filter_upwards [h3] with x hx
    rw [← h2]
    exact (grid_sum hk hx).2

lemma sum_integral_sq (hμ : PayoffsInRange K μ) {signal : State n SD SA → S}
    (hs : Measurable signal) :
    ∑ i, ∫ x, (K - posteriorMean μ signal i x) ^ 2 ∂(μ : Measure (State n SD SA)) =
      ∑ i, (K ^ 2 - 2 * K * ∫ x, x.1 i ∂(μ : Measure (State n SD SA)) +
        ∫ x, x.1 i ^ 2 ∂(μ : Measure (State n SD SA))) - error μ signal := by
  rw [error_eq hμ hs, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h2 := memLp_posteriorMean hμ hs i
  have h3 : ∀ x, (K - posteriorMean μ signal i x) ^ 2 =
      K ^ 2 - 2 * K * posteriorMean μ signal i x + posteriorMean μ signal i x ^ 2 := fun x ↦ by ring
  have h4 : ∫ x, posteriorMean μ signal i x ∂(μ : Measure (State n SD SA)) =
      ∫ x, x.1 i ∂(μ : Measure (State n SD SA)) := integral_condExp hs.comap_le
  have h5 : Integrable (posteriorMean μ signal i) (μ : Measure (State n SD SA)) :=
    integrable_condExp
  simp only [h3]
  rw [integral_sub_add (a := fun _ ↦ K ^ 2) (b := fun x ↦ 2 * K * posteriorMean μ signal i x)
    (integrable_const _) (h5.const_mul _) h2.integrable_sq, integral_const_mul, h4]
  simp
  ring

/-- The mean of the values of all questions is close to a multiple of the difference of the
errors. -/
theorem mean_examValue (hn : 0 < n) (hK : 1 < K) (hμ : PayoffsInRange K μ) {k : ℕ} (hk : 0 < k) :
    |(∑ i, ∑ l ∈ Finset.range k, (examValue K μ makerSignal i (((l + 1 : ℕ) : ℝ) / k) -
        examValue K μ adviserSignal i (((l + 1 : ℕ) : ℝ) / k))) / (2 * n * k) -
      (error μ adviserSignal - error μ makerSignal) / (4 * n * (K - 1) ^ 2)| ≤ 1 / (4 * (k : ℝ)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hK0 : 0 < K - 1 := by linarith
  let vD (i : Fin n) := (∑ l ∈ Finset.range k,
    examValue K μ makerSignal i (((l + 1 : ℕ) : ℝ) / k)) / k
  let vA (i : Fin n) := (∑ l ∈ Finset.range k,
    examValue K μ adviserSignal i (((l + 1 : ℕ) : ℝ) / k)) / k
  let qD (i : Fin n) := ∫ x, (K - posteriorMean μ makerSignal i x) ^ 2
    ∂(μ : Measure (State n SD SA))
  let qA (i : Fin n) := ∫ x, (K - posteriorMean μ adviserSignal i x) ^ 2
    ∂(μ : Measure (State n SD SA))
  have hD (i) := examValue_grid hK hμ measurable_makerSignal i hk
  have hA (i) := examValue_grid hK hμ measurable_adviserSignal i hk
  have h1 : error μ adviserSignal - error μ makerSignal = ∑ i, (qD i - qA i) := by
    have h2 := sum_integral_sq hμ (measurable_makerSignal (SD := SD) (SA := SA) (n := n))
    have h3 := sum_integral_sq hμ (measurable_adviserSignal (SD := SD) (SA := SA) (n := n))
    simp only [qD, qA, Finset.sum_sub_distrib]
    linarith
  have h4 : (∑ i, ∑ l ∈ Finset.range k, (examValue K μ makerSignal i (((l + 1 : ℕ) : ℝ) / k) -
      examValue K μ adviserSignal i (((l + 1 : ℕ) : ℝ) / k))) / (2 * n * k) =
      (∑ i, (vD i - vA i)) / (2 * n) := by
    simp only [Finset.sum_sub_distrib, vD, vA, ← Finset.sum_div]
    field_simp
  have h5 : (∑ i, (vD i - vA i)) / (2 * n) - (∑ i, (qD i - qA i)) / (4 * n * (K - 1) ^ 2) =
      (∑ i, ((vD i - qD i / (2 * (K - 1) ^ 2)) - (vA i - qA i / (2 * (K - 1) ^ 2)))) / (2 * n) := by
    simp only [Finset.sum_sub_distrib, ← Finset.sum_div]
    field_simp
    ring
  rw [h4, h1, h5, abs_div, abs_of_pos (show (0 : ℝ) < 2 * n by positivity),
    div_le_iff₀ (by positivity)]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ (1 / (2 * k) : ℝ) fun i _ ↦ ?_).trans (le_of_eq ?_)
  · have h6 := hD i
    have h7 := hA i
    refine abs_le.2 ⟨?_, ?_⟩ <;> simp only [vD, vA, qD, qA] <;> linarith [h6.1, h6.2, h7.1, h7.2]
  · simp; field_simp; norm_num

/-! ## Nested information -/

lemma integrable_iSup_posteriorMean (hμ : PayoffsInRange K μ) (hn : 0 < n)
    {signal : State n SD SA → S} (hs : Measurable signal) :
    Integrable (fun x ↦ ⨆ i, posteriorMean μ signal i x) (μ : Measure (State n SD SA)) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine Integrable.of_bound
    (Measurable.iSup fun i ↦ measurable_posteriorMean μ hs i).aestronglyMeasurable
    (max |1| |K|) ?_
  filter_upwards [ae_all_iff.2 fun i ↦ posteriorMean_mem hμ hs i] with x hx
  have h1 : posteriorMean μ signal ⟨0, hn⟩ x ≤ ⨆ i, posteriorMean μ signal i x :=
    le_ciSup (f := fun i ↦ posteriorMean μ signal i x) (Set.finite_range _).bddAbove ⟨0, hn⟩
  exact abs_le_max_abs_abs ((hx ⟨0, hn⟩).1.trans h1) (ciSup_le fun i ↦ (hx i).2)

theorem error_add_sq_le (hμ : PayoffsInRange K μ)
    {fine : State n SD SA → S} {coarse : State n SD SA → R}
    (hfine : Measurable fine) (hcoarse : Measurable coarse) (h : Determines μ fine coarse) :
    error μ fine + (bestPayoff μ fine - bestPayoff μ coarse) ^ 2 ≤ error μ coarse := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [error, bestPayoff]
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨f, hf, hfc⟩ := h
  let P (i : Fin n) := posteriorMean μ fine i
  let Q (i : Fin n) := posteriorMean μ coarse i
  have hP (i) : MemLp (P i) 2 (μ : Measure (State n SD SA)) := memLp_posteriorMean hμ hfine i
  have hQ (i) : MemLp (Q i) 2 (μ : Measure (State n SD SA)) := memLp_posteriorMean hμ hcoarse i
  -- the coarse mean is a function of the fine signal
  have h1 (i) : ∫ x, Q i x * P i x ∂(μ : Measure (State n SD SA)) =
      ∫ x, Q i x ^ 2 ∂(μ : Measure (State n SD SA)) := by
    obtain ⟨g, hg, hgQ⟩ := exists_mean μ coarse i
    have h2 : (fun x ↦ g (f (fine x))) =ᵐ[(μ : Measure (State n SD SA))] Q i := by
      filter_upwards [hfc] with x hx
      rw [← hx, ← hgQ]
    have h3 := integral_mul_posteriorMean hμ hfine i (hg.comp hf) ((memLp_congr_ae h2).2 (hQ i))
    calc _ = ∫ x, g (f (fine x)) * posteriorMean μ fine i x ∂(μ : Measure (State n SD SA)) := by
          refine integral_congr_ae ?_
          filter_upwards [h2] with x hx
          rw [← hx]
      _ = ∫ x, g (f (fine x)) * x.1 i ∂(μ : Measure (State n SD SA)) := h3
      _ = ∫ x, posteriorMean μ coarse i x * x.1 i ∂(μ : Measure (State n SD SA)) := by
          refine integral_congr_ae ?_
          filter_upwards [h2] with x hx
          rw [hx]
      _ = _ := integral_posteriorMean_sq hμ hcoarse i
  let G : State n SD SA → ℝ := fun x ↦ ∑ i, (P i x - Q i x) ^ 2
  have hGi (i) : Integrable (fun x ↦ (P i x - Q i x) ^ 2) (μ : Measure (State n SD SA)) :=
    ((hP i).sub (hQ i)).integrable_sq
  have hG : ∫ x, G x ∂(μ : Measure (State n SD SA)) = error μ coarse - error μ fine := by
    rw [error_eq hμ hfine, error_eq hμ hcoarse, ← Finset.sum_sub_distrib,
      integral_finsetSum _ fun i _ ↦ hGi i]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h4 : ∀ x, (P i x - Q i x) ^ 2 = P i x ^ 2 - 2 * (Q i x * P i x) + Q i x ^ 2 :=
      fun x ↦ by ring
    simp only [h4]
    rw [integral_sub_add (b := fun x ↦ 2 * (Q i x * P i x)) (hP i).integrable_sq
      (((hQ i).integrable_mul (hP i)).const_mul 2) (hQ i).integrable_sq, integral_const_mul]
    have := h1 i
    simp only [P, Q] at this ⊢
    linarith
  -- the difference of the maxima
  let D : State n SD SA → ℝ := fun x ↦ (⨆ i, P i x) - ⨆ i, Q i x
  have hsup : ∀ x, D x ^ 2 ≤ G x := by
    intro x
    have hle (p q : Fin n → ℝ) : (⨆ i, p i) - (⨆ i, q i) ≤ Real.sqrt (∑ i, (p i - q i) ^ 2) := by
      obtain ⟨j, hj⟩ := exists_eq_ciSup_of_finite (f := p)
      rw [← hj]
      have h5 : q j ≤ ⨆ i, q i := le_ciSup (Set.finite_range _).bddAbove j
      have h6 : p j - q j ≤ Real.sqrt (∑ i, (p i - q i) ^ 2) :=
        Real.le_sqrt_of_sq_le (Finset.single_le_sum (f := fun i ↦ (p i - q i) ^ 2)
          (fun i _ ↦ sq_nonneg _) (Finset.mem_univ j))
      linarith
    have h7 := hle (fun i ↦ P i x) (fun i ↦ Q i x)
    have h8 := hle (fun i ↦ Q i x) (fun i ↦ P i x)
    have h9 : ∑ i, (Q i x - P i x) ^ 2 = G x := Finset.sum_congr rfl fun i _ ↦ by ring
    rw [h9] at h8
    have h10 : 0 ≤ G x := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    rw [← Real.sq_sqrt h10]
    exact sq_le_sq' (by simp only [D]; linarith) h7
  have hDi : Integrable D (μ : Measure (State n SD SA)) :=
    (integrable_iSup_posteriorMean hμ hn hfine).sub (integrable_iSup_posteriorMean hμ hn hcoarse)
  have hG' : Integrable G (μ : Measure (State n SD SA)) := integrable_finsetSum _ fun i _ ↦ hGi i
  have hD2 : MemLp D 2 (μ : Measure (State n SD SA)) := by
    rw [memLp_two_iff_integrable_sq hDi.aestronglyMeasurable]
    exact hG'.mono' (hDi.aestronglyMeasurable.pow 2) (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hsup x)
  have h11 : (∫ x, D x ∂(μ : Measure (State n SD SA))) ^ 2 ≤
      ∫ x, D x ^ 2 ∂(μ : Measure (State n SD SA)) := by
    have := ProbabilityTheory.variance_nonneg D (μ : Measure (State n SD SA))
    rw [ProbabilityTheory.variance_eq_sub hD2] at this
    simpa using this
  have h12 : bestPayoff μ fine - bestPayoff μ coarse = ∫ x, D x ∂(μ : Measure (State n SD SA)) :=
    (integral_sub (integrable_iSup_posteriorMean hμ hn hfine)
      (integrable_iSup_posteriorMean hμ hn hcoarse)).symm
  have h13 := integral_mono hD2.integrable_sq hG' hsup
  rw [hG] at h13
  rw [h12]
  linarith

end BetterInformed

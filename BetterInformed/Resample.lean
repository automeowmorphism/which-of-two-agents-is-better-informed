module

public import Mathlib

/-!
# Bounded scores with conditional mean at most zero

We resample one coordinate of an infinite product. This gives an exponential bound for sums of scores
that are earned at times which depend on the past, and a law of large numbers for them.
-/

@[expose] public section

open MeasureTheory Filter ENNReal

namespace BetterInformed

variable {X : ℕ → Type*} [∀ t, MeasurableSpace (X t)]

/-- The coordinates in `A` from `ω`, the others from `ω'`. -/
noncomputable def mix (A : Set ℕ) (ω ω' : ∀ t, X t) : ∀ t, X t :=
  open Classical in fun t ↦ if t ∈ A then ω t else ω' t

lemma measurable_mix (A : Set ℕ) :
    Measurable fun p : (∀ t, X t) × (∀ t, X t) ↦ mix A p.1 p.2 := by
  rw [measurable_pi_iff]
  intro t
  by_cases h : t ∈ A <;> simp only [mix, h, ite_true, ite_false] <;> fun_prop

variable (μ : ∀ t, Measure (X t)) [∀ t, IsProbabilityMeasure (μ t)]

theorem map_mix (A : Set ℕ) :
    ((Measure.infinitePi μ).prod (Measure.infinitePi μ)).map (fun p ↦ mix A p.1 p.2) =
      Measure.infinitePi μ := by
  classical
  refine Measure.eq_infinitePi _ fun s t ht ↦ ?_
  rw [Measure.map_apply (measurable_mix A) 
    (MeasurableSet.pi s.countable_toSet ht)]
  have h : (fun p : (∀ t, X t) × (∀ t, X t) ↦ mix A p.1 p.2) ⁻¹' (Set.pi s t) =
      (Set.pi (s.filter (· ∈ A)) t) ×ˢ (Set.pi (s.filter (· ∉ A)) t) := by
    ext p
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_prod, Finset.coe_filter, Set.mem_ofPred_eq, mix,
      Finset.mem_coe]
    constructor
    · intro h
      exact ⟨fun i hi ↦ by simpa [hi.2] using h i hi.1, fun i hi ↦ by simpa [hi.2] using h i hi.1⟩
    · rintro ⟨h₁, h₂⟩ i hi
      by_cases hA : i ∈ A
      · simpa [hA] using h₁ i ⟨hi, hA⟩
      · simpa [hA] using h₂ i ⟨hi, hA⟩
  rw [h, Measure.prod_prod, Measure.infinitePi_pi _ (fun i hi ↦ ht i (Finset.mem_filter.1 hi).1),
    Measure.infinitePi_pi _ (fun i hi ↦ ht i (Finset.mem_filter.1 hi).1), Finset.prod_filter_mul_prod_filter_not]

/-- Resampling one coordinate. -/
theorem lintegral_update (t : ℕ) {f : (∀ t, X t) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, f ω ∂Measure.infinitePi μ =
      ∫⁻ ω, ∫⁻ x, f (Function.update ω t x) ∂μ t ∂Measure.infinitePi μ := by
  have hu (ω ω' : ∀ t, X t) : mix {t}ᶜ ω ω' = Function.update ω t (ω' t) := by
    ext i
    by_cases h : i = t
    · subst h; simp [mix]
    · simp [mix, h]
  conv_lhs => rw [← map_mix μ {t}ᶜ]
  rw [lintegral_map hf (measurable_mix _)]
  refine (lintegral_prod (fun p : (∀ t, X t) × (∀ t, X t) ↦ f (mix {t}ᶜ p.1 p.2))
    (hf.comp (measurable_mix _)).aemeasurable).trans ?_
  refine lintegral_congr fun ω ↦ ?_
  simp only [hu]
  have h := (measurePreserving_eval_infinitePi μ t).map_eq
  conv_rhs => rw [← h]
  exact (lintegral_map (hf.comp (measurable_update ω)) (measurable_pi_apply t)).symm

/-- Hoeffding's lemma for a variable in `[u - c, u + c]` whose mean is at most `0`. -/
theorem lintegral_exp_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Ω → ℝ} (hZ : Measurable Z) {u c : ℝ} (h1 : ∀ ω, |Z ω - u| ≤ c) {l : ℝ} (hl : 0 ≤ l)
    (hb : ∫ ω, Z ω ∂P ≤ 0) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (l * Z ω - (l * c) ^ 2 / 2)) ∂P ≤ 1 := by
  have hs := ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc (μ := P) (X := Z) (a := u - c)
    (b := u + c) hZ.aemeasurable (ae_of_all _ fun ω ↦ by
      have := abs_le.1 (h1 ω); exact ⟨by linarith [this.1], by linarith [this.2]⟩)
  have h2 := hs.mgf_le l
  have hi : Integrable (fun ω ↦ Real.exp (l * Z ω - (l * c) ^ 2 / 2)) P := by
    refine Integrable.of_bound (by fun_prop) (Real.exp (l * (u + c))) (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs, Real.abs_exp]
    have := mul_le_mul_of_nonneg_left (show Z ω ≤ u + c by linarith [(abs_le.1 (h1 ω)).2]) hl
    exact Real.exp_le_exp.2 (by linarith [sq_nonneg (l * c)])
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
  refine ENNReal.ofReal_le_one.2 ?_
  have h3 : ∀ ω, Real.exp (l * Z ω - (l * c) ^ 2 / 2) =
      Real.exp (l * (∫ ω, Z ω ∂P) - (l * c) ^ 2 / 2) * Real.exp (l * (Z ω - ∫ ω, Z ω ∂P)) := by
    intro ω; rw [← Real.exp_add]; ring_nf
  simp only [h3]
  rw [integral_const_mul]
  have h4 : ∫ ω, Real.exp (l * (Z ω - ∫ ω, Z ω ∂P)) ∂P ≤ Real.exp ((l * c) ^ 2 / 2) := by
    refine le_trans (by simpa [ProbabilityTheory.mgf] using h2) (Real.exp_le_exp.2 (le_of_eq ?_))
    simp only [div_pow, sq_abs]
    ring
  calc _ ≤ Real.exp (l * (∫ ω, Z ω ∂P) - (l * c) ^ 2 / 2) * Real.exp ((l * c) ^ 2 / 2) := by
        gcongr
    _ = Real.exp (l * (∫ ω, Z ω ∂P)) := by rw [← Real.exp_add]; ring_nf
    _ ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)

/-- Scores `Y t` in intervals of length `2 c`, earned at the times `t` with `ω ∈ I t`. Whether `t` is such a time is
known before `t`, and the mean of `Y t`, given what happened before, is at most `0`. -/
structure IsScore (I : ℕ → Set (∀ t, X t)) (Y : ℕ → (∀ t, X t) → ℝ) (c : ℝ) : Prop where
  measurableSet : ∀ t, MeasurableSet (I t)
  measurable : ∀ t, Measurable (Y t)
  known : ∀ t s ω x, t ≤ s → (Function.update ω s x ∈ I t ↔ ω ∈ I t)
  past : ∀ t s ω x, t < s → Y t (Function.update ω s x) = Y t ω
  bound : ∀ t ω, ω ∈ I t → ∃ u, ∀ x, |Y t (Function.update ω t x) - u| ≤ c
  zero : ∀ t ω, ω ∉ I t → Y t ω = 0
  mean : ∀ t ω, ω ∈ I t → ∫ x, Y t (Function.update ω t x) ∂μ t ≤ 0

/-- The number of times before `t` at which scores are earned. -/
noncomputable def count (I : ℕ → Set (∀ t, X t)) (t : ℕ) (ω : ∀ t, X t) : ℕ :=
  open Classical in ((Finset.range t).filter fun s ↦ ω ∈ I s).card

omit [∀ t, MeasurableSpace (X t)] in
lemma count_succ (I : ℕ → Set (∀ t, X t)) (t : ℕ) (ω : ∀ t, X t) [Decidable (ω ∈ I t)] :
    count I (t + 1) ω = count I t ω + if ω ∈ I t then 1 else 0 := by
  classical
  unfold count
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]
  · simp

lemma measurable_count {I : ℕ → Set (∀ t, X t)} (hI : ∀ t, MeasurableSet (I t)) (t : ℕ) :
    Measurable (count I t) := by
  classical
  induction t with
  | zero => exact measurable_const
  | succ t ih =>
    have : count I (t + 1) = fun ω ↦ count I t ω + if ω ∈ I t then 1 else 0 := by
      ext ω; exact count_succ I t ω
    rw [this]
    exact ih.add (Measurable.ite (hI t) measurable_const measurable_const)

/-- The exponential weight of the scores before `t`. -/
noncomputable def weight (I : ℕ → Set (∀ t, X t)) (Y : ℕ → (∀ t, X t) → ℝ) (c l : ℝ) (t : ℕ)
    (ω : ∀ t, X t) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (l * ∑ s ∈ Finset.range t, Y s ω - (l * c) ^ 2 / 2 * count I t ω))

variable {μ} {I : ℕ → Set (∀ t, X t)} {Y : ℕ → (∀ t, X t) → ℝ} {c : ℝ}

omit [∀ t, IsProbabilityMeasure (μ t)] in
lemma IsScore.measurable_weight (h : IsScore μ I Y c) (l : ℝ) (t : ℕ) :
    Measurable (weight I Y c l t) := by
  have h1 : Measurable fun ω ↦ (count I t ω : ℝ) :=
    measurable_from_nat.comp (measurable_count h.measurableSet t)
  have h2 : Measurable fun ω ↦ ∑ s ∈ Finset.range t, Y s ω :=
    Finset.measurable_fun_sum _ fun s _ ↦ h.measurable s
  exact ((((h2.const_mul l).sub (h1.const_mul _))).exp).ennreal_ofReal

omit [∀ t, IsProbabilityMeasure (μ t)] in
lemma IsScore.count_update (h : IsScore μ I Y c) {t s : ℕ} (hts : t ≤ s + 1) (ω : ∀ t, X t)
    (x : X s) : count I t (Function.update ω s x) = count I t ω := by
  classical
  unfold count
  congr 1
  refine Finset.filter_congr fun r hr ↦ h.known r s ω x ?_
  have := Finset.mem_range.1 hr
  omega

omit [∀ t, IsProbabilityMeasure (μ t)] in
lemma IsScore.weight_update (h : IsScore μ I Y c) (l : ℝ) {t s : ℕ} (hts : t ≤ s) (ω : ∀ t, X t)
    (x : X s) : weight I Y c l t (Function.update ω s x) = weight I Y c l t ω := by
  unfold weight
  rw [h.count_update (by omega)]
  congr 4
  refine Finset.sum_congr rfl fun r hr ↦ h.past r s ω x ?_
  have := Finset.mem_range.1 hr
  omega

/-- The basic estimate. The numbers `a j` are the part of the budget that is left after `j` scores,
and `b j` is the part spent at the `j`-th score. -/
theorem IsScore.lintegral_le (h : IsScore μ I Y c) {l : ℝ} (hl : 0 ≤ l) (a b : ℕ → ℝ≥0∞)
    (hab : ∀ j, a (j + 1) + b (j + 1) ≤ a j) (t : ℕ) :
    ∫⁻ ω, (weight I Y c l t ω * a (count I t ω) + ∑ s ∈ Finset.range t,
      (I s).indicator (fun ω ↦ weight I Y c l (s + 1) ω * b (count I (s + 1) ω)) ω)
        ∂Measure.infinitePi μ ≤ a 0 := by
  classical
  have hm (e : ℕ → ℝ≥0∞) (t : ℕ) : Measurable fun ω ↦ weight I Y c l t ω * e (count I t ω) :=
    (h.measurable_weight l t).mul (measurable_from_nat.comp (measurable_count h.measurableSet t))
  induction t with
  | zero => simp [weight, count]
  | succ t ih =>
    refine le_trans ?_ ih
    rw [lintegral_update μ t]
    swap
    · exact (hm a _).add (Finset.measurable_fun_sum _ fun s _ ↦
        (hm b (s + 1)).indicator (h.measurableSet s))
    refine lintegral_mono fun ω ↦ ?_
    have hI (s : ℕ) (hs : s ≤ t) (x : X t) : (Function.update ω t x ∈ I s) = (ω ∈ I s) :=
      propext (h.known s t ω x hs)
    have hsum (x : X t) : ∑ s ∈ Finset.range t, (I s).indicator
        (fun ω ↦ weight I Y c l (s + 1) ω * b (count I (s + 1) ω)) (Function.update ω t x) =
        ∑ s ∈ Finset.range t, (I s).indicator
        (fun ω ↦ weight I Y c l (s + 1) ω * b (count I (s + 1) ω)) ω := by
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hs := Finset.mem_range.1 hs
      simp only [Set.indicator_apply, hI s hs.le, h.weight_update l (show s + 1 ≤ t by omega),
        h.count_update (show s + 1 ≤ t + 1 by omega)]
    simp only [Finset.sum_range_succ, hsum]
    set A := ∑ s ∈ Finset.range t, (I s).indicator
        (fun ω ↦ weight I Y c l (s + 1) ω * b (count I (s + 1) ω)) ω
    have hc (x : X t) := h.count_update (le_refl (t + 1)) ω x
    simp only [Set.indicator_apply, hI t le_rfl, hc]
    by_cases ht : ω ∈ I t
    · have hw (x : X t) : weight I Y c l (t + 1) (Function.update ω t x) = weight I Y c l t ω *
          ENNReal.ofReal (Real.exp (l * Y t (Function.update ω t x) - (l * c) ^ 2 / 2)) := by
        rw [← h.weight_update l le_rfl ω x, weight, weight,
          ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, count_succ,
          ite_eq_left ((h.known t t ω x le_rfl).2 ht), Finset.sum_range_succ]
        push_cast
        ring_nf
      have hY : Measurable fun x ↦ Y t (Function.update ω t x) :=
        (h.measurable t).comp (measurable_update ω)
      have hcount : count I (t + 1) ω = count I t ω + 1 := by rw [count_succ, ite_eq_left ht]
      simp only [ht, ite_true, hw, hcount]
      have hE : Measurable fun x ↦ ENNReal.ofReal
          (Real.exp (l * Y t (Function.update ω t x) - (l * c) ^ 2 / 2)) :=
        ((hY.const_mul l).sub_const _).exp.ennreal_ofReal
      calc _ = ∫⁻ x, (weight I Y c l t ω * (a (count I t ω + 1) + b (count I t ω + 1)) *
            ENNReal.ofReal (Real.exp (l * Y t (Function.update ω t x) - (l * c) ^ 2 / 2)) + A)
              ∂μ t := by
            refine lintegral_congr fun x ↦ ?_
            ring
        _ = weight I Y c l t ω * (a (count I t ω + 1) + b (count I t ω + 1)) * ∫⁻ x,
            ENNReal.ofReal (Real.exp (l * Y t (Function.update ω t x) - (l * c) ^ 2 / 2)) ∂μ t
              + A := by
            rw [lintegral_add_right _ measurable_const, lintegral_const_mul _ hE]
            simp
        _ ≤ weight I Y c l t ω * a (count I t ω) * 1 + A := by
            gcongr
            · exact hab _
            · obtain ⟨u, hu⟩ := h.bound t ω ht
              exact lintegral_exp_le hY hu hl (h.mean t ω ht)
        _ = _ := by rw [mul_one]
    · have hw (x : X t) : weight I Y c l (t + 1) (Function.update ω t x) =
          weight I Y c l t ω := by
        rw [← h.weight_update l le_rfl ω x, weight, weight, count_succ,
          ite_eq_right (fun hx ↦ ht ((h.known t t ω x le_rfl).1 hx)), Finset.sum_range_succ,
          h.zero t _ (fun hx ↦ ht ((h.known t t ω x le_rfl).1 hx))]
        simp
      have hcount : count I (t + 1) ω = count I t ω := by rw [count_succ, ite_eq_right ht, add_zero]
      simp [ht, hw, hcount]

/-- If exactly `N` scores are earned before `T`, their sum is at least `δ N` with probability at most
`exp (-N δ² / (2 c²))`. -/
theorem IsScore.measureReal_le (h : IsScore μ I Y c) (hc : 0 < c) {δ : ℝ} (hδ : 0 ≤ δ) {T N : ℕ}
    (hN : ∀ ω, count I T ω = N) :
    (Measure.infinitePi μ).real {ω | δ * N ≤ ∑ s ∈ Finset.range T, Y s ω} ≤
      Real.exp (-N * δ ^ 2 / (2 * c ^ 2)) := by
  have h1 := h.lintegral_le (l := δ / c ^ 2) (by positivity) (fun _ ↦ 1) (fun _ ↦ 0)
    (by simp) T
  simp only [mul_one, mul_zero, Set.indicator_zero, Finset.sum_const_zero, add_zero] at h1
  have h2 := mul_meas_ge_le_lintegral (μ := Measure.infinitePi μ)
    (h.measurable_weight (δ / c ^ 2) T) (ENNReal.ofReal (Real.exp (N * δ ^ 2 / (2 * c ^ 2))))
  have h3 : {ω | δ * N ≤ ∑ s ∈ Finset.range T, Y s ω} ⊆ {ω | ENNReal.ofReal
      (Real.exp (N * δ ^ 2 / (2 * c ^ 2))) ≤ weight I Y c (δ / c ^ 2) T ω} := by
    intro ω hω
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    have h4 : δ / c ^ 2 * (δ * N) ≤ δ / c ^ 2 * ∑ s ∈ Finset.range T, Y s ω :=
      mul_le_mul_of_nonneg_left hω (by positivity)
    rw [hN]
    have h5 : N * δ ^ 2 / (2 * c ^ 2) = δ / c ^ 2 * (δ * N) - (δ / c ^ 2 * c) ^ 2 / 2 * N := by
      field_simp; ring
    rw [h5]; linarith
  have h6 := (mul_le_mul_right (measure_mono (μ := Measure.infinitePi μ) h3)
    (ENNReal.ofReal (Real.exp (N * δ ^ 2 / (2 * c ^ 2))))).trans (h2.trans h1)
  rw [measureReal_def]
  refine ENNReal.toReal_le_of_le_ofReal (Real.exp_pos _).le ?_
  have h7 : ENNReal.ofReal (Real.exp (-N * δ ^ 2 / (2 * c ^ 2))) *
      ENNReal.ofReal (Real.exp (N * δ ^ 2 / (2 * c ^ 2))) = 1 := by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    ring_nf; simp
  calc _ = ENNReal.ofReal (Real.exp (-N * δ ^ 2 / (2 * c ^ 2))) *
        (ENNReal.ofReal (Real.exp (N * δ ^ 2 / (2 * c ^ 2))) *
          Measure.infinitePi μ {ω | δ * N ≤ ∑ s ∈ Finset.range T, Y s ω}) := by
        rw [← mul_assoc, h7, one_mul]
    _ ≤ ENNReal.ofReal (Real.exp (-N * δ ^ 2 / (2 * c ^ 2))) * 1 := by gcongr
    _ = _ := mul_one _

/-- A law of large numbers: if infinitely many scores are earned, the upper limit of their averages is
at most `0`. -/
theorem IsScore.ae_eventually_le (h : IsScore μ I Y c) (hc : 0 < c) :
    ∀ᵐ ω ∂Measure.infinitePi μ, Tendsto (fun t ↦ count I t ω) atTop atTop →
      ∀ δ > (0 : ℝ), ∀ᶠ t in atTop, ∑ s ∈ Finset.range t, Y s ω ≤ δ * count I t ω := by
  classical
  have key (δ : ℝ) (hδ : 0 < δ) : ∀ᵐ ω ∂Measure.infinitePi μ,
      Tendsto (fun t ↦ count I t ω) atTop atTop →
      ∀ᶠ t in atTop, ∑ s ∈ Finset.range t, Y s ω ≤ δ * count I t ω := by
    set η := δ ^ 2 / (4 * c ^ 2) with hη
    have hη0 : 0 < η := by positivity
    let a : ℕ → ℝ≥0∞ := fun j ↦ ENNReal.ofReal (Real.exp (-η * j))
    let b : ℕ → ℝ≥0∞ := fun j ↦ ENNReal.ofReal (Real.exp (-η * j) * (Real.exp η - 1))
    have hexp : 0 < Real.exp η - 1 := by linarith [Real.add_one_lt_exp hη0.ne']
    have hab (j : ℕ) : a (j + 1) + b (j + 1) ≤ a j := by
      simp only [a, b]
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
      have : Real.exp (-η * j) = Real.exp (-η * (j + 1 : ℕ)) * Real.exp η := by
        rw [← Real.exp_add]; push_cast; ring_nf
      rw [this]; ring
    set l := δ / c ^ 2 with hl
    let g : ℕ → (∀ t, X t) → ℝ≥0∞ := fun s ↦
      (I s).indicator fun ω ↦ weight I Y c l (s + 1) ω * b (count I (s + 1) ω)
    have hg (s : ℕ) : Measurable (g s) :=
      Measurable.indicator (f := fun ω ↦ weight I Y c l (s + 1) ω * b (count I (s + 1) ω))
        ((h.measurable_weight l (s + 1)).mul ((measurable_from_nat (f := b)).comp
          (measurable_count h.measurableSet (s + 1)))) (h.measurableSet s)
    have h1 : ∫⁻ ω, ∑' s, g s ω ∂Measure.infinitePi μ ≤ a 0 := by
      rw [lintegral_tsum fun s ↦ (hg s).aemeasurable]
      refine ENNReal.tsum_le_of_sum_range_le fun t ↦ ?_
      rw [← lintegral_finsetSum _ fun s _ ↦ hg s]
      refine le_trans (lintegral_mono fun ω ↦ ?_)
        (h.lintegral_le (l := l) (by positivity) a b hab t)
      exact le_add_self
    have h2 : ∀ᵐ ω ∂Measure.infinitePi μ, ∑' s, g s ω < ∞ :=
      ae_lt_top (Measurable.tsum hg)
        (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h1)
    filter_upwards [h2] with ω hω hcount
    have h3 : ∀ᶠ s in atTop, g s ω < ENNReal.ofReal (Real.exp η - 1) :=
      (ENNReal.tendsto_atTop_zero_of_tsum_ne_top hω.ne).eventually_lt_const
        (ENNReal.ofReal_pos.2 hexp)
    obtain ⟨s₀, hs₀⟩ := eventually_atTop.1 h3
    -- the bound right after a score
    have h4 (s : ℕ) (hs : s₀ ≤ s) (hI : ω ∈ I s) :
        ∑ r ∈ Finset.range (s + 1), Y r ω ≤ δ * count I (s + 1) ω := by
      by_contra hcon
      push Not at hcon
      refine absurd (hs₀ s hs) (not_lt.2 ?_)
      simp only [g, Set.indicator_of_mem hI, weight, b]
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← mul_assoc, ← Real.exp_add]
      refine ENNReal.ofReal_le_ofReal (le_mul_of_one_le_left hexp.le (Real.one_le_exp ?_))
      have h5 : l * (δ * count I (s + 1) ω) ≤ l * ∑ r ∈ Finset.range (s + 1), Y r ω :=
        mul_le_mul_of_nonneg_left hcon.le (by positivity)
      have h6 : (l * c) ^ 2 / 2 + η ≤ l * δ := by
        rw [hl, hη]; field_simp; nlinarith [sq_nonneg δ]
      nlinarith [mul_le_mul_of_nonneg_right h6 (Nat.cast_nonneg (α := ℝ) (count I (s + 1) ω))]
    -- between two scores nothing changes
    obtain ⟨t₀, ht₀⟩ := (hcount.eventually_gt_atTop (count I s₀ ω)).exists
    refine eventually_atTop.2 ⟨t₀, fun t ht ↦ ?_⟩
    have h7 : ∀ t, count I s₀ ω < count I t ω → s₀ ≤ t →
        ∑ s ∈ Finset.range t, Y s ω ≤ δ * count I t ω := by
      intro t
      induction t with
      | zero => intro h; simp [count] at h
      | succ t ih =>
        intro h8 h9
        by_cases hI : ω ∈ I t
        · refine h4 t ?_ hI
          rcases Nat.lt_or_ge t s₀ with h10 | h10
          · have : t + 1 = s₀ := by omega
            rw [this] at h8; omega
          · exact h10
        · rw [Finset.sum_range_succ, h.zero t ω hI, add_zero, count_succ, ite_eq_right hI, add_zero]
          rw [count_succ, ite_eq_right hI, add_zero] at h8
          refine ih h8 ?_
          by_contra h10
          have : t + 1 = s₀ := by omega
          rw [← this, count_succ, ite_eq_right hI, add_zero] at h8
          omega
    have hmono : Monotone fun t ↦ count I t ω := monotone_nat_of_le_succ fun t ↦ by
      rw [count_succ]; omega
    refine h7 t (ht₀.trans_le (hmono ht)) ?_
    by_contra h11
    push Not at h11
    exact absurd (hmono h11.le) (not_le.2 (ht₀.trans_le (hmono ht)))
  have h2 : ∀ᵐ ω ∂Measure.infinitePi μ, ∀ q : ℕ, Tendsto (fun t ↦ count I t ω) atTop atTop →
      ∀ᶠ t in atTop, ∑ s ∈ Finset.range t, Y s ω ≤ 1 / (q + 1 : ℝ) * count I t ω :=
    ae_all_iff.2 fun q ↦ key _ (by positivity)
  filter_upwards [h2] with ω hω hcount δ hδ
  obtain ⟨q, hq⟩ := exists_nat_one_div_lt hδ
  filter_upwards [hω q hcount] with t ht
  exact ht.trans (by gcongr)

end BetterInformed

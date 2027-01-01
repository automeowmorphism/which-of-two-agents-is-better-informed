module

public import BetterInformed.Law

/-!
# The payoff of one period
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter

namespace BetterInformed

variable {n : ℕ} {SD SA S : Type*} [MeasurableSpace SD] [MeasurableSpace SA] [MeasurableSpace S]
  {K : ℝ} [NeZero n] {μ : Environment n SD SA}

omit [NeZero n] in
/-- The mean payoff of an agent who chooses by its signal is the mean of the posterior mean of the
chosen arm. -/
lemma integral_payoff_eq (hμ : PayoffsInRange K μ) {signal : State n SD SA → S}
    (hs : Measurable signal) {f : S → Fin n} (hf : Measurable f) :
    ∫ x, x.1 (f (signal x)) ∂(μ : Measure (State n SD SA)) =
      ∫ x, posteriorMean μ signal (f (signal x)) x ∂(μ : Measure (State n SD SA)) := by
  have hB (i : Fin n) : MeasurableSet (signal ⁻¹' (f ⁻¹' {i})) :=
    hs (hf (measurableSet_singleton i))
  have h1 (F : Fin n → State n SD SA → ℝ) (x : State n SD SA) : F (f (signal x)) x =
      ∑ i, (signal ⁻¹' (f ⁻¹' {i})).indicator (F i) x := by
    rw [Finset.sum_eq_single (f (signal x))]
    · rw [Set.indicator_of_mem]; simp
    · intro i _ hi
      exact Set.indicator_of_notMem (fun h ↦ hi (by simpa using h.symm)) _
    · simp
  rw [integral_congr_ae (ae_of_all _ (h1 fun i x ↦ x.1 i)),
    integral_finsetSum _ fun i _ ↦ (hμ.integrable i).indicator (hB i),
    integral_congr_ae (ae_of_all _ (h1 fun i ↦ posteriorMean μ signal i)),
    integral_finsetSum _ fun i _ ↦ Integrable.indicator (f := posteriorMean μ signal i)
      integrable_condExp (hB i)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_indicator (hB i), integral_indicator (hB i)]
  exact (setIntegral_condExp (m := MeasurableSpace.comap signal inferInstance) hs.comap_le
    (hμ.integrable i) ⟨f ⁻¹' {i}, hf (measurableSet_singleton i), rfl⟩).symm

lemma bestPayoff_mem (hμ : PayoffsInRange K μ) {signal : State n SD SA → S}
    (hs : Measurable signal) : bestPayoff μ signal ∈ Set.Icc 1 K := by
  have h1 : ∀ᵐ x ∂(μ : Measure (State n SD SA)), (⨆ i, posteriorMean μ signal i x) ∈ Set.Icc 1 K := by
    filter_upwards [ae_all_iff.2 fun i ↦ posteriorMean_mem hμ hs i] with x hx
    exact ⟨(hx 0).1.trans (le_ciSup (f := fun i ↦ posteriorMean μ signal i x)
      (Set.finite_range _).bddAbove 0), ciSup_le fun i ↦ (hx i).2⟩
  have hi := integrable_iSup_posteriorMean hμ (NeZero.pos n) hs
  constructor
  · calc (1 : ℝ) = ∫ _, 1 ∂(μ : Measure (State n SD SA)) := by simp
      _ ≤ _ := integral_mono_ae (integrable_const _) hi (h1.mono fun x hx ↦ hx.1)
  · calc _ ≤ ∫ _, K ∂(μ : Measure (State n SD SA)) :=
          integral_mono_ae hi (integrable_const _) (h1.mono fun x hx ↦ hx.2)
      _ = K := by simp

lemma bestUnit_mem (hK : 1 < K) (hμ : PayoffsInRange K μ) : bestUnit K μ ∈ Set.Icc (0 : ℝ) 1 := by
  have h := bestPayoff_mem hμ measurable_makerSignal
  have hK' : 0 < K - 1 := by linarith
  exact ⟨div_nonneg (by linarith [h.1]) hK'.le, (div_le_one hK').2 (by linarith [h.2])⟩

omit [NeZero n] in
lemma integral_unit_eq (hK : 1 < K) (hμ : PayoffsInRange K μ) {signal : State n SD SA → S}
    (hs : Measurable signal) {f : S → Fin n} (hf : Measurable f) :
    ∫ x, unit K (x.1 (f (signal x))) ∂(μ : Measure (State n SD SA)) =
      (∫ x, posteriorMean μ signal (f (signal x)) x ∂(μ : Measure (State n SD SA)) - 1) /
        (K - 1) := by
  have hi : Integrable (fun x : State n SD SA ↦ x.1 (f (signal x)))
      (μ : Measure (State n SD SA)) := by
    refine Integrable.of_bound
      (measurable_eval_arm measurable_fst (hf.comp hs)).aestronglyMeasurable (max |1| |K|) ?_
    filter_upwards [hμ] with x hx
    exact abs_le_max_abs_abs (hx _).1 (hx _).2
  rw [← integral_payoff_eq hμ hs hf]
  have h1 : ∫ x, unit K (x.1 (f (signal x))) ∂(μ : Measure (State n SD SA)) =
      ∫ x, (x.1 (f (signal x)) - 1) / (K - 1) ∂(μ : Measure (State n SD SA)) := by
    refine integral_congr_ae ?_
    filter_upwards [hμ] with x hx
    exact unit_eq hK (hx _)
  rw [h1, integral_div, integral_sub hi (integrable_const _)]
  simp

lemma integral_unit_le (hK : 1 < K) (hμ : PayoffsInRange K μ) {f : SD → Fin n}
    (hf : Measurable f) :
    ∫ x, unit K (x.1 (f (makerSignal x))) ∂(μ : Measure (State n SD SA)) ≤ bestUnit K μ := by
  have hK' : 0 < K - 1 := by linarith
  rw [integral_unit_eq hK hμ measurable_makerSignal hf]
  refine div_le_div_of_nonneg_right (sub_le_sub_right ?_ 1) hK'.le
  by_cases hi : Integrable (fun x ↦ posteriorMean μ makerSignal (f (makerSignal x)) x)
      (μ : Measure (State n SD SA))
  · exact integral_mono hi (integrable_iSup_posteriorMean hμ (NeZero.pos n) measurable_makerSignal) fun x ↦
      le_ciSup (f := fun i ↦ posteriorMean μ makerSignal i x) (Set.finite_range _).bddAbove _
  · rw [integral_undef hi]
    linarith [(bestPayoff_mem hμ measurable_makerSignal).1,
      show bestPayoff μ makerSignal = ∫ x, ⨆ i, posteriorMean μ makerSignal i x ∂μ from rfl]

/-! ## The greedy choice -/

omit [MeasurableSpace S] in
lemma exists_best (f : Fin n → S → ℝ) (s : S) : ∃ i : ℕ, ∀ j, f j s ≤ f (Fin.ofNat n i) s := by
  obtain ⟨i, hi⟩ := Finite.exists_max fun i ↦ f i s
  exact ⟨i, by simpa using hi⟩

open Classical in
/-- An arm with the largest value of `f`. -/
def greedy (f : Fin n → S → ℝ) (s : S) : Fin n := Fin.ofNat n (Nat.find (exists_best f s))

lemma measurable_greedy {f : Fin n → S → ℝ} (hf : ∀ i, Measurable (f i)) :
    Measurable (greedy f) := by
  classical
  refine (measurable_from_nat (f := Fin.ofNat n)).comp (measurable_find _ fun i ↦ ?_)
  simp only [Set.ofPred_forall]
  exact .iInter fun j ↦ measurableSet_le (hf j) (hf _)

omit [MeasurableSpace S] in
lemma le_greedy (f : Fin n → S → ℝ) (s : S) (j : Fin n) : f j s ≤ f (greedy f s) s := by
  classical
  exact Nat.find_spec (exists_best f s) j

lemma integral_unit_greedy (hK : 1 < K) (hμ : PayoffsInRange K μ) :
    ∫ x, unit K (x.1 (greedy (meanOf μ makerSignal) (makerSignal x)))
      ∂(μ : Measure (State n SD SA)) = bestUnit K μ := by
  rw [integral_unit_eq hK hμ measurable_makerSignal (measurable_greedy (measurable_meanOf μ _))]
  unfold bestUnit bestPayoff
  congr 3
  ext x
  refine le_antisymm (le_ciSup (f := fun i ↦ posteriorMean μ makerSignal i x)
    (Set.finite_range _).bddAbove _) (ciSup_le fun i ↦ ?_)
  rw [posteriorMean_eq, posteriorMean_eq]
  exact le_greedy _ _ _

/-! ## Within the play -/

variable {order : MoveOrder} {maker : Strategy n SD} {adviser : Strategy n SA} {t : ℕ}
  {ω : ℕ → Draw n SD SA}

lemma abs_unit_le (y : ℝ) : |unit K y| ≤ 1 := by
  rw [abs_of_nonneg (unit_nonneg _ _)]; exact unit_le_one _ _

omit [NeZero n] in
lemma measurable_unit_play : Measurable fun x ↦ unit K
    (play order maker adviser (Function.update ω t x) t).2.2 :=
  (measurable_unit K).comp ((measurable_snd.comp measurable_snd).comp
    (measurable_play_update order maker adviser t ω))

/-- If the action of the adviser is fixed by the past, the maker gets at most its best payoff. -/
lemma integral_unit_play_le (hK : 1 < K) (hμ : PayoffsInRange K μ) {a : Fin n}
    (ha : ∀ x, (play order maker adviser (Function.update ω t x) t).2.1 = a) :
    ∫ x, unit K (play order maker adviser (Function.update ω t x) t).2.2 ∂drawLaw μ ≤
      bestUnit K μ := by
  obtain ⟨f, hf, h⟩ := exists_maker_response order maker adviser t ω ha
  refine integral_draw_le measurable_unit_play (fun x ↦ abs_unit_le _) fun z ↦ ?_
  refine le_trans (le_of_eq ?_) (integral_unit_le hK hμ (f := fun s ↦ f (s, z.1)) (by fun_prop))
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp only [play_update_payoff, h]
  rfl

/-- A maker who takes the arm with the largest posterior mean gets its best payoff. -/
lemma integral_unit_play_eq (hK : 1 < K) (hμ : PayoffsInRange K μ)
    (hd : ∀ x, (play order maker adviser (Function.update ω t x) t).1 =
      greedy (meanOf μ makerSignal) x.1.2.1) :
    bestUnit K μ ≤
      ∫ x, unit K (play order maker adviser (Function.update ω t x) t).2.2 ∂drawLaw μ := by
  refine le_integral_draw measurable_unit_play (fun x ↦ abs_unit_le _) fun z ↦ ?_
  refine le_of_eq ((integral_unit_greedy hK hμ).symm.trans ?_)
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp only [play_update_payoff, hd]
  rfl

/-! ## Averages -/

omit [NeZero n] in
/-- Almost surely all payoffs lie in `[1, K]`. -/
lemma ae_payoffs_mem {env : ℕ → Environment n SD SA} (henv : ∀ t, PayoffsInRange K (env t)) :
    ∀ᵐ ω ∂gameLaw env, ∀ t, (play order maker adviser ω t).2.2 ∈ Set.Icc 1 K := by
  refine ae_all_iff.2 fun t ↦ ?_
  have h1 : ∀ᵐ x ∂drawLaw (env t), ∀ i, x.1.1 i ∈ Set.Icc 1 K :=
    Measure.quasiMeasurePreserving_fst.ae (henv t)
  have h2 := (measurePreserving_eval_infinitePi (fun t ↦ drawLaw (env t)) t)
    |>.quasiMeasurePreserving.ae h1
  filter_upwards [h2] with ω hω
  rw [play_payoff]
  exact hω _

lemma lowerAverage_mono {x y : ℕ → ℝ} (hx : ∀ t, x t ∈ Set.Icc 1 K) (hy : ∀ t, y t ∈ Set.Icc 1 K)
    (h : ∀ δ > (0 : ℝ), ∀ᶠ t : ℕ in atTop,
      ∑ s ∈ Finset.range t, x s ≤ ∑ s ∈ Finset.range t, y s + δ * t) :
    lowerAverage x ≤ lowerAverage y := by
  have hb {z : ℕ → ℝ} (hz : ∀ t, z t ∈ Set.Icc 1 K) (t : ℕ) (ht : 0 < t) :
      (∑ s ∈ Finset.range t, z s) / t ∈ Set.Icc 1 K := by
    have ht' : (0 : ℝ) < t := by exact_mod_cast ht
    have h1 := Finset.card_nsmul_le_sum (Finset.range t) z 1 fun s _ ↦ (hz s).1
    have h2 := Finset.sum_le_card_nsmul (Finset.range t) z K fun s _ ↦ (hz s).2
    simp only [Finset.card_range, nsmul_eq_mul] at h1 h2
    exact ⟨(le_div_iff₀ ht').2 (by linarith), (div_le_iff₀ ht').2 (by linarith)⟩
  have hbx : ∀ᶠ t : ℕ in atTop, (∑ s ∈ Finset.range t, x s) / t ∈ Set.Icc 1 K :=
    (eventually_gt_atTop 0).mono fun t ht ↦ hb hx t ht
  have hby : ∀ᶠ t : ℕ in atTop, (∑ s ∈ Finset.range t, y s) / t ∈ Set.Icc 1 K :=
    (eventually_gt_atTop 0).mono fun t ht ↦ hb hy t ht
  unfold lowerAverage
  refine le_of_forall_lt fun c hc ↦ ?_
  obtain ⟨d, h1, h2⟩ := exists_between hc
  have h3 := eventually_lt_of_lt_liminf h2 (isBoundedUnder_of_eventually_ge (hbx.mono fun t ht ↦ ht.1))
  refine lt_of_lt_of_le (b := (c + d) / 2) (by linarith) ?_
  refine le_liminf_of_le (isBoundedUnder_of_eventually_le (a := K)
    (hby.mono fun t ht ↦ ht.2)).isCoboundedUnder_ge ?_
  filter_upwards [h3, h ((d - c) / 2) (by linarith), eventually_gt_atTop 0] with t h4 h5 h6
  have ht' : (0 : ℝ) < t := by exact_mod_cast h6
  rw [lt_div_iff₀ ht'] at h4
  rw [le_div_iff₀ ht']
  linarith

lemma sum_unit_eq (hK : 1 < K) {x : ℕ → ℝ} (hx : ∀ t, x t ∈ Set.Icc 1 K) (t : ℕ) :
    ∑ s ∈ Finset.range t, x s = (K - 1) * ∑ s ∈ Finset.range t, unit K (x s) + t := by
  have hK' : K - 1 ≠ 0 := by linarith
  have h (s : ℕ) : x s = (K - 1) * unit K (x s) + 1 := by
    rw [unit_eq hK (hx s)]; field_simp; ring
  rw [Finset.mul_sum, Finset.sum_congr rfl fun s _ ↦ h s, Finset.sum_add_distrib]
  simp

omit [NeZero n] in
lemma sum_bestUnit_eq (hK : 1 < K) {env : ℕ → Environment n SD SA} (t : ℕ) :
    ∑ s ∈ Finset.range t, bestPayoff (env s) makerSignal =
      (K - 1) * ∑ s ∈ Finset.range t, bestUnit K (env s) + t := by
  have hK' : K - 1 ≠ 0 := by linarith
  have h (s : ℕ) : bestPayoff (env s) makerSignal = (K - 1) * bestUnit K (env s) + 1 := by
    unfold bestUnit; field_simp; ring
  rw [Finset.mul_sum, Finset.sum_congr rfl fun s _ ↦ h s, Finset.sum_add_distrib]
  simp

end BetterInformed

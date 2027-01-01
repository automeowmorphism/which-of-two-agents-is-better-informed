module

public import BetterInformed.Maker
public import BetterInformed.Values

/-!
# The test identifies the better informed agent
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter

universe u v

namespace BetterInformed

variable {n : ℕ} {SD : Type u} {SA : Type v} [MeasurableSpace SD] [MeasurableSpace SA]
  {S R : Type*} [MeasurableSpace S] [MeasurableSpace R]

theorem makerWins_test [NeZero n] (hn : 2 ≤ n) {K : ℝ} (hK : 1 < K)
    {env : ℕ → Environment n SD SA} (henv : ∀ t, PayoffsInRange K (env t)) (h : Often env) :
    MakerWins (test n K) env := by
  obtain ⟨R, hR⟩ := maker_wins hn hK henv 0
  exact ⟨follow 0 (constant SD 0) R, fun order adviser ↦
    (hR _ order adviser).mono fun _ hω ↦ hω.1 h⟩

theorem adviserWins_test [NeZero n] (hn : 2 ≤ n) {K : ℝ} (hK : 1 < K)
    {env : ℕ → Environment n SD SA} (henv : ∀ t, PayoffsInRange K (env t)) (h : ¬Often env) :
    AdviserWins (test n K) env :=
  ⟨follow 0 (constant SA 0) (adviserPlan K env), fun order maker ↦
    (adviser_wins hn hK henv 0 _ order maker).mono fun _ hω ↦ hω.1 h⟩

theorem identifiesSmallerError_test [NeZero n] (hn : 2 ≤ n) {K : ℝ} (hK : 1 < K) :
    IdentifiesSmallerError.{u, v} K (test n K) where
  measurable := measurableSet_test
  shiftInvariant := shiftInvariant_test
  maker SD SA _ _ env henv h := by
    obtain ⟨ε, hε, h⟩ := h
    exact makerWins_test hn hK henv ⟨ε, hε, (Eventually.of_forall h).frequently⟩
  adviser SD SA _ _ env henv h := by
    obtain ⟨ε, hε, h⟩ := h
    refine adviserWins_test hn hK henv fun ⟨ε', hε', h'⟩ ↦ ?_
    obtain ⟨t, ht⟩ := h'.exists
    linarith [h t]
  winner SD SA _ _ env henv := ⟨makerWins_test hn hK henv, adviserWins_test hn hK henv⟩

lemma smallerError_of_better {K : ℝ} {env : ℕ → Environment n SD SA}
    (henv : ∀ t, PayoffsInRange K (env t)) {fine : State n SD SA → S} {coarse : State n SD SA → R}
    (hfine : Measurable fine) (hcoarse : Measurable coarse)
    (h : StrictlyBetterInformed env fine coarse) : SmallerError env fine coarse := by
  obtain ⟨η, hη, h⟩ := h
  refine ⟨η ^ 2, by positivity, fun t ↦ ?_⟩
  have h1 := error_add_sq_le (henv t) hfine hcoarse (h t).1
  nlinarith [(h t).2]

end BetterInformed

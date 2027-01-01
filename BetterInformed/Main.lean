module

public import BetterInformed.Equilibrium
public import BetterInformed.Finite

/-!
# The main theorems
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter

universe u v

namespace BetterInformed

variable {n : ℕ} {SD : Type u} {SA : Type v} [MeasurableSpace SD] [MeasurableSpace SA]
  {S R : Type*} [MeasurableSpace S] [MeasurableSpace R]

/-- For all `n ≥ 2` and `K > 1` there is one test that identifies the agent with the smaller
error. -/
theorem exists_test_identifies_smaller_error (hn : 2 ≤ n) {K : ℝ} (hK : 1 < K) :
    ∃ T : Set (ℕ → Outcome n), IdentifiesSmallerError.{u, v} K T := by
  have : NeZero n := ⟨by omega⟩
  exact ⟨test n K, identifiesSmallerError_test hn hK⟩

/-- If the signal `fine` determines `coarse`, the error of `coarse` minus the error of `fine` is at
least the square of the difference of the best expected payoffs. -/
theorem error_add_sq_le_of_determines {K : ℝ} (μ : Environment n SD SA) (hμ : PayoffsInRange K μ)
    {fine : State n SD SA → S} {coarse : State n SD SA → R}
    (hfine : Measurable fine) (hcoarse : Measurable coarse) (h : Determines μ fine coarse) :
    error μ fine + (bestPayoff μ fine - bestPayoff μ coarse) ^ 2 ≤ error μ coarse := by
  exact error_add_sq_le hμ hfine hcoarse h

/-- Every test that identifies the agent with the smaller error also identifies the better informed
agent: if one agent knows all that the other knows, and this is worth at least a fixed amount in
every period, then this agent has a winning strategy. -/
theorem IdentifiesSmallerError.identifies_better_informed {K : ℝ} {T : Set (ℕ → Outcome n)}
    (hT : IdentifiesSmallerError.{u, v} K T) (env : ℕ → Environment n SD SA)
    (henv : ∀ t, PayoffsInRange K (env t)) :
    (StrictlyBetterInformed env makerSignal adviserSignal → MakerWins T env) ∧
    (StrictlyBetterInformed env adviserSignal makerSignal → AdviserWins T env) := by
  exact ⟨fun h ↦ hT.maker SD SA env henv
      (smallerError_of_better henv measurable_makerSignal measurable_adviserSignal h),
    fun h ↦ hT.adviser SD SA env henv
      (smallerError_of_better henv measurable_adviserSignal measurable_makerSignal h)⟩

/-- For every `ε > 0` and every `N` there is a test that sees the first `horizon n ε N` periods. If
one agent has the smaller error in these periods, by at least `ε * (K - 1) ^ 2` in each of them, then
this agent has one strategy that loses with probability at most `exp (-N * ε ^ 2 / (128 * n ^ 2))`
against every strategy of the other, for all three orders of moves. This says nothing if `N = 0`, or
if `ε` is so large that no agent can have such an advantage. -/
theorem exists_finite_test (hn : 2 ≤ n) {K : ℝ} (hK : 1 < K) {ε : ℝ} (hε : 0 < ε) (N : ℕ) :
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
  have : NeZero n := ⟨by omega⟩
  exact finite_test_aux hn hK hε N

/-- There is a test `T` as above with the following property for all environments, every weight `w`
with `0 < w < 1 / 2` and each order of moves. The randomised rule has an equilibrium. In every
equilibrium, almost surely, `T` selects the agent who has a winning strategy, and the long-run payoff
is the lower limit of the averages of the best expected payoffs that the maker can reach with its own
signals. -/
theorem exists_test_with_good_equilibria (hn : 2 ≤ n) {K : ℝ} (hK : 1 < K) :
    ∃ T : Set (ℕ → Outcome n), IdentifiesSmallerError.{u, v} K T ∧
      ∀ (SD : Type u) (SA : Type v) [MeasurableSpace SD] [MeasurableSpace SA]
        (env : ℕ → Environment n SD SA), (∀ t, PayoffsInRange K (env t)) →
        ∀ (w : ℝ), 0 < w → w < 1 / 2 → ∀ order : MoveOrder,
          (∃ maker adviser, IsEquilibrium K T w env order maker adviser) ∧
          ∀ maker adviser, IsEquilibrium K T w env order maker adviser →
            ∀ᵐ ω ∂gameLaw env,
              (MakerWins T env → play order maker adviser ω ∈ T) ∧
              (AdviserWins T env → play order maker adviser ω ∉ T) ∧
              longRunPayoff (play order maker adviser ω) =
                lowerAverage fun t ↦ bestPayoff (env t) makerSignal := by
  have : NeZero n := ⟨by omega⟩
  refine ⟨test n K, identifiesSmallerError_test hn hK, fun SD SA _ _ env henv w h0 h1 order ↦
    ⟨exists_equilibrium hn hK henv h0 h1 order, fun maker adviser h ↦ ?_⟩⟩
  filter_upwards [equilibrium_good hn hK henv h0 h1 h] with ω hω
  refine ⟨fun h2 ↦ hω.1 ?_, fun h2 ↦ hω.2.1 ?_, hω.2.2⟩
  · by_contra h3
    exact not_both_win h2 (adviserWins_test hn hK henv h3)
  · intro h3
    exact not_both_win (makerWins_test hn hK henv h3) h2

end BetterInformed

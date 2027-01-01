module

public import Mathlib

/-!
# Which of two agents is better informed

Babichenko, “Testing decision makers without counterfactuals”, arXiv 2606.02095, Section 5.

In every period a decision maker chooses one of `n` arms and an adviser names one. The public sees
these two actions and the payoff of the chosen arm, but not the private signals of the two agents.
Can a test find out which of them is better informed, also if one agent moves after the other? Can it
also give the decision maker a reason to decide well?

Payoffs lie in `[1, K]`, as in the source. The arms are the elements of `Fin n`, and the periods are
numbered `0, 1, 2, …`. Signals may take values in any measurable spaces.

This file contains the definitions and the statements only; each `sorry` stands for a proof.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter

universe u v

namespace BetterInformed

/-! ## One period -/

/-- What nature draws in one period: the payoffs of the `n` arms, the signal of the maker and the
signal of the adviser. -/
abbrev State (n : ℕ) (SD : Type u) (SA : Type v) :=
  (Fin n → ℝ) × SD × SA

variable {n : ℕ} {SD : Type u} {SA : Type v} [MeasurableSpace SD] [MeasurableSpace SA]
  {S R : Type*} [MeasurableSpace S] [MeasurableSpace R]

/-- The signal that the maker sees. -/
def makerSignal (x : State n SD SA) : SD := x.2.1

/-- The signal that the adviser sees. -/
def adviserSignal (x : State n SD SA) : SA := x.2.2

/-- The environment of a period: any joint law of the payoffs and the two signals. -/
abbrev Environment (n : ℕ) (SD : Type u) (SA : Type v) [MeasurableSpace SD] [MeasurableSpace SA] :=
  ProbabilityMeasure (State n SD SA)

/-- Almost surely all payoffs lie in `[1, K]`. -/
def PayoffsInRange (K : ℝ) (μ : Environment n SD SA) : Prop :=
  ∀ᵐ x ∂(μ : Measure (State n SD SA)), ∀ i, x.1 i ∈ Set.Icc 1 K

/-- The conditional expectation of the payoff of arm `i`, given the signal. -/
def posteriorMean (μ : Environment n SD SA) (signal : State n SD SA → S) (i : Fin n) :
    State n SD SA → ℝ :=
  condExp (MeasurableSpace.comap signal inferInstance) (μ : Measure (State n SD SA))
    (fun x ↦ x.1 i)

/-- The mean squared error of the posterior means, summed over the arms. -/
def error (μ : Environment n SD SA) (signal : State n SD SA → S) : ℝ :=
  ∑ i, ∫ x, (x.1 i - posteriorMean μ signal i x) ^ 2 ∂(μ : Measure (State n SD SA))

/-- The best expected payoff of an agent who sees the signal and chooses an arm. -/
def bestPayoff (μ : Environment n SD SA) (signal : State n SD SA → S) : ℝ :=
  ∫ x, ⨆ i, posteriorMean μ signal i x ∂(μ : Measure (State n SD SA))

/-! ## Strategies and play -/

/-- What the public sees of one period: the choice of the maker, the arm named by the adviser, and
the payoff of the chosen arm. -/
abbrev Outcome (n : ℕ) := Fin n × Fin n × ℝ

/-- Who moves first in every period. -/
inductive MoveOrder
  | simultaneous
  | makerFirst
  | adviserFirst

/-- A strategy of an agent with signals in `S`. In period `t` it chooses an arm from the action of
the other agent in this period (`none` if the agent has not seen it), the outcomes of the earlier
periods, and the agent's own signals and coins of the periods `0, …, t`. -/
abbrev Strategy (n : ℕ) (S : Type*) [MeasurableSpace S] :=
  (t : ℕ) → Option (Fin n) →
    {f : (Fin t → Outcome n) × (Fin (t + 1) → S × unitInterval) → Fin n // Measurable f}

/-- All that is drawn in one period: the state, the coin of the maker and the coin of the
adviser. -/
abbrev Draw (n : ℕ) (SD : Type u) (SA : Type v) :=
  State n SD SA × unitInterval × unitInterval

/-- The periods are independent. In each period the state follows the environment of this period,
and the two coins are uniform on `[0, 1]` and independent of the state and of each other. -/
def gameLaw (env : ℕ → Environment n SD SA) : Measure (ℕ → Draw n SD SA) :=
  Measure.infinitePi fun t ↦ (env t : Measure (State n SD SA)).prod (volume.prod volume)

/-- The outcome of period `t`, defined by recursion on `t`. -/
def play (order : MoveOrder) (maker : Strategy n SD) (adviser : Strategy n SA)
    (ω : ℕ → Draw n SD SA) (t : ℕ) : Outcome n :=
  let past : Fin t → Outcome n := fun s ↦ play order maker adviser ω s
  let makerMove (seen : Option (Fin n)) : Fin n :=
    (maker t seen).val (past, fun s ↦ (makerSignal (ω s).1, (ω s).2.1))
  let adviserMove (seen : Option (Fin n)) : Fin n :=
    (adviser t seen).val (past, fun s ↦ (adviserSignal (ω s).1, (ω s).2.2))
  let actions : Fin n × Fin n :=
    match order with
    | .simultaneous => (makerMove none, adviserMove none)
    | .makerFirst =>
      let d := makerMove none
      (d, adviserMove (some d))
    | .adviserFirst =>
      let a := adviserMove none
      (makerMove (some a), a)
  (actions.1, actions.2, (ω t).1.1 actions.1)
termination_by t
decreasing_by exact s.isLt

/-! ## Identification

A test is a set `T` of sequences of outcomes. The maker is selected if the outcomes of the play form
a sequence in `T`, and the adviser is selected otherwise. -/

/-- Deleting the first outcome never changes who is selected. -/
def ShiftInvariant (T : Set (ℕ → Outcome n)) : Prop :=
  ∀ o : ℕ → Outcome n, (fun t ↦ o (t + 1)) ∈ T ↔ o ∈ T

/-- The maker has one strategy that is selected with probability `1` for all three orders of moves
and against every strategy of the adviser. It may depend on the environments. -/
def MakerWins (T : Set (ℕ → Outcome n)) (env : ℕ → Environment n SD SA) : Prop :=
  ∃ maker : Strategy n SD, ∀ (order : MoveOrder) (adviser : Strategy n SA),
    ∀ᵐ ω ∂gameLaw env, play order maker adviser ω ∈ T

/-- The adviser has one strategy that is selected with probability `1` for all three orders of moves
and against every strategy of the maker. It may depend on the environments. -/
def AdviserWins (T : Set (ℕ → Outcome n)) (env : ℕ → Environment n SD SA) : Prop :=
  ∃ adviser : Strategy n SA, ∀ (order : MoveOrder) (maker : Strategy n SD),
    ∀ᵐ ω ∂gameLaw env, play order maker adviser ω ∉ T

/-- In every period the error of the first signal is smaller, by at least a fixed `ε > 0`. -/
def SmallerError (env : ℕ → Environment n SD SA) (first : State n SD SA → S)
    (second : State n SD SA → R) : Prop :=
  ∃ ε > 0, ∀ t, error (env t) first + ε ≤ error (env t) second

/-- `T` is a measurable, shift-invariant test with the following property for all signal spaces and
all sequences of environments with payoffs in `[1, K]`. If one agent has the smaller error, by a
fixed margin, then this agent has a winning strategy. In general, the maker has a winning strategy if
its error is smaller by a fixed margin in infinitely many periods, and otherwise the adviser has
one. -/
structure IdentifiesSmallerError (K : ℝ) (T : Set (ℕ → Outcome n)) : Prop where
  measurable : MeasurableSet T
  shiftInvariant : ShiftInvariant T
  maker : ∀ (SD : Type u) (SA : Type v) [MeasurableSpace SD] [MeasurableSpace SA]
    (env : ℕ → Environment n SD SA), (∀ t, PayoffsInRange K (env t)) →
    SmallerError env makerSignal adviserSignal → MakerWins T env
  adviser : ∀ (SD : Type u) (SA : Type v) [MeasurableSpace SD] [MeasurableSpace SA]
    (env : ℕ → Environment n SD SA), (∀ t, PayoffsInRange K (env t)) →
    SmallerError env adviserSignal makerSignal → AdviserWins T env
  winner : ∀ (SD : Type u) (SA : Type v) [MeasurableSpace SD] [MeasurableSpace SA]
    (env : ℕ → Environment n SD SA), (∀ t, PayoffsInRange K (env t)) →
    let often := ∃ ε > 0, ∃ᶠ t in atTop,
      error (env t) makerSignal + ε ≤ error (env t) adviserSignal
    (often → MakerWins T env) ∧ (¬often → AdviserWins T env)

/-- For all `n ≥ 2` and `K > 1` there is one test that identifies the agent with the smaller
error. -/
theorem exists_test_identifies_smaller_error (hn : 2 ≤ n) {K : ℝ} (hK : 1 < K) :
    ∃ T : Set (ℕ → Outcome n), IdentifiesSmallerError.{u, v} K T := by
  sorry

/-! ## Nested information -/

/-- Almost surely, the signal `coarse` is a measurable function of the signal `fine`. -/
def Determines (μ : Environment n SD SA) (fine : State n SD SA → S)
    (coarse : State n SD SA → R) : Prop :=
  ∃ f : S → R, Measurable f ∧ ∀ᵐ x ∂(μ : Measure (State n SD SA)), coarse x = f (fine x)

/-- If the signal `fine` determines `coarse`, the error of `coarse` minus the error of `fine` is at
least the square of the difference of the best expected payoffs. -/
theorem error_add_sq_le_of_determines {K : ℝ} (μ : Environment n SD SA) (hμ : PayoffsInRange K μ)
    {fine : State n SD SA → S} {coarse : State n SD SA → R}
    (hfine : Measurable fine) (hcoarse : Measurable coarse) (h : Determines μ fine coarse) :
    error μ fine + (bestPayoff μ fine - bestPayoff μ coarse) ^ 2 ≤ error μ coarse := by
  sorry

/-- In every period the signal `fine` determines `coarse`, and its best expected payoff is larger,
by at least a fixed `η > 0`. -/
def StrictlyBetterInformed (env : ℕ → Environment n SD SA) (fine : State n SD SA → S)
    (coarse : State n SD SA → R) : Prop :=
  ∃ η > 0, ∀ t, Determines (env t) fine coarse ∧
    bestPayoff (env t) coarse + η ≤ bestPayoff (env t) fine

/-- Every test that identifies the agent with the smaller error also identifies the better informed
agent: if one agent knows all that the other knows, and this is worth at least a fixed amount in
every period, then this agent has a winning strategy. -/
theorem IdentifiesSmallerError.identifies_better_informed {K : ℝ} {T : Set (ℕ → Outcome n)}
    (hT : IdentifiesSmallerError.{u, v} K T) (env : ℕ → Environment n SD SA)
    (henv : ∀ t, PayoffsInRange K (env t)) :
    (StrictlyBetterInformed env makerSignal adviserSignal → MakerWins T env) ∧
    (StrictlyBetterInformed env adviserSignal makerSignal → AdviserWins T env) := by
  sorry

/-! ## Finitely many periods -/

/-- The number of periods of the finite test: `m * w + g + N`, where `m = 2 * n * ⌈4 * n / ε⌉`, and
`w` and `g` are the least natural numbers with `2 ^ w ≥ 32 * n / ε` and `2 ^ g ≥ m`. -/
def horizon (n : ℕ) (ε : ℝ) (N : ℕ) : ℕ :=
  let m := 2 * n * ⌈4 * n / ε⌉₊
  m * Nat.clog 2 ⌈32 * n / ε⌉₊ + Nat.clog 2 m + N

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
  sorry

/-! ## Good decisions in the long run -/

/-- The lower limit of the averages of `x 0, …, x (N - 1)` as `N` tends to infinity. -/
def lowerAverage (x : ℕ → ℝ) : ℝ :=
  liminf (fun N : ℕ ↦ (∑ t ∈ Finset.range N, x t) / N) atTop

/-- The long-run payoff of the maker. -/
def longRunPayoff (o : ℕ → Outcome n) : ℝ :=
  lowerAverage fun t ↦ (o t).2.2

/-- The probability of selecting the maker under the randomised rule. With probability `1 - w` the
rule follows the test `T`. Otherwise it selects the maker with a probability equal to the long-run
payoff, rescaled from `[1, K]` to `[0, 1]`. -/
def selectionProbability (K : ℝ) (T : Set (ℕ → Outcome n)) (w : ℝ) (o : ℕ → Outcome n) : ℝ :=
  T.indicator (fun _ ↦ 1 - w) o + w * max 0 (min 1 ((longRunPayoff o - 1) / (K - 1)))

/-- The expected probability of selecting the maker. -/
def value (K : ℝ) (T : Set (ℕ → Outcome n)) (w : ℝ) (env : ℕ → Environment n SD SA)
    (order : MoveOrder) (maker : Strategy n SD) (adviser : Strategy n SA) : ℝ :=
  ∫ ω, selectionProbability K T w (play order maker adviser ω) ∂gameLaw env

/-- No agent can raise its own probability of being selected by a change of its strategy alone. -/
def IsEquilibrium (K : ℝ) (T : Set (ℕ → Outcome n)) (w : ℝ) (env : ℕ → Environment n SD SA)
    (order : MoveOrder) (maker : Strategy n SD) (adviser : Strategy n SA) : Prop :=
  (∀ maker', value K T w env order maker' adviser ≤ value K T w env order maker adviser) ∧
  ∀ adviser', value K T w env order maker adviser ≤ value K T w env order maker adviser'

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
  sorry

end BetterInformed

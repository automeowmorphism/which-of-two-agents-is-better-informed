# What we claim (2026-12-31)

**Category 1, fully proved in Lean**, for the test, nested information, the finite version and long-run payoffs. Theorems C and D and Proposition 3 of the paper are proved only on paper (category 4) and are marked so.

| Result | Paper | Lean theorem in `BetterInformedChallenge.lean` | Category |
|---|---|---|---|
| A shift-invariant test under which the agent with the smaller error is selected with probability 1: all orders of moves, changing environments, any information | Theorem A | `exists_test_identifies_smaller_error` | 1 |
| Who wins in general: the decision maker if its error is smaller by a fixed margin in infinitely many periods, and otherwise the adviser | Proposition in Section 4 | same theorem, field `winner` | 1 |
| Nested information, the hypothesis of the source | Lemma in Section 2, corollary in Section 4 | `error_add_sq_le_of_determines`, `identifies_better_informed` | 1 |
| Finite horizon without announcements from outside, with an explicit number of periods | Proposition in Section 4 | `exists_finite_test` | 1 |
| Best long-run payoff, and the test selects the right agent, in every equilibrium of a randomised rule | Theorem B | `exists_test_with_good_equilibria` | 1 |
| Order of growth of the number of periods in the finite version | same proposition | none, paper only | 4 |
| Finite horizon with announced questions | Proposition in Section 3 | none, paper only | 4 |
| No frequency test with a convex winning set for the decision maker, sequential moves | Theorem C | none, paper only | 4 |
| Frequency tests that work, in a fixed environment with nested information | Theorem D | none, paper only | 4 |

Lean uses only its standard axioms (propext, Classical.choice, Quot.sound), and nothing is assumed beyond the hypotheses of the statements. The library builds without `sorry`. The Comparator accepted the proof in a sandbox (2026-12-31, commit 9f161ff; the Lean files have not changed since).

Known theorems used in the parts that are only on paper: Azuma–Hoeffding inequality, strong law for bounded martingale differences, Blackwell's approachability theorem (only in C).

## Is the question answered?

- Can general tests identify the better informed agent when the moves are sequential? Yes (A).
- Can they also give the decision maker a reason to make good decisions? In a relaxed form: for the long-run payoff, with a randomised test and identification with probability 1 − λ (B). The source has this for simultaneous moves. We don't show it for exact identification or for optimal choices in every period.
- Shift-invariant tests: yes (A).
- Tests that see only frequencies: partly. Convex sets: no (C). General sets, decision maker first: yes (D). Adviser first, with the source's rule for choosing one limit point: open.

## Conventions

- The gap between the errors is at least a fixed ε > 0 in every period, as in the source's definition for changing environments. For nested information the source's condition implies ours.
- The winning strategies may depend on all environments, as we read the source, and the decision maker uses this: it has to know how well the adviser is informed. The test does not know the environments.
- The rule in B uses one random draw at the end.
- The finite version needs a known lower bound on the gap.

## Earlier work

No earlier answer found (searches on 2026-12-31: web, arXiv). The list of papers that cite the source could not be loaded. Of Al-Najjar and Weinstein we read the 2006 draft, and of Feinberg and Stewart only the abstract and the description by Kavaler and Smorodinsky.

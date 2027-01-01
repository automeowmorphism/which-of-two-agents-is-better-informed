# Which of two agents is better informed, when only the chosen action is tried

[Paper](paper.pdf) · [Lean statements](BetterInformedChallenge.lean) · [Lean proof](BetterInformed)

> This is an experiment with AI, mostly for learning. AI wrote the statements and proofs.

**Problem** ([Babichenko, 2026](https://arxiv.org/abs/2606.02095), Section 5): a decision maker chooses one of n options again and again, and an adviser names an option too. Only the payoff of the chosen option is seen. Both want to be selected as the better informed one. Tests that add up a score per period can find out who is better informed if both act at the same time, but not if they act one after the other. Can other tests do it, and can they also give the decision maker a reason to decide well?

**Answer:** yes to the first question. The idea is similar to “I cut, you choose”: the decision maker announces a score for every possible exam question, and the adviser chooses the question. One explicit test works for all orders of moves and for environments that change with time: the agent with the smaller mean squared error has a strategy that is selected with probability 1. If one agent knows all that the other knows, as in Babichenko's model, this is the better informed one. For the second question we extend Babichenko's result for simultaneous moves to moves one after the other: a test with a small random part selects the right agent in every equilibrium with probability at least 1 − λ, for any chosen λ with 0 < λ < 1/2, and the long-run payoff is the best that the decision maker can reach alone.

## Details

- **Assumptions:** the periods are independent, and the gap between the two errors stays above some ε > 0. The test does not know ε or the environments. It uses only n and the range of the payoffs.
- **Not covered:** optimal choices in every single period. The result is about the long-run payoff.
- **Not only nested information:** neither agent needs to know everything that the other knows. But then a smaller error does not always mean better decisions, and the paper has an example.
- **Tests that see only frequencies** (one environment repeated for ever, nested information): if the agents move one after the other, no single test with a convex winning set for the decision maker works in all these environments. Other sets work if the decision maker moves first. If the adviser moves first, we have a test that sees all limit points of the frequencies. We don't know if one limit point, chosen in lexicographic order as in the source, is enough.
- **Finite version:** for n options, a known margin ε between the errors (with payoffs rescaled to [0, 1]) and error probability δ, about n²ε⁻² log(1/δ) + n²ε⁻¹ log(n/ε) periods are enough, up to a constant.
- **Earlier work:** we found no earlier answer, but may have missed one. The paper lists the related work.
- **In Lean:** the test, the rule for who wins, nested information, the finite version, and the result on long-run payoffs, with nothing assumed beyond Lean's standard axioms. The results on tests that see only frequencies are proved only on paper.
- **Written by:** GPT-6.3 Astra and Claude Opus 5.6. Not peer reviewed.

## Checking the Lean proof

[`BetterInformedChallenge.lean`](BetterInformedChallenge.lean) holds only the definitions and the statements, so that is the file to read. To build the proof:

    lake exe cache get
    lake build

To check that the proof matches the challenge file and uses only the standard axioms (needs `bubblewrap`):

    lake comparator --config comparator.json

If you're working on this problem, know of earlier work, or spot an error, please open an issue. Released under the [Apache 2.0 licence](LICENSE).

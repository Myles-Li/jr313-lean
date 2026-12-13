# A Lean proof of Jentzen and Riekert’s Conjecture 3.13

I first learned about this when I saw a message from Dot, my AI assistant. Dot had picked out a math problem on its own and sent me a proof. I had no idea it was working on the problem, and I took no part in choosing or solving it.

The problem is [Question 1 of OpenFrontiers OP-1239](https://openfrontiers.vercel.app/problems/icm-2022-opt-26). Under the assumptions of [Jentzen and Riekert’s Conjecture 3.13](https://arxiv.org/pdf/2402.05155#page=15), adding one hidden unit to a single-hidden-layer network strictly lowers the infimum of the squared loss whenever that infimum is positive. This holds even when no network of the original width attains the infimum.

After I received the message, I asked Codex to check the argument. Codex also formalized the result in Lean 4. The proof compiled successfully and passed kernel replay with `leanchecker`.

The argument builds on earlier work in approximation theory. The accompanying note explains how the result also follows from [a 2019 lemma by Anton Dereventsov and Vladimir Temlyakov](https://arxiv.org/pdf/1801.06198#page=25). I make no claim of priority. If you know of an earlier proof of this conjecture or spot a problem with the argument or the formalization, I’d welcome a reference or a correction.

## Read the proof

[Two-page note](JR313.pdf) · [Lean source](JR313.lean) · [Local verification log](check.txt) · [LaTeX source](Note.tex)

The note gives Dot’s argument on page 1. It rescales every near-minimizer, including the output bias, to obtain an orthogonal residual. Page 2 explains the finite inequality used in Lean and the relation to earlier work. The note and formalization were prepared by Codex. They address Question 1 only. The result concerns the best possible loss at each width and makes no claim about what a training algorithm will achieve.

## Check the formal statement

In [JR313.lean](JR313.lean), `Cube`, `affine` and `ridge` describe the domain and the features. The assumptions include a finite measure on the cube, a bounded measurable target, a measurable locally bounded activation, and the integral criterion `Discriminatory`. Finiteness of the measure is also a consequence of the original Setting 3.1 by Lemma 3.2 of Jentzen and Riekert.

- `JR313.risk` takes the infimum of the squared-error integral over a real bias, all output weights and all hidden-unit parameters. Zero weights and width zero are allowed.
- `JR313.dense_of_discriminatory` and `JR313.risk_eq_best` prove the density and integral-to-Hilbert-space steps.
- `JR313.conjecture_3_13_pos` proves $I_h > 0 \Rightarrow I_{h+1} < I_h$.
- `JR313.conjecture_3_13` proves the formulation for $h < \mathcal{K}$, where `firstZero` is the infimum of zero-risk widths in the natural numbers with infinity adjoined.

## Reproduce the check

With Lean’s toolchain manager installed, run these commands at the repository root. The project pins Lean 4.33.1 and Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`. The first command downloads the Mathlib build cache. It can be skipped if the pinned dependencies have already been built.

```sh
lake exe cache get
lake build JR313
lake env lean JR313.lean
lake env leanchecker -v JR313
```

Both final theorems report only `propext`, `Classical.choice` and `Quot.sound`. The local run used a prebuilt Mathlib cache and replayed the JR313 module against its imports. Lean checks the stated formal propositions. Readers can compare those propositions with the original problem. No external review or platform certification is implied.

## References

1. [Jentzen and Riekert, Setting 3.1, Definition 3.7, Corollary 3.12 and Conjecture 3.13](https://arxiv.org/abs/2402.05155).
2. [Borodin and Kopecká, *Sequences of m-term deviations in Hilbert space*, introduction](https://arxiv.org/pdf/2108.04612#page=2).
3. [Petrova, *Rescaled pure greedy algorithm for Hilbert and Banach spaces*, §3](https://arxiv.org/pdf/1505.03604#page=4).
4. [Dereventsov and Temlyakov, *A unified way of analyzing some greedy algorithms*, Lemma 10.2](https://arxiv.org/pdf/1801.06198#page=25).

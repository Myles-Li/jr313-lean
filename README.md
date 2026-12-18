# Two Lean proofs of Jentzen and Riekert’s Conjecture 3.13

Can one more hidden unit lower the best squared error when no best network exists? **Yes, whenever the infimum is positive**, under the assumptions of [Jentzen and Riekert, arXiv:2402.05155v1, p. 15](https://arxiv.org/pdf/2402.05155v1#page=15).

For a shallow network of width $h$ with real output weights and bias, let $I_h$ be the infimum of the squared loss over all its parameters. The conclusion is

$$
I_h>0 \quad\Longrightarrow\quad I_{h+1}<I_h.
$$

Improving each individual network would leave a gap in the argument. The improvements might shrink to zero along a sequence approaching the infimum. The two proofs below show why this cannot happen.

| Proof | Read | Check | How it works |
|---|---|---|---|
| Rescaling and orthogonality | [Two-page PDF](JR313.pdf) · [LaTeX](Note.tex) | [JR313.lean](JR313.lean) | Rescale the entire output, including its bias. Orthogonality turns a hypothetical plateau into a contradiction with density. |
| Finite averaging | [Three-page PDF](OP1239Q1.pdf) · [Markdown](OP1239Q1.md) · [Typst](OP1239Q1.typ) | [OP1239Q1.lean](OP1239Q1.lean) | Fix a better finite reference. Each of its terms gives a feasible one-unit extension. Their average loss bounds the new infimum. |

## Scope and provenance

Both proofs address **Question 1 only** of [OpenFrontiers OP-1239](https://openfrontiers.vercel.app/problems/icm-2022-opt-26). They concern the best achievable error in the sense of an infimum. They give no guarantee about SGD, training speed, or Question 2.

- **[v1.0.0](https://github.com/Myles-Li/jr313-lean/releases/tag/v1.0.0), December 13, 2026.** Dot, the account holder’s AI assistant, selected the question and supplied the rescaling argument on its own. The account holder first learned of that work from Dot’s message and then asked Codex to check it. Codex prepared the note and formalization. The original PDF, LaTeX, Lean source and [verification log](check.txt) remain unchanged.
- **[OpenFrontiers S-0001](https://openfrontiers.vercel.app/problems/icm-2022-opt-26#submission-6385e6b6-6e2b-4101-bded-be0fd1714b61).** ChatGPT and Codex contributed to the second argument, checks, text and formalization. The three-page note expands the submission. The [discussion](https://openfrontiers.vercel.app/problems/icm-2022-opt-26#discussion) links the earlier proof. The submission is classified as partial progress on the parent problem.

The numbering follows the 2024 preprint. In the [March 2025 manuscript](https://zenodo.org/records/15101184), Corollary 3.13 concerns a different statement. The [journal DOI](https://doi.org/10.1137/24M1639464) identifies the article.

## What Lean checks

> *I need someone to Lean on*

The input is a product of closed real intervals with a finite Borel measure. The target is bounded and measurable. The activation is measurable, locally bounded and discriminatory in the sense of Definition 3.7. Both modules connect the infimum of the squared-error integral over network parameters to the Hilbert-space argument. Width zero and zero output weights are allowed.

| Declaration | Result |
|---|---|
| `JR313.conjecture_3_13_pos` | Strict decrease from positive infimal risk. |
| `JR313.conjecture_3_13` | Strict decrease below the first width with zero infimum, allowing infinity. |
| `OP1239.question_one` | Equivalence of the two conditions and strict decrease for the finite-measure formulation. |
| `OP1239.conjecture_3_13` | The preprint formulation, deriving finite measure from finite squared losses at constant outputs 0 and 1. |

The first module uses a finite span estimate in place of a limiting argument. The second uses span induction to obtain a quadratic estimate sufficient for strict decrease. The explicit numerical lower bound in the second note is a paper result and has no separate Lean theorem here.

## Licenses and attribution

The following grants cover only the rights the project can license in its own contributions.

| Material | License |
|---|---|
| Lean proofs (`JR313.lean`, `OP1239Q1.lean`) and project configuration (`lakefile.toml`, `lean-toolchain`, `.gitattributes`, `.gitignore`) | [MIT](LICENSE). Retain the copyright and permission notices when redistributing copies or substantial portions. |
| Original text and figures in this README and both notes, including their source and PDF forms (`Note.tex`, `JR313.pdf`, `OP1239Q1.md`, `OP1239Q1.typ`, `OP1239Q1.pdf`) | [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/). |

**Suggested credit for the notes.** *Two Lean proofs of Jentzen and Riekert’s Conjecture 3.13*, [jr313-lean](https://github.com/Myles-Li/jr313-lean), version or commit used, [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Link to the specific note or revision and indicate any changes.

These grants do not change the terms of the original problem, cited publications, OpenFrontiers records, third-party code, dependencies or embedded fonts. Preserve their respective credits and licenses. See [scope and provenance](#scope-and-provenance) and the references below. The generated dependency manifest, checksum list and tool output in the verification logs are records, with no separate license grant here. Any project Lean source reproduced in the logs remains under MIT.

## Reproduce the checks

The project pins Lean 4.33.1 and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`. With Lean’s toolchain manager installed, run from the repository root.

```sh
lake exe cache get
lake build JR313 OP1239Q1
lake env leanchecker -v JR313 OP1239Q1
```

The [combined verification log](check-both.txt) records both builds against the pinned precompiled dependencies, separate kernel replays and a joint import. The reported axioms are `propext`, `Classical.choice` and `Quot.sound`. These are local checks. Editorial review and verification by an external platform are separate. [SHA256SUMS](SHA256SUMS) lists the hashes of the tracked files other than the checksum list itself.

## Related work

The arguments use established techniques from greedy approximation. No claim of priority is made.

1. [Jentzen and Riekert](https://arxiv.org/abs/2402.05155v1), Setting 3.1, Definition 3.7, Proposition 3.11, Corollary 3.12 and Conjecture 3.13.
2. [Borodin and Kopecká](https://arxiv.org/pdf/2108.04612#page=2), *Sequences of m-term deviations in Hilbert space*, introduction.
3. [Petrova](https://arxiv.org/pdf/1505.03604#page=4), *Rescaled pure greedy algorithm for Hilbert and Banach spaces*, §3.
4. [Dereventsov and Temlyakov](https://arxiv.org/pdf/1801.06198#page=25), *A unified way of analyzing some greedy algorithms*, Lemma 10.2. The first note explains how this estimate also yields the result.
5. [Barron, Cohen, Dahmen and DeVore](https://arxiv.org/pdf/0803.1718#page=15), *Approximation and learning by greedy algorithms*, proof of Theorem 2.4, equations (2.43)–(2.45).

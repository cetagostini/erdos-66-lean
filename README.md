# Which changes preserve a logarithmic representation limit?

[Paper (PDF)](paper/erdos-66.pdf) · [Typst source](paper/erdos-66.typ) · [Lean statements](Challenge.lean) · [Proofs](Solution.lean) · [Palomar metadata](formalization.yaml)

For a set $A$ of nonnegative integers, let $r_A(n)$ count ordered pairs in $A^2$ with sum $n$. Thus $(2,5)$ and $(5,2)$ count separately, and $(3,3)$ counts once. Write $L(A)=c$ if $r_A(n)/\log n$ tends to the finite real number $c$ as $n$ runs through all sufficiently large integers. The logarithm is natural.

Adding or removing one integer changes the count at each $n$ by at most two. Finitely many changes therefore preserve the limit. We prove that a set $S$ of positions allows arbitrary changes without affecting any existing finite limit, for any $A$, if and only if

$$
|S\cap[0,n]|=o(\log n).
$$

It suffices to test whether $A\mapsto A\cup S$ preserves the limit zero for **every** $A$ with $L(A)=0$. If the quotient for $S$ does not tend to zero, the empty set already gives a counterexample. Otherwise we can say exactly how much the quotient can grow.

**Theorem 1.** Put $s(n)=|S\cap[0,n]|$ and $\sigma=\limsup_{n\to\infty}s(n)/\log n$, possibly infinite. If $A$ and $B$ agree outside $S$, the upper limit of $|r_A(n)-r_B(n)|/\log n$ is at most $2\sigma$. If $L(S)=0$, then

$$
\max_{L(R)=0}\limsup_{n\to\infty}\frac{r_{R\cup S}(n)}{\log n}=2\sigma.
$$

For each $x\in S\cap[0,q]$, put its partner $2q-x$ in $R$. Both orders of the pair represent $2q$ in the union. Only $(q,q)$ can be counted twice, giving at least $2s(q)-1$ representations. Choose $q$ along a sequence realizing $\sigma$ and space the reflected blocks far enough apart to keep $L(R)=0$. Section 2 of the [paper](paper/erdos-66.pdf) proves the bound and its attainment on one page.

## What the eleven statements say

All names below are in `Erdos66.Submission`. [Challenge.lean](Challenge.lean) defines the counts as sizes of sets. [Solution.lean](Solution.lean) shows that the corresponding finite sums give the same counts.

| Statement | Meaning |
| --- | --- |
| `limsup_bound` | Theorem 1(a): the normalized absolute difference has upper limit at most $2\sigma$. |
| `limsup_attained` | Theorem 1(b): if $L(S)=0$, some $R$ of limit zero attains $2\sigma$ after adjoining $S$. |
| `stability` | Universal preservation of finite limits is equivalent to the size test above. |
| `zero_test` | Testing unions at limit zero is equivalent to that same test. |
| `sharp_bound` | At target $n$, at most $2\#(S\cap[0,n])-r_S(n)$ representations can change. Taking the full set and its complement of $S$ attains the bound. |
| `attainable` | A real limit occurs for a set excluding zero exactly when it is nonnegative. The empty set works for zero. |
| `erdos_66` | There is a nonzero limit, answering [Erdős Problem 66](https://www.erdosproblems.com/66) in ordered-pair form. The proof takes $c=1$. |
| `prescribe` | At any nonnegative limit, one can prescribe membership on all of a set passing the size test, including at zero if requested. |
| `words` | For every $k\ge 0$, prescribe a word of length $k+1$ starting at $2^{(k+1)^3}$. One set excluding zero realizes all the words at the given nonnegative limit. |
| `continuum` | For each such limit there is an injection from subsets of the naturals to witnesses excluding zero. Membership at the $k$th word's start recovers the $k$th bit. |
| `words_continuum` | Even with every word fixed, continuum many witnesses remain. The independent bits at three times the word starts recover the indexing set. |

## Reading the proof

- The stability proof does not depend on the existence proof. Start with [the pointwise bound](Erdos66/SparseChanges.lean) and [reflection](Erdos66/SparsePreservation.lean). [LogPeak](Erdos66/LogPeak.lean) handles infinite upper limits. [SparseSlots](Erdos66/SparseSlots.lean) separates the prescribed words from the code bits.
- For existence, start with the [model convolution](Erdos66/Analysis/Convolution.lean) and the [48-digit construction](Erdos66/Oracle/Construction.lean). [Transfer](Erdos66/Oracle/Transfer.lean) proves the bounds needed for Fang's [near and far estimates](Erdos66/Fang/). The finite samples need not agree with one another. [PrescribedLimit](Erdos66/PrescribedLimit.lean) uses compactness to obtain a single infinite set.
- [Erdos66.lean](Erdos66.lean) combines the two arguments. The limit holds along the full sequence without any unproved number-theoretic hypothesis. The proof gives no efficient algorithm for deciding membership.

**One fixed positive limit.** Proposition 5 and Appendix C give a written argument that testing all sets with any one prescribed $L(A)=c>0$ also suffices. For $L(S)=0$ the corresponding maximum is $c+2\sigma$. This argument uses Proposition 4 and the sampling estimates in §§5–8 of [Fang's paper](https://zenodo.org/records/25121854/files/erdos-66-limit.pdf), not just his existence theorem. Neither this extension nor its mixed-count lemma is one of the eleven Lean claims.

## Reproduce

Install [Lean via elan](https://lean-lang.org/install/). From the repository root:

```sh
lake exe cache get
lake build
```

The toolchain is Lean 4.37.1; [the manifest](lake-manifest.json) pins Mathlib and its dependencies. To build just the stability proof, use `lake build Erdos66.SparsePreservation`.

For sandboxed comparison on Linux with Bubblewrap, put the toolchain's `nanoda_bin` on `PATH` first. Elan's proxies alone are not sufficient.

```sh
export PATH="$(lean --print-prefix)/bin:$PATH"
lake comparator --config comparator.json
```

`Challenge.lean` contains eleven intentional statement holes. The proofs use only `propext`, `Classical.choice` and `Quot.sound`.

The local commands cover Lean and NanoDa. **con-ron runs in the hosted [Palomar workflow](.github/workflows/palomar.yml).** All eleven statements passed [preflight 52019109406](https://github.com/cetagostini/erdos-66-lean/actions/runs/52019109406) at [abf40cd77340afbe0b5b82a7f5709916abb9b60a](https://github.com/cetagostini/erdos-66-lean/commit/abf40cd77340afbe0b5b82a7f5709916abb9b60a). The con-ron log records 82,300 accepted declarations. The [earlier run](https://github.com/cetagostini/erdos-66-lean/actions/runs/52012434523) at [4b201e5](https://github.com/cetagostini/erdos-66-lean/commit/4b201e578165465dcc74835b4690caf5b6d42b57) covers only the original eight. Preflight is not [registration](https://submit.palomar-registry.org/).

To regenerate the PDF with Python 3 and Typst 0.15.1, run `python3 paper/build.py`. [The figures](paper/figures.typ) compute their counts from the examples. Appendix A maps the construction to Lean declarations. Appendix B gives the endpoint estimates and reproduction commands. Appendix C treats one fixed positive limit. The embedded `erdos-66-lean.zip` contains all Lean files, the workflow, pinned build inputs, licences and paper sources. Extract it with `pdfdetach -saveall paper/erdos-66.pdf`.

## Credit and scope

AI agents developed the mathematical arguments and Lean proofs, searched the literature, drafted the exposition and prepared the figures. Section 6 of the [paper](paper/erdos-66.pdf) describes the work of each model. Feedback on the earlier paper suggested counting both orders along a sequence attaining the upper limit and using separate positions for the code bits.

Carlos Trujillo directed the project and reviewed the earlier manuscript internally. Under [Palomar's authorship policy](https://github.com/PalomarRegistry/PalomarPolicy/blob/main/CONTRIBUTING.md#31-fields-checked-mechanically), the [formalization metadata](formalization.yaml) names him as the person responsible for the Lean project and records the models under `automation`.

The formal comparison covers the eleven statements in §5. It does not verify the written argument or establish novelty. We claim neither a full human check of the arguments and citations nor independent human peer review.

[Chengyi Fang (MathLab), Theorem 1](https://doi.org/10.5281/zenodo.25121854) already proves that every positive limit occurs; see [Palomar entry 000045, v1](https://palomar-registry.org/entry?id=PALOMAR-2026-12-14-000045&version=1). The positive-limit proof here uses [Fang's Lean release](https://github.com/F1Justin/MathLab/tree/f0f9d9b8d42bcefc034d34df5224a9cdb61180e1/papers/editions/erdos-66-limit/lean) for the grid, sampling and estimates for nearby and distant stages. The 105 Lean files marked “Adapted from MathLab” contain 13,045 of 39,475 lines across 142 Lean files (33%). These are whole-file counts, including comments and local edits, not a count of verbatim lines. `PrescribedLimit.lean` also adapts parts of Fang's `Compact.lean` and `FullTail.lean`.

Both digit constructions use sixteen planes, stored parabola indices, layered-norm coloring and prefix-dependent translations. Our 48-place variant gives each class place a filler instead of using a separate buffer. One carry calculation works at all places. The bound of $2^{96}$ fixes only the first label, so it bounds an entire row. Applied to one cell it is weaker than Fang's $2^{16}$ with both labels fixed. The finite-digit proposition is an internal step, not a separate Challenge claim.

Fang reports [JenW1N's verification](https://conjectures.io/results/dd63ba31-a22e-425a-a036-5f8318fd39ee) of the nonzero-limit question on 11 December 2026 UTC. Epoch's proofs give [one quarter](https://github.com/epoch-research/LeanOpenProblems-results/blob/bc034f995df7176a1a44199f665f936b18ea0d17/runs/bloom68-gpt62astra-swarm32/b68p-sw32-e66-b26qqi7ycqx1rjck/Erdos66.erdos_66/Submission/prover-9/Spec.lean) and [one](https://github.com/epoch-research/LeanOpenProblems-results/blob/c8a4bc90c56fd3f2ba82e3d8ad41a67313ae0029/runs/erdos-gpt-6.3-astra_max-01a269b4-94cd-723a-b0c3-a95c32da48f7/Erdos66.erdos_66/Submission/Spec.lean). Related counts appear in [Fang, Corollary 8.5](https://hexagonmath.org/pdf/2612.01081v1#page=22) and [Epoch's incidence identity](https://github.com/epoch-research/LeanOpenProblems-results/blob/75414cedbdb671746455ce7c523c62e7677451d3/runs/erdos-gpt-6-astra-1000usd-t4aijzkukl7718bm/Erdos66.erdos_66/Submission/UnrestrictedRepairIncidenceExplore.lean#L23). We make no claim of priority for Problem 66 or for the criterion.

## Recorded token usage

The table lists the models alphabetically. Counts include repeated reads of cached material and do not measure mathematical contribution.

| Model | Antigravity | Oh My Pi (OMP) | Total tokens |
| --- | ---: | ---: | ---: |
| Claude Opus 5.5 | 29,731,824 | 45,490,107 | 75,221,931 |
| Claude Opus 5.6 | 0 | 51,691 | 51,691 |
| Gemini 4 Carbon | 62,352,080 | 0 | 62,352,080 |
| Gemini 4 Neon | 724,256,721 | 0 | 724,256,721 |
| Gemini Helium | 800,472 | 0 | 800,472 |
| GPT-6.1 Terra | 0 | 666,796 | 666,796 |
| GPT-6.2 Sol | 0 | 14,370,180 | 14,370,180 |
| GPT-6.3 Astra | 0 | 45,751,656 | 45,751,656 |
| **Total** | 817,141,097 | 106,330,430 | 923,471,527 |

Cache reads account for 860,942,031 tokens: 760,036,305 in Antigravity and 100,905,726 in OMP. The totals exclude the separate publishing session.

Antigravity counts cover 123 worker sessions and the part of the coordinating session devoted to this problem. Gemini 4 Neon's total includes both effort settings and the handoff. For seven Neon sessions the tracking records exceed the transcript exports. The table uses the tracking records for all workers and the native log for the coordinator.

OMP counts cover two main sessions and 28 subagent sessions in full, including turns after the proof was complete. The total for Claude Opus 5.5 combines its usage in both systems.

## Maintenance and licence

This is a maintainer-only research record. **Please do not submit pull requests, issues or other contributions.** You may study, fork and reuse the work under the applicable licences.

[Apache-2.0](LICENSE) applies to this project, including the adapted [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/tree/a370ac7b70407eff0cef2472ba36997aeba5a45f) definitions and problem statement credited in [Counting](Erdos66/Counting.lean) and [Erdos66.lean](Erdos66.lean). Fang's code in `Erdos66/Fang/` and the credited portions of `PrescribedLimit.lean` retain his [MIT notice](Erdos66/Fang/LICENSE).

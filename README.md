# Which changes preserve a logarithmic representation limit?

[Paper (PDF)](paper/erdos-66.pdf) · [Typst source](paper/erdos-66.typ) · [Lean statements](Challenge.lean) · [Proofs](Solution.lean) · [Palomar metadata](formalization.yaml)

For a set $A$ of nonnegative integers, let $r_A(n)$ count ordered pairs in $A^2$ with sum $n$. Thus $(2,5)$ and $(5,2)$ count separately, and $(3,3)$ counts once. Write $L(A)=c$ when $r_A(n)/\log n$ tends to the finite real number $c$ along **all** natural numbers. The logarithm is natural.

**Which positions can we leave completely free?** Allow any membership changes inside a set $S$, keeping everything outside it fixed. These changes always preserve $L(A)$, whenever it exists, exactly when

$$
|S\cap[0,n]|=o(\log n).
$$

Even testing only the operation $A\mapsto A\cup S$ on sets with $L(A)=0$ gives the same criterion. The converse is the point: if $S$ fails the size test but has limit zero itself, reflecting well-separated prefixes of $S$ gives a second zero-limit set whose union with $S$ has large spikes. This classifies **sets of allowed changes**, not the effect of a particular edit on a particular set.

## What the eight statements say

All names below are in `Erdos66.Submission`. [Challenge.lean](Challenge.lean) defines the counts literally as cardinalities. [Solution.lean](Solution.lean) identifies them with the finite sums used in the proofs.

| Statement | Meaning |
| --- | --- |
| `stability` | Universal preservation of finite limits is equivalent to the size test above. |
| `zero_test` | Testing unions at limit zero is equivalent to that same test. |
| `sharp_bound` | At target $n$, at most $2\#(S\cap[0,n])-r_S(n)$ representations can change. Taking the full set and its complement of $S$ attains the bound. |
| `attainable` | A real limit occurs for a set excluding zero exactly when it is nonnegative. The empty set works for zero. |
| `erdos_66` | There is a nonzero limit, answering [Erdős Problem 66](https://www.erdosproblems.com/66) in ordered-pair form. The proof takes $c=1$. |
| `prescribe` | At any nonnegative limit, one can prescribe membership on all of a set passing the size test, including at zero if requested. |
| `words` | For every $k\ge 0$, prescribe a word of length $k+1$ starting at $2^{(k+1)^3}$. One set excluding zero realizes all the words at the given nonnegative limit. |
| `continuum` | For each such limit there is an injection from subsets of the naturals to witnesses excluding zero. Membership at the $k$th word's start recovers the $k$th bit. |

## Reading the proof

- **Stability** is independent of the existence proof. Start at [SparseChanges](Erdos66/SparseChanges.lean) for the finite bound and [SparsePreservation](Erdos66/SparsePreservation.lean) for the reflected prefixes. [SparseSlots](Erdos66/SparseSlots.lean) proves that the coding positions are sparse enough.
- **Existence** uses the [model convolution](Erdos66/Analysis/Convolution.lean) and a [48-digit construction](Erdos66/Oracle/Construction.lean). [Transfer](Erdos66/Oracle/Transfer.lean) converts its estimates into the finite input for the adapted [near and far estimates](Erdos66/Fang/). [PrescribedLimit](Erdos66/PrescribedLimit.lean) uses compactness to obtain one infinite witness, without assuming the finite samples extend each other.
- [Erdos66.lean](Erdos66.lean) combines the two arguments. The construction proves existence, not an efficient membership algorithm. No exceptional target set or unproved number-theoretic hypothesis is allowed.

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

Only the eight statement holes in `Challenge.lean` are intentional. The solution may use `propext`, `Classical.choice` and `Quot.sound` only.

The maintainer can run [Palomar preflight](https://github.com/cetagostini/erdos-66-lean/actions/workflows/palomar.yml) on an exact revision. Inspect the mechanical report for that commit, including the external kernel results. This workflow does **not** register a submission. The [Palomar form](https://submit.palomar-registry.org/) uses the public repository URL, full commit SHA and default root paths.

To regenerate the PDF with Python 3 and Typst 0.15.1, run `python3 paper/build.py`. The listings come directly from the Lean files. The attached `erdos-66-lean.zip` contains the complete proof, pinned build inputs, licences and paper sources. If your viewer hides attachments, use `pdfdetach -saveall paper/erdos-66.pdf` or [browse the source](https://github.com/cetagostini/erdos-66-lean).

## Credit and scope

This is an alternative formalization with a stability theorem, **not a first-solution claim**. [Chengyi Fang (MathLab), Theorem 1](https://doi.org/10.5281/zenodo.25121854) already proves every positive limit; see [Palomar entry 000045, v1](https://palomar-registry.org/entry?id=PALOMAR-2026-12-14-000045&version=1). We replace the finite-digit construction and adapt the grid, sampling and near/far estimates from [Fang's Lean release](https://github.com/F1Justin/MathLab/tree/f0f9d9b8d42bcefc034d34df5224a9cdb61180e1/papers/editions/erdos-66-limit/lean). The larger multiplicity bound requires different accuracy and truncation estimates. The digit construction is an internal step, not a separate Challenge claim.

Other records include [JenW1N](https://conjectures.io/results/dd63ba31-a22e-425a-a036-5f8318fd39ee) and Epoch's proofs for [one quarter](https://github.com/epoch-research/LeanOpenProblems-results/blob/bc034f995df7176a1a44199f665f936b18ea0d17/runs/bloom68-gpt62astra-swarm32/b68p-sw32-e66-b26qqi7ycqx1rjck/Erdos66.erdos_66/Submission/prover-9/Spec.lean) and [one](https://github.com/epoch-research/LeanOpenProblems-results/blob/c8a4bc90c56fd3f2ba82e3d8ad41a67313ae0029/runs/erdos-gpt-6.3-astra_max-01a269b4-94cd-723a-b0c3-a95c32da48f7/Erdos66.erdos_66/Submission/Spec.lean). Related changed-pair counts appear in [Fang, §8](https://hexagonmath.org/pdf/2612.01081v1#page=22) and [Epoch's incidence identity](https://github.com/epoch-research/LeanOpenProblems-results/blob/75414cedbdb671746455ce7c523c62e7677451d3/runs/erdos-gpt-6-astra-1000usd-t4aijzkukl7718bm/Erdos66.erdos_66/Submission/UnrestrictedRepairIncidenceExplore.lean#L23). We make no claim of priority for the converse.

Carlos Trujillo directed the project and maintains this release. AI agents contributed substantially to the mathematics, Lean proofs, checks, review and writing. [The metadata](formalization.yaml) describes their roles. Machine checking and agent review do not imply independent human review or journal peer review.

## Maintenance and licence

This is a maintainer-only research record. **Please do not submit pull requests, issues or other contributions.** You may study, fork and reuse the work under the applicable licences.

[Apache-2.0](LICENSE) applies to this project, including the adapted [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/tree/a370ac7b70407eff0cef2472ba36997aeba5a45f) definitions and problem statement credited in [Counting](Erdos66/Counting.lean) and [Erdos66.lean](Erdos66.lean). Fang's code in `Erdos66/Fang/` and the credited portions of `PrescribedLimit.lean` retain his [MIT notice](Erdos66/Fang/LICENSE).

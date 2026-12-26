#let title = [Sharp stability of logarithmic representation limits]
#let author = "Carlos Trujillo"
#let repo = "https://github.com/cetagostini/erdos-66-lean"
#let ink = rgb("19394c")
#let gray = rgb("505b61")
#let rule = 0.45pt + rgb("9eabb0")
#let bib(..ns) = text(fill: ink, "[" + ns.pos().map(str).join(", ") + "]")
#let square = box(inset: (left: 3pt), $□$)
#let running(right) = context {
  set text(size: 8.6pt, fill: gray)
  if counter(page).get().first() > 1 {
    [#author #h(1fr) #right]
    v(3pt)
    line(length: 100%, stroke: rule)
  }
}
#set document(title: title, author: author, keywords: ("Erdős Problem 66", "additive number theory", "Lean 4"))
#set page(paper: "a4", columns: 2, margin: (x: 17mm, top: 20mm, bottom: 18mm),
  header: running(title), footer: align(center, text(9pt, context counter(page).display())))
#set columns(gutter: 19pt)
#set text(font: "Libertinus Serif", size: 10.6pt, lang: "en")
#set par(justify: true, leading: 0.55em, spacing: 0.63em)
#set heading(numbering: "1.")
#show heading: set text(font: "Libertinus Serif", fill: ink, size: 12.5pt, weight: "bold")
#show heading: set block(above: 13pt, below: 6pt, sticky: true)
#show math.equation.where(block: true): set block(above: 6pt, below: 6pt)
#show link: set text(fill: ink)
#show raw: set text(font: ("DejaVu Sans Mono", "New Computer Modern Math", "Libertinus Serif"))

#place(top + center, float: true, scope: "parent", clearance: 12pt)[
  #align(center)[
    #text(size: 20pt, weight: "bold")[#title]
    #v(3pt)
    #text(size: 12.2pt, style: "italic")[Erdős Problem 66 and a formalization in Lean 4]
    #v(6pt)
    #text(size: 11.6pt)[#author]
    #v(1pt)
    #text(size: 9.5pt)[26 December 2026]
  ]
  #v(6pt)
  #block(inset: (x: 13pt))[
    #set text(size: 10.1pt)
    *Abstract.* Let $r_(A)(n)$ count ordered pairs in $A^2$ with sum $n$. Arbitrary changes to $A$
    within a set $S$ preserve every finite limit of $r_(A)(n) \/ log n$ if and only if
    $|S ∩ [0,n]| = o(log n)$. It suffices to test whether adjoining $S$ preserves the limit zero.
    When the size condition fails but $S$ itself has limit zero, we reflect initial segments of
    $S$ about widely spaced endpoints. The resulting set has limit zero, yet for its union with
    $S$ the quotient stays bounded away from zero along a subsequence. Together with Chengyi Fang's
    prescribed-limit theorem this gives continuum many sets for each nonnegative limit, with
    arbitrary binary words at fixed positions. We prove the criterion and outline the alternative
    finite-digit construction in our Lean formalization of Fang's theorem.
  ]
  #v(5pt)
  #line(length: 100%, stroke: rule)
]

= What can be changed?

Let $ℕ={0,1,2,…}$. For $A ⊆ ℕ$ put
$ r_(A)(n) = |{(a,b) ∈ A^2 : a+b=n}|. $
For example, $A={2,5,8}$ gives $r_(A)(10)=3$: the two orders of $2+8$ and the single pair $(5,5)$. Write $L(A)=c$ if
$ lim_(n → ∞) frac(r_(A)(n), log n) = c ∈ ℝ. $
The logarithm is natural and the limit runs through all integers $n≥2$. We cannot discard an infinite set of exceptions, even one of density zero.

Erdős asked whether a nonzero limit could occur #bib(1), and later asked specifically for $c=1$ #bib(2). Fang proved that every prescribed $c>0$ occurs #bib(3).

Adding or deleting one integer changes $r_(A)(n)$ by at most two. Finitely many changes therefore preserve $L(A)$. Which infinite sets of positions allow the same freedom?

We call the allowed positions a *mask* $S ⊆ ℕ$ and write $s(n)=|S ∩ [0,n]|$, counting both endpoints.

*Theorem 1 (sharp stability).* The following conditions on $S$ are equivalent.

#enum(numbering: "(i)", spacing: 4pt,
  [$s(n)=o(log n)$.],
  [For every $A,B$ agreeing off $S$ and every finite $c$, if $L(A)=c$ then $L(B)=c$.],
  [For every $A$ with $L(A)=0$, one has $L(A ∪ S)=0$.],
)

Take the powers of two, $S={2^j : j≥0}$. Binary expansion gives $r_(S)(n)≤2$, so adjoining $S$ to the empty set preserves the limit zero. Yet $s(n)$ grows like $log_2 n$. Thus (i) fails, and so does (iii): adjoining $S$ to some other set of limit zero destroys that limit. In contrast, only $O(sqrt(log n))$ positions of the form $2^(j^2)$ lie below $n$, so changes there always preserve the limit.

= Counting the affected pairs

*Lemma 2.* If $A$ and $B$ agree off $S$, then
$ |r_(A)(n)-r_(B)(n)| ≤ 2s(n)-r_(S)(n). $
Equality holds for $A=ℕ$ and $B=ℕ ∖ S$ at every $n$.

_Proof._ A pair $(x,n-x)$ can change its contribution only if $x∈S$ or $n-x∈S$. Each condition holds for $s(n)$ choices of $x∈[0,n]$. Subtract the $r_(S)(n)$ pairs counted twice to get the bound, including the diagonal. Removing $S$ from $ℕ$ loses every pair satisfying either condition.#square

Dividing by $log n$ proves (i) $⇒$ (ii), and (ii) $⇒$ (iii) follows by taking $B=A ∪ S$. Fang's repair estimates #bib(4) also count changed pairs. Epoch's finite incidence identity #bib(5), applied to one target and the full prefix, gives the equality case.

But $r_(ℕ)(n)=n+1$, so the equality case gives no finite limit. To disprove (iii) we must start with a set of limit zero.

= Reflecting large prefixes

Assume (iii). Taking $A=∅$ gives $L(S)=0$. If (i) fails, there is an $ε>0$ and there are arbitrarily large $q$ such that
$ s(q) ≥ ε log q. $ <large>
We seek a set $R$ of limit zero that supplies a partner for every $x∈S ∩ [0,q]$ at the same sum $2q$. For each chosen $q$ this forces us to include the reflection
$ B(q) = {2q-x : x∈S, x≤q} ⊆ [q,2q]. $
For example, take $q=10$ and $S ∩ [0,q]={1,4,8}$:

#align(center, table(
  columns: (auto, auto, auto, auto), align: (left, center, center, center),
  stroke: none, inset: (x: 5.5pt, y: 2.4pt),
  table.hline(stroke: rule),
  [Point of $S$], [1], [4], [8],
  [Reflected partner], [19], [16], [12],
  table.hline(stroke: rule),
  [Sum], [20], [20], [20],
))

Distinct first coordinates give distinct pairs even if the two sets overlap. If $q∈S$, we count $(q,q)$ once. Thus whenever $R$ contains $B(q)$,
$ r_(R ∪ S)(2q) ≥ s(q). $
Now reflect both coordinates of a pair in $B(q)^2$ back into $S$. Its sum changes from $n$ to $4q-n$. This map is injective, so
$ r_(B(q))(n) ≤ r_(S)(4q-n) quad (n≤4q), $
and the left side vanishes for $n>4q$.

The reflected sum $4q-n$ may stay small even as $n$ grows. We therefore use a bound uniform in that sum:
$ M(q) := max_(0≤m≤4q) r_(S)(m) = o(log q). $
Given $δ>0$, choose $m_0≥2$ so that $r_(S)(m)≤δ log m$ for $m≥m_0$. For $q≥4$ and $m_0≤m≤4q$, this is at most $2δ log q$. The finitely many smaller values are bounded by a constant independent of $q$. Divide by $log q$ and let $δ$ decrease to zero.

To keep the contribution of earlier blocks small, start with $q_0=4$ and choose $q_k>q_(k-1)$ for $k≥1$ so that $s(q_k)≥ε log q_k$ and
$ 2(2q_(k-1)+1) ≤ (log q_k)/k, quad M(q_k) ≤ (log q_k)/k. $
Both bounds hold eventually, so we can take $q_k$ from the arbitrarily large choices above. Put $R=⋃_(k≥0) B(q_k)$.

For $q_k≤n<q_(k+1)$ no later block contributes. If a pair uses an earlier block, one coordinate is at most $2q_(k-1)$. Either coordinate determines the other, giving at most $2(2q_(k-1)+1)$ such pairs. At most $M(q_k)$ pairs lie wholly in the current block. Hence
$ 0 ≤ frac(r_(R)(n), log n) ≤ frac(2 log q_k, k log n) ≤ 2/k. $
Thus $L(R)=0$, whereas at the sums $2q_k$ we have
$ frac(r_(R ∪ S)(2q_k), log(2q_k)) ≥ frac(ε log q_k, log(2q_k)) ≥ ε/2. $
This contradicts (iii) and proves Theorem 1.#square

= Prescribing infinitely many words

*Theorem 3.* Each nonnegative real $c$ occurs as $L(A)$ for continuum many sets $A$ omitting zero. No other finite limits occur. One can prescribe an arbitrary binary word of length $k+1$ starting at
$ b_k = 2^((k+1)^3), quad k=0,1,2,…, $
with one such $A$ realizing all the words at once.

_Proof._ The quotients are nonnegative for $n≥2$. Take $D=∅$ for limit zero and use Fang's theorem #bib(3) for $c>0$. We may delete zero from $D$ by Theorem 1. For any mask $S$ satisfying (i) and any pattern $P⊆ℕ$, put
$ A=(D ∖ S) ∪ (P ∩ S). $
Then $L(A)=c$ by (ii), and $A$ agrees with $P$ on $S$, even at zero if $0∈S$.

For the words, let $S$ be the union of the integer intervals $[b_k,b_k+k]$. The first three are $[2,2]$, $[256,257]$ and $[2^27,2^27+2]$. They avoid zero and never overlap: $k<b_k$ and $2 b_k≤b_(k+1)$. For $b_k≤n<b_(k+1)$,
$ s(n) ≤ sum_(i=0)^k (i+1) ≤ (k+1)^2, $
whereas $log n≥(k+1)^3 log 2$. Thus (i) holds. Put a position in $P$ exactly when the corresponding bit is one.

To encode $T⊆ℕ$, fill word $k$ with ones if $k∈T$ and zeros otherwise. Its first bit recovers membership: $k∈T$ if and only if $b_k∈A$. This gives continuum many distinct $A$, the most possible for subsets of $ℕ$.#square

= Why the logarithm appears

For the positive limits in Theorem 3 we outline the Lean proof of Fang's theorem. The count $r_(A)$ is the convolution of the indicator of $A$ with itself. Replace that indicator by the weight
$ w(x)=sqrt((c log(x+2))/(π x)), quad w(0)=0. $
Here the formula for $w(x)$ applies for $x>0$. Write $(f∗g)(n)=sum_(x=0)^n f(x)g(n-x)$. Away from the ends both logarithms are asymptotic to $log n$. We expect $(w∗w)(n) ∼ c log n$ because, after division by $c log n$, the sum resembles a Riemann sum for
$ 1/π integral_0^1 (dif t)/sqrt(t(1-t)) = 1. $
The singularities at both ends require a separate estimate.

*Discrete normalization.* Put $u_k=binom(2k,k)/4^k$. Its self-convolution is identically one: squaring the generating series $(1-z)^(-1/2)$ gives $(1-z)^(-1)$. The Lean proof uses the coefficient recurrence directly. Wallis bounds give, for $k≥1$,
$ 1/sqrt(π(k+1/2)) ≤ u_k ≤ 1/sqrt(π k). $
On $d n≤k≤(1-d)n$, with $0<d<1/2$, the logarithmic factor in $frac(w(k)w(n-k),c)$ is at least $log(d n)$. In the convolution of the $u_k$, each discarded end has mass at most
$ 1/sqrt(π n) + 2/π sqrt(d/(1-d)), $
by summing $1/sqrt(k)$ and separating $k=0$. Hence the lower limit of $frac((w∗w)(n),c log n)$ is at least $1-4/π sqrt(d/(1-d))$. Let $d$ decrease to zero.

For the reverse inequality, fix $K≥1$. If both indices are at least $K$, the factors $1/sqrt(π k)$ and $1/sqrt(π(n-k))$ together cost at most $1+1/(2K)$ times the corresponding product of the $u$'s. At the ends, use $k(n-k)≥n-1$ for $1≤k<n$. These indices contribute at most $frac(2K, π sqrt(n-1))$ before restoring the common upper factor $log(n+2)$. First send $n$ and then $K$ to infinity. This proves the claimed asymptotic.

The first few weights may exceed one, so we cannot simply use them as probabilities. And even a correct expectation at each $n$ would not give us one set $A$ with small errors at every sufficiently large $n$.

= A finite digit that serves many targets

We group eligible positions by digit labels and sample each group together. This lets many sums impose the same condition on the sample.

Fix $0<δ<1/2$. For all sufficiently large radices $q$, suppose we are given at most $(log q)^5$ test sets in $[0,q)$. We must choose *one* set of digits $D⊆[0,q)$ and a label $τ(x)$ on each digit. The constant $C=C(δ)$ and the threshold for $q$ must work regardless of the tests supplied.

*What a table records.* For each target digit $v$, count pairs $x,y∈D$ in cells indexed by the two labels and a carry $e∈{0,1}$:
$ x+y=v+e q, quad τ(x)=a, quad τ(y)=b. $
In base ten, $(1,2)$ and $(6,7)$ both give a final digit of three, but only the second sum carries a one. A count modulo ten misses the carry.

Put $μ=frac(|D|^2,q)$, the mean of the cyclic counts. The finite input in `Fang/Factory.lean` requires:

- $1≤μ≤C$. Each target's total differs from $μ$ by at most $δ μ$.
- As the target varies, at most $q^δ$ distinct tables occur. Each cell contains at most $2^96$ pairs. In each table, at most $δ μ$ pairs belong to cells containing more than one pair.
- Fixing the incoming carry, the target digit and the two labels determines the outgoing carry whenever the cell occurs.

For the last point, keep one bit saying whether $2x<q$. Two numbers in the same half differ by less than $q/2$. With both halves fixed, the sums differ by less than $q$, so two sums congruent modulo $q$ must coincide. Any refinement of the labels keeps this information.

*What the tests control.* Let $N(P,E;v)$ count pairs from $P×E$ with sum $v$ modulo $q$. Write $D_a$ for the digits of label $a$ and
$ H(q)=ceil(exp((log q)/(log log q)^2)). $
For each supplied $P$, each $v$ and each $a$, we need
$ N(P,D;v) ≤ C(log q)^3 (1+frac(|P|,sqrt(q))), $
$ N(P,D_a;v) ≤ 20(log log q)^2 + frac(20|P|,sqrt(q) H(q)). $
When $P$ comes from an earlier stage, the first bound counts all such pairs. The second limits how many can share one label, and thus how many can depend on one random choice.

*Building the digit.* A block in `Oracle/Construction.lean` uses sixteen finite planes. Consider one of them, over a field of odd prime order $p$. Two points on the parabola $y=x^2$ sum to $(s,t)$ precisely when their first coordinates are $x$ and $s-x$ with
$ x^2+(s-x)^2=t. $
Since $(2x-s)^2=2t-s^2$, there are zero, one or two choices for $x$ according as the right side is a nonsquare, zero or a nonzero square. A single parabola thus misses some sums altogether. By combining several slopes and correcting the exceptional classes, we obtain nearly the same count for each sum. With $m_i$ classes the bounds on plane $i$ are
$ m_i ± (8 sqrt(m_i log m_i)+6). $
As the $m_i$ grow, the relative error tends to zero even in the product of all sixteen bounds. A coloring separates symmetric pairs, and translations depending on earlier coordinates spread the test weights. These steps draw on the finite constructions in #bib(3, 6, 7, 8).

Two vector digits and one class digit per plane give 48 places. A filler with $f$ possible values at each place reduces the relative loss from carries. The period is
$ Q=(p f)^32 product_(i=1)^16 (m_i f). $
Repeat this block up to $q$ and cut off the last copy; $q$ need not be a multiple of the period. If $K=floor(q/Q)$ and $A,B$ are the products of the lower and upper plane bounds, the cyclic counts lie between
$ (K-1)(f-1)^48 A quad "and" quad (K+2)(f+1)^48 B. $
Choosing $f$ large and then taking $K$ sufficiently large makes the boundary losses small. The proof also bounds the mass lost to label collisions inside complete blocks.

To describe $q$ targets by at most $q^δ$ tables, we record the branching choices on the sixteen planes and comparisons with two cutoffs: the end of the last copy and the midpoint of the digit range. Targets with the same record give the same lists of label pairs for each carry. A hash function splits the label classes further, preserving the half-digit bit and the bound on the number of tables. At most $2^49 · 6^16≤2^96$ pairs are incident to one label, which bounds each cell. `Oracle/Transfer.lean` verifies these estimates.

= From tables to one set

*Sampling.* Following Fang #bib(3), partition the tail into stages $I_j=[X_j,X_(j+1))$ with $X_(j+1)/X_j→∞$. Within a stage, read the low digits in columns of length $Q_j$. A position must first pass the digit restrictions. If the eligible fraction in a column is $ρ_j$, the sampling probability at a column starting at $z$ is $w(z)/ρ_j$. The schedule makes this at most one. Dividing by $ρ_j$ compensates for thinning: the expected number of selected positions in that column is $Q_j w(z)$.

A _key_ consists of the stage, the column and the encoded label of the low digits. One coin toss decides membership for all eligible positions with that key. Tosses for distinct keys are independent. For a fixed sum, draw an edge between the keys of each possible pair. Pairs sharing a key need not be independent, but different sums can give identical edge counts.

*Nearby stages.* For a stage paired with itself or its predecessor, align the two digit strings. At a shared restricted place one uses the nearly constant cyclic counts; an unrestricted side gives exact flatness. The carry rule lets the tables compose without guessing an extra bit at each place. The number of distinct tests for unequal columns depends on the table records and the high column sum, not on all possible low digits. Equal-column terms are bounded separately.

For depth $d$ there are at most $16d$ common restricted places. A multiplicity of $2^96$ at one place thus costs at most $2^(1536d)$ in a product cell. Fang's #link("https://github.com/F1Justin/MathLab/releases/tag/erdos-66-limit-v1.0.0")[Lean release] uses $2^16$ and $2^(256d)$ respectively. We compensate by tightening the precision from $exp(-2^(512d))/4$ to $exp(-2^(3072d))/4$. The truncation order remains $2^20 d$ (`Fang/Quality.lean`, `Fang/DigitsConstants.lean`). Depth grows slowly enough that the finite estimates apply before it increases again.

*Far apart.* For $[0,X_j)$ paired with $I_(j+1)$, projecting earlier digit restrictions gives the test sets of Section 6. The bounds control total edge weight and weight at one key. The endpoints of a maximal matching meet every edge. Hence many distinct edges force either a large matching or a vertex with many neighbors. The former requires many independent successes, the latter many selected neighbors of one key. We treat repeated edges and the smallest positions separately. Here the failure probability is small enough to sum over all targets individually.

*Simultaneous control.* At stage $j$ we allow an error of $η log X_(j+1)$. For every target we require three bounds:

+ For $I_(j+1)$ paired with itself, the actual count differs from the model convolution by at most the tolerance.
+ The same holds for $I_j$ paired with $I_(j+1)$.
+ The actual count for $[0,X_j)$ paired with $I_(j+1)$ is at most the tolerance.

In each comparison we restrict the two summands to the indicated intervals. The estimates for nearby and distant stages apply to the same random sample (`Fang/ExperimentLimit.lean`). For every $η>0$ there is $J(η)$ such that for every $j≥J(η)$ and every finite horizon $N>j$,
$ Pr_N ("any failure at stage " j) ≤ 1/4 · 2^(-j). $
Since $J(η)$ is independent of $N$, we can let the tolerances decrease to zero on the same schedule at every horizon, passing to $1/m$ only after its threshold. The failure bounds sum to at most $1/2$. Thus at each horizon some sample meets all the requirements, without any assumption of independence between stages.

*Passing to infinity.* Samples for different horizons need not agree. Each stage condition depends only on membership below $X_(j+2)$ and hence defines a closed subset of the compact space ${0,1}^ℕ$. Any finite collection has a common point: take a successful sample at a horizon beyond all those stages. Compactness gives a single set satisfying every condition.

Finally choose $j$ with $X_(j+2)≤n<X_(j+3)$. For large $j$, two summands below $X_(j+1)$ cannot reach $n$. Group pairs by the stage of the larger summand: it lies in $I_(j+1)$ or $I_(j+2)$. Thus exactly two consecutive stage estimates suffice, doubling the cross terms to count both orders. In each far term the older interval has length $o(n)$, so its ideal mass is $o(log n)$ by the endpoint estimate of Section 5. The remaining errors are also $o(log n)$, since both tolerances tend to zero. This proves $r_(A)(n)=(w∗w)(n)+o(log n)$ along the full sequence, and hence $L(A)=c$.

= Provenance and scope

Fang's prescribed-limit theorem and formalization #bib(3) precede this work. Published Epoch proofs give $1/4$ and $1$ in the same ordered convention #bib(9). We replace Fang's finite-digit construction and adapt his sampling argument and his estimates for nearby and distant stages. The proof of Theorem 1 is elementary and uses no existence theorem. We make no priority claim for the problem or the stability criterion.

Carlos Trujillo directed this project. AI agents contributed to the mathematical arguments, Lean code, literature checks, exposition and review. Lean checks the formal statements, not this prose, the attribution or historical novelty. No independent human peer review is claimed.

#heading(numbering: none)[References]
#block[
  #set text(size: 9.2pt)
  #set par(justify: false, leading: 0.44em)
  #set enum(numbering: "[1]", spacing: 4pt)
  + P. Erdős. #link("https://users.renyi.hu/~p_erdos/1956-17.pdf")[Problems and results in additive number theory]. _Colloque sur la théorie des nombres_, Bruxelles, 1955 (1956), 127–137, p. 131.
  + P. Erdős. #link("https://users.renyi.hu/~p_erdos/1980-03.pdf#page=10")[A survey of problems in combinatorial number theory]. _Ann. Discrete Math._ *6* (1980), 89–115, p. 98, (4).
  + C. Fang (MathLab). #link("https://doi.org/10.5281/zenodo.25121854")[Prescribed logarithmic limits for additive representations in Erdős problem 66]. 2026, Thm. 1, Prop. 4, §§5–7. #link("https://palomar-registry.org/entry?id=PALOMAR-2026-12-14-000045&version=1")[Palomar 000045, v1].
  + C. Fang. #link("https://hexagonmath.org/2612.01081v1")[Prescribed logarithmic counts for sums of two integers]. Hexagon 2612.01081v1 (2026), §8.
  + Epoch AI. #link("https://github.com/epoch-research/LeanOpenProblems-results/blob/75414cedbdb671746455ce7c523c62e7677451d3/runs/erdos-gpt-6-astra-1000usd-t4aijzkukl7718bm/Erdos66.erdos_66/Submission/UnrestrictedRepairIncidenceExplore.lean#L23")[Incidence identity for unrestricted repair]. _LeanOpenProblems-results_, 75414ced, 2026.
  + J. Cilleruelo, I. Z. Ruzsa and C. Vinuesa. #link("https://arxiv.org/abs/0909.5024")[Generalized Sidon sets]. _Adv. Math._ *225* (2010), 2786–2807.
  + R. Shi and Y. Dong. #link("https://arxiv.org/abs/2607.20752")[An improved upper bound for colorings without symmetrically colored $k$-term arithmetic progressions]. arXiv:2607.20752 (2026), §§3–4.
  + A. Astronage. #link("https://hexagonmath.org/2612.00888v1")[A thin asymptotic basis with sublogarithmic representation function]. Hexagon 2612.00888v1 (2026).
  + Epoch AI. _LeanOpenProblems-results_, Erdős 66, 2026. #link("https://github.com/epoch-research/LeanOpenProblems-results/blob/bc034f995df7176a1a44199f665f936b18ea0d17/runs/bloom68-gpt62astra-swarm32/b68p-sw32-e66-b26qqi7ycqx1rjck/Erdos66.erdos_66/Submission/prover-9/Spec.lean")[GPT-6.2 Astra swarm, prover 9] and #link("https://github.com/epoch-research/LeanOpenProblems-results/blob/c8a4bc90c56fd3f2ba82e3d8ad41a67313ae0029/runs/erdos-gpt-6.3-astra_max-01a269b4-94cd-723a-b0c3-a95c32da48f7/Erdos66.erdos_66/Submission/Spec.lean")[GPT-6.3 Astra], `Spec.lean`.
]

// The supplement contains the other proof modules as well as these four complete listings.
#pdf.attach("/erdos-66-lean.zip", read("/.lake/paper/erdos-66-lean.zip", encoding: none),
  mime-type: "application/zip", relationship: "supplement",
  description: "Complete Lean project, attribution, build inputs and Typst paper sources")
#set page(columns: 1, margin: (x: 15mm, top: 18mm, bottom: 16mm),
  header: running([Appendix · Lean 4 source]))
#set par(justify: false)
#set heading(numbering: none)
#heading[Appendix · Reading and reproducing the Lean proof] <appendix>

#columns(2)[
  *Reading the statements.* `Set.ncard` counts a finite set. Every pair counted here has both coordinates between $0$ and $n$. `Tendsto … atTop (nhds c)` means convergence to $c$ through all natural targets. The cast `: ℝ` occurs before division. Lean puts the first two ratios equal to zero; they do not affect a limit.

  *What is printed.* The following four files are complete. A lists the statements. Its eight `sorry` terms are the deliberate holes for Comparator. B gives the proof of every one, C proves the counting bound, and D proves necessity. Gray numbers refer to lines in the source files.
  #colbreak()
  *What is attached.* Extract `erdos-66-lean.zip` for the whole development, including the digit construction, licensed Fang sources, build manifest and paper. Readers without a PDF attachment viewer can use #link(repo)[github.com/cetagostini/erdos-66-lean].

  *Reproduction.* With Lean 4.37.1, run `lake exe cache get` and `lake build` in the extracted directory. On Linux with Bubblewrap, make NanoDa visible and compare:
  #block(above: 3pt, below: 3pt)[
    #text(size: 9pt)[`export PATH="$(lean --print-prefix)/bin:$PATH"`\
      `lake comparator --config comparator.json`]
  ]
  Allowed axioms: `propext`, `Classical.choice`, `Quot.sound`.
]
#v(6pt)
#text(size: 9pt, fill: gray)[Supplement SHA-256 #h(4pt) #raw(sys.inputs.at("source-digest"))]
#v(9pt)

// A boundary is the start of a line, not a copied range. Each line is printed exactly once.
#let listing(path, parts) = {
  let lines = read("/" + path).trim("\n", at: end).split("\n")
  let first = 0
  for (i, part) in parts.enumerate() {
    if path != "Challenge.lean" or i > 0 { pagebreak() }
    let stop = if i + 1 == parts.len() { lines.len() } else {
      let marker = parts.at(i + 1).start
      lines.position(l => l.starts-with(marker))
    }
    assert(stop != none and stop > first, message: "Invalid listing boundary in " + path)
    block(width: 100%, below: 7pt, stroke: (bottom: rule), inset: (bottom: 4pt))[
      #text(fill: ink, weight: "bold", size: 12.2pt, part.title)
      #h(1fr) #text(fill: gray, size: 10.1pt, raw(path))
    ]
    if "intro" in part {
      block(below: 9pt, part.intro)
    }
    let comment = false
    for (j, l) in lines.slice(first, stop).enumerate(start: first + 1) {
      let s = l.trim()
      if s.starts-with("/-") { comment = true }
      let color = if comment or s.starts-with("--") { rgb("455e57") }
        else if l.starts-with(regex("^(private |noncomputable )?(theorem |def |namespace |end |module|public import )")) { ink }
        else { rgb("171b20") }
      block(width: 100%, height: if l == "" { part.step * 0.62 } else { part.step }, spacing: 0pt)[
        #box(width: 18pt, align(right, text(7.2pt, fill: rgb("737d82"), str(j))))#h(7pt)#box(text(9.7pt, fill: color, raw(l, lang: "lean", theme: none)))
      ]
      if s.ends-with("-/") { comment = false }
    }
    first = stop
  }
  assert(first == lines.len())
}

#listing("Challenge.lean", (
  (title: [A.1  Counting and convergence], step: 11pt),
  (title: [A.2  The eight claims], start: "/-- A mask preserves", step: 11.6pt, intro: [
    #columns(2)[
      *Theorem 1 and Lemma 2.* `AgreeOff` fixes only the complement of the mask. The equivalences below place the universal quantifiers on the left of the double arrow. In particular, `zero_test` does not assume the size condition.
      #colbreak()
      *Theorem 3.* `prescribe` can include zero. In contrast, `words` and `continuum` keep zero out. The arrow $↪$ denotes an injection. The last line of its specification gives a left inverse by reading one bit per word.
    ]
  ]),
))
#listing("Solution.lean", (
  (title: [B.1  Identifying the two counts], step: 11pt, intro: [
    The concrete definitions match A.1. The proof library uses an indicator sum over the antidiagonal $a+b=n$. The first identity converts it to the count of pairs. The second converts a sum of indicators to the size of the occupied prefix.
  ]),
  (title: [B.2  Proofs of the eight claims], start: "/-- A mask preserves", step: 11pt, intro: [
    `simpa only` transports the library theorems across the counting identities. The necessity used by `zero_test` appears in D. The existence result uses `Erdos66.lean` and `Erdos66/PrescribedLimit.lean` in the supplement.
  ]),
))
#listing("Erdos66/SparseChanges.lean", (
  (title: [C.1  Counting by the first coordinate], step: 11.6pt, intro: [
    `Finset.range (n + 1)` enumerates $0,…,n$. For each possible first coordinate $x$ we test the unique partner $n-x$. This also explains why ordinary natural-number subtraction is sufficient in these formulas.
  ]),
  (title: [C.2  Exact gain and maximum loss], start: "private theorem sumRep_univ_sub", step: 10.6pt, intro: [
    Reflection permutes the prefix. This makes the two single-coordinate contributions equal. The indicator product corrects for the pairs counted twice.
  ]),
  (title: [C.3  Passing to limits], start: "private theorem real_log_nat_nonneg", step: 11.4pt, intro: [
    For a normalized difference one may test against the full set. The next file treats the stronger question: what if the hypothesis only concerns sets that actually have a finite limit?
  ]),
))
#listing("Erdos66/SparsePreservation.lean", (
  (title: [D.1  Reflected pairs and the spike], step: 9.95pt),
  (title: [D.2  Small sums and separation of the blocks], start: "/-- Control even small", step: 9.45pt),
  (title: [D.3  The zero-limit counterexample and the converse], start: "  have step (k m", step: 10pt),
))
#context {
  let body = counter(page).at(<appendix>).first() - 1
  assert(body <= 7, message: "The main text exceeds seven pages.")
  assert(counter(page).final().first() - body <= 10, message: "The appendix exceeds ten pages.")
}

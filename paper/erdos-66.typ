#import "figures.typ" as plots
#let title = [Sharp stability of logarithmic representation limits]
#let disclosure = [AI-generated mathematics and exposition; formal proofs checked in Lean 4.]
#let lead = "Carlos Trujillo"
#let repo = "https://github.com/cetagostini/erdos-66-lean"
#let ink = plots.ink
#let gray = rgb("505b61")
#let rule = 0.45pt + rgb("9eabb0")
#let bib(..ns) = text(fill: ink, "[" + ns.pos().map(str).join(", ") + "]")
#let square = box(inset: (left: 3pt), $□$)
#let running(right) = context {
  set text(size: 8.6pt, fill: gray)
  if counter(page).get().first() > 1 {
    [Erdős Problem 66 #h(1fr) #right]
    v(3pt)
    line(length: 100%, stroke: rule)
  }
}
#set document(title: title, description: disclosure,
  keywords: ("Erdős Problem 66", "additive number theory", "Lean 4"))
#set page(paper: "a4", columns: 2, margin: (x: 17mm, top: 20mm, bottom: 18mm),
  header: running(title), footer: align(center, text(9pt, context counter(page).display())))
#set columns(gutter: 19pt)
#set text(font: "Libertinus Serif", size: 10.6pt, lang: "en")
#set par(justify: true, leading: 0.55em, spacing: 0.63em)
#set heading(numbering: "1.1.")
#show heading: set text(font: "Libertinus Serif", fill: ink, size: 13.5pt, weight: "bold")
#show heading: set block(above: 13pt, below: 6pt, sticky: true)
#show heading.where(level: 2): set text(size: 11.5pt)
#show heading.where(level: 2): set block(above: 10pt, below: 5pt)
#set figure(kind: image, gap: 5pt)
#set figure.caption(separator: [. ])
#show figure: set block(above: 9pt, below: 10pt)
#show figure.caption: set text(size: 9.3pt, fill: ink)
#show figure.caption: set par(justify: false, leading: 0.46em)
#show math.equation.where(block: true): set block(above: 6pt, below: 6pt)
#show link: set text(fill: ink)
#show raw: set text(font: ("DejaVu Sans Mono", "New Computer Modern Math", "Libertinus Serif"))

#place(top + center, float: true, scope: "parent", clearance: 12pt)[
  #align(center)[
    #text(size: 20pt, weight: "bold")[#title]
    #v(3pt)
    #text(size: 12.2pt, style: "italic")[Erdős Problem 66 and a formalization in Lean 4]
    #v(4pt)
    #text(size: 10.6pt, fill: ink)[#disclosure]
    #v(2pt)
    #text(size: 10pt)[_Project lead and internal reviewer:_ #lead #h(7pt) · #h(7pt) 26 December 2026]
  ]
  #v(6pt)
  #block(inset: (x: 13pt))[
    #set align(left)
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

= Introduction

Where can we change membership in a set $A$ without disturbing the limit of $r_(A)(n) \/ log n$? Proposition 1 gives the exact criterion. Arbitrary changes on $S$ preserve every finite limit if and only if $|S ∩ [0,n]|=o(log n)$.

Changing membership at $a$ affects at most two ordered pairs with sum $n$: $(a,n-a)$ and $(n-a,a)$. This explains why the size condition suffices. For the converse we arrange for many changed positions to acquire partners at the same sum, infinitely often.

Erdős asked whether a nonzero limit could occur #bib(1), and later asked for $1$ #bib(2). Chengyi Fang proved that every $c>0$ occurs #bib(3). The stability proof here does not use his existence theorem. Combining the two results gives continuum many sets for each positive limit. Our Lean proof of existence replaces Fang's finite-digit construction and adapts his sampling argument and estimates for nearby and distant stages.

== Methodology and provenance

AI agents developed the stability and coding arguments and the alternative digit construction. They searched the literature, drafted the exposition and references, and wrote the Typst code for the figures.

In Antigravity, Gemini Helium surveyed possible approaches. Gemini 4 Neon coordinated the work, ran experiments and wrote Lean proofs. Gemini 4 Carbon and Claude Opus 5.5 reviewed the arguments.

In Oh My Pi, Claude Opus 5.5 and Claude Opus 5.6 worked on the choice of parameters at successive stages. GPT-6.3 Astra, GPT-6.2 Sol, GPT-6.1 Terra and Claude Opus 5.5 integrated the proofs and ran verification checks.

#lead directed the project and reviewed the manuscript internally. We claim neither a full human check of the arguments and citations nor independent human peer review. Lean, con-ron and NanoDa checked the proofs of the eight statements in #ref(<checked-claims>, supplement: [§]). These checks do not verify the written argument or establish novelty. The #link(repo)[repository] and attached archive give the proofs, model roles and verification procedure.

= Problem

Let $ℕ={0,1,2,…}$. For $A ⊆ ℕ$ put
$ r_(A)(n) = |{(a,b) ∈ A^2 : a+b=n}|. $
For example, $A={2,5,8}$ gives $r_(A)(10)=3$: the two orders of $2+8$ and the single pair $(5,5)$. Write $L(A)=c$ if
$ lim_(n → ∞) frac(r_(A)(n), log n) = c ∈ ℝ. $
The logarithm is natural and the limit runs through all integers $n≥2$. We cannot discard an infinite set of exceptions, even one of density zero.

Call the set $S ⊆ ℕ$ of allowed positions a _mask_. Write $s(n)=|S ∩ [0,n]|$, counting both endpoints. Outside the mask, membership must stay fixed.

= Proposition

*Proposition 1 (sharp stability).* The following conditions on $S$ are equivalent.

#enum(numbering: "(i)", spacing: 4pt,
  [$s(n)=o(log n)$.],
  [For every $A,B$ agreeing off $S$ and every finite $c$, if $L(A)=c$ then $L(B)=c$.],
  [For every $A$ with $L(A)=0$, one has $L(A ∪ S)=0$.],
)

Compare the masks ${2^j : j≥0}$ and ${2^(j^2) : j≥0}$. For $m=floor(log_2 n)$ their respective counts are $m+1$ and $floor(sqrt(m))+1$. Only the second is $o(log n)$.

#figure(
  plots.prefixes(),
  alt: "The normalized count for powers of two approaches one over log two. For powers with square exponents it drops towards zero, with a small jump at each square.",
  caption: [The two ratios at $n=2^m$. The dashed line is the nonzero limit for the powers of two.],
) <prefixes>

For the powers of two, binary expansion gives $r_(S)(n)≤2$, yet $s(n) \/ log n → 1 \/ log 2$. Thus adjoining $S$ preserves the limit zero for the empty set but, by Proposition 1, fails for some other set of limit zero.

== Counting the affected pairs

*Lemma 2.* If $A$ and $B$ agree off $S$, then
$ |r_(A)(n)-r_(B)(n)| ≤ 2s(n)-r_(S)(n). $
Equality holds for $A=ℕ$ and $B=ℕ ∖ S$ at every $n$.

_Proof._ A pair $(x,n-x)$ can change its contribution only if $x∈S$ or $n-x∈S$. Each condition holds for $s(n)$ choices of $x∈[0,n]$. Subtract the $r_(S)(n)$ pairs counted twice. Removing $S$ from $ℕ$ loses precisely the pairs we counted.#square

Dividing by $log n$ proves (i) $⇒$ (ii), and (ii) $⇒$ (iii) follows by taking $B=A ∪ S$. Fang's repair estimates #bib(4) also count changed pairs. Epoch's finite incidence identity #bib(5), applied to one target and the full prefix, gives the equality case.

But $r_(ℕ)(n)=n+1$, so the equality case gives no finite limit. To disprove (iii) we must start with a set of limit zero.

== The converse by reflection

Assume (iii). Taking $A=∅$ gives $L(S)=0$. If (i) fails, there is an $ε>0$ and there are arbitrarily large $q$ such that
$ s(q) ≥ ε log q. $ <large>
We seek a set $R$ of limit zero that supplies a partner for every $x∈S ∩ [0,q]$ at the same sum $2q$. For each chosen $q$ this forces us to include the reflection
$ B(q) = {2q-x : x∈S, x≤q} ⊆ [q,2q]. $
For example, take $q=10$ and $S ∩ [0,q]={1,4,8}$. The partners are $19,16,12$, respectively.

#figure(
  plots.reflection(),
  alt: "Three arcs symmetric about 10 join 1 to 19, 4 to 16, and 8 to 12.",
  caption: [Each arc joins two integers with sum 20. Counting only the pairs that begin on the left already gives three representations.],
) <mirror>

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
This contradicts (iii) and proves Proposition 1.#square

== Prescribing infinitely many words

*Corollary 3.* Each nonnegative real $c$ occurs as $L(A)$ for continuum many sets $A$ omitting zero. No other finite limits occur. One can prescribe an arbitrary binary word of length $k+1$ starting at
$ b_k = 2^((k+1)^3), quad k=0,1,2,…, $
with one such $A$ realizing all the words at once.

_Proof._ The quotients are nonnegative for $n≥2$. Take $D=∅$ for limit zero and use Fang's theorem #bib(3) for $c>0$. We may delete zero from $D$ by Proposition 1. For any mask $S$ satisfying (i) and any pattern $P⊆ℕ$, put
$ A=(D ∖ S) ∪ (P ∩ S). $
Then $L(A)=c$ by (ii), and $A$ agrees with $P$ on $S$, even at zero if $0∈S$.

For the words, let $S$ be the union of the integer intervals $[b_k,b_k+k]$. The first three are $[2,2]$, $[256,257]$ and $[2^27,2^27+2]$. They avoid zero and never overlap: $k<b_k$ and $2 b_k≤b_(k+1)$. For $b_k≤n<b_(k+1)$,
$ s(n) ≤ sum_(i=0)^k (i+1) ≤ (k+1)^2, $
whereas $log n≥(k+1)^3 log 2$. Thus (i) holds. Put a position in $P$ exactly when the corresponding bit is one.

To encode $T⊆ℕ$, fill word $k$ with ones if $k∈T$ and zeros otherwise. Its first bit recovers membership: $k∈T$ if and only if $b_k∈A$. This gives continuum many distinct $A$, the most possible for subsets of $ℕ$.#square

#pagebreak(weak: true)
== The starting set for a positive limit

Corollary 3 uses just one set with limit $c$. The rest of this section outlines how the Lean proof constructs it for $c>0$. Our construction differs from Fang's in the choice of finite digits.

The count $r_(A)$ is the convolution of the indicator of $A$ with itself. Replace that indicator by the weight
$ w(x)=sqrt((c log(x+2))/(π x)), quad w(0)=0. $
Here the formula for $w(x)$ applies for $x>0$. Write $(f∗g)(n)=sum_(x=0)^n f(x)g(n-x)$. Away from the ends both logarithms are asymptotic to $log n$. We expect $(w∗w)(n) ∼ c log n$ because, after division by $c log n$, the sum resembles a Riemann sum for
$ 1/π integral_0^1 (dif t)/sqrt(t(1-t)) = 1. $
The integrand is unbounded at both ends. Appendix B gives a discrete proof that controls the omitted terms.

The first few weights may exceed one, so we cannot simply use them as probabilities. And even a correct expectation at each $n$ would not give us one set $A$ with small errors at every sufficiently large $n$.

== A digit shared by many sums

We group eligible positions by digit labels and sample each group together. This lets many sums impose the same condition on the sample.

Fix $0<δ<1/2$. For all sufficiently large radices $q$, suppose we are given at most $(log q)^5$ test sets in $[0,q)$. We must choose *one* set of digits $D⊆[0,q)$ and a label $τ(x)$ on each digit. The constant $C=C(δ)$ and the threshold for $q$ must work regardless of the tests supplied.

*What a table records.* For each target digit $v$, count pairs $x,y∈D$ in cells indexed by the two labels and a carry $e∈{0,1}$:
$ x+y=v+e q, quad τ(x)=a, quad τ(y)=b. $
In base ten, $(1,2)$ and $(6,7)$ both give a final digit of three, but only the second sum carries a one. A count modulo ten misses the carry.

#figure(
  plots.carries(),
  alt: "On the ten by ten grid of digits, four circles lie on x plus y equals 3 and six squares on x plus y equals 13. Dashed lines separate the two halves of each digit range.",
  caption: [All pairs of decimal digits giving a final three, with no incoming carry. In each of the four quadrants only one outgoing carry is possible.],
) <carries>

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

*Building the digit.* We use sixteen finite planes to build a block (`Oracle/Construction.lean`). Consider one plane over a field of odd prime order $p$. Two points on the parabola $y=x^2$ sum to $(s,t)$ precisely when their first coordinates are $x$ and $s-x$ with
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

== From tables to one set

*Sampling.* Following Fang #bib(3), partition the tail into stages $I_j=[X_j,X_(j+1))$ with $X_(j+1)/X_j→∞$. Divide each stage into columns of length $Q_j$. The low digits determine which positions are eligible.

#block(breakable: false)[
  Suppose a fraction $ρ_j$ of the positions in the column starting at $z$ are eligible. Select each eligible position with probability $w(z)/ρ_j$. The schedule makes this at most one. Dividing by $ρ_j$ compensates for thinning: the expected number of selected positions in that column is $Q_j w(z)$.
]

A _key_ consists of the stage, the column and the encoded label of the low digits. One coin toss decides membership for all eligible positions with that key. Tosses for distinct keys are independent. For a fixed sum, draw an edge between the keys of each possible pair. Pairs sharing a key need not be independent, but different sums can give identical edge counts.

*Nearby stages.* For a stage paired with itself or its predecessor, align the two digit strings. At a shared restricted place one uses the nearly constant cyclic counts; an unrestricted side gives exact flatness. The carry rule lets the tables compose without guessing an extra bit at each place. The number of distinct tests for unequal columns depends on the table records and the high column sum, not on all possible low digits. Equal-column terms are bounded separately.

For depth $d$ there are at most $16d$ common restricted places. A multiplicity of $2^96$ at one place thus costs at most $2^(1536d)$ in a product cell. Fang's #link("https://github.com/F1Justin/MathLab/releases/tag/erdos-66-limit-v1.0.0")[Lean release] uses $2^16$ and $2^(256d)$ respectively. We compensate by tightening the precision from $exp(-2^(512d))/4$ to $exp(-2^(3072d))/4$. The truncation order remains $2^20 d$ (`Fang/Quality.lean`, `Fang/DigitsConstants.lean`). Depth grows slowly enough that the finite estimates apply before it increases again.

*Far apart.* For $[0,X_j)$ paired with $I_(j+1)$, projecting earlier digit restrictions gives the test sets $P$ above. The bounds control total edge weight and weight at one key. The endpoints of a maximal matching meet every edge. Hence many distinct edges force either a large matching or a vertex with many neighbors. The former requires many independent successes, the latter many selected neighbors of one key. We treat repeated edges and the smallest positions separately. Here the failure probability is small enough to sum over all targets individually.

*Simultaneous control.* At stage $j$ we allow an error of $η log X_(j+1)$. For every target we require three bounds:

+ For $I_(j+1)$ paired with itself, the actual count differs from the model convolution by at most the tolerance.
+ The same holds for $I_j$ paired with $I_(j+1)$.
+ The actual count for $[0,X_j)$ paired with $I_(j+1)$ is at most the tolerance.

In each comparison we restrict the two summands to the indicated intervals. The estimates for nearby and distant stages apply to the same random sample (`Fang/ExperimentLimit.lean`). For every $η>0$ there is $J(η)$ such that for every $j≥J(η)$ and every finite horizon $N>j$,
$ Pr_N ("any failure at stage " j) ≤ 1/4 · 2^(-j). $
Since $J(η)$ is independent of $N$, we can let the tolerances decrease to zero on the same schedule at every horizon, passing to $1/m$ only after its threshold. The failure bounds sum to at most $1/2$. Thus at each horizon some sample meets all the requirements, without any assumption of independence between stages.

*Passing to infinity.* Samples for different horizons need not agree. Each stage condition depends only on membership below $X_(j+2)$ and hence defines a closed subset of the compact space ${0,1}^ℕ$. Any finite collection has a common point: take a successful sample at a horizon beyond all those stages. Compactness gives a single set satisfying every condition.

Finally choose $j$ with $X_(j+2)≤n<X_(j+3)$. For large $j$, two summands below $X_(j+1)$ cannot reach $n$. Group pairs by the stage of the larger summand: it lies in $I_(j+1)$ or $I_(j+2)$. Thus exactly two consecutive stage estimates suffice, doubling the cross terms to count both orders. In each far term the older interval has length $o(n)$, so its model contribution is $o(log n)$ by the endpoint estimate in Appendix B. The remaining errors are also $o(log n)$, since both tolerances tend to zero. This proves $r_(A)(n)=(w∗w)(n)+o(log n)$ along the full sequence, and hence $L(A)=c$.

#pagebreak(weak: true)
= Validation

== An exact count at one sum

The diagonal is easy to count twice by mistake. Take $n=10$ and delete $S={2,5,8,9}$ from $ℕ$. There are eleven ordered pairs before deletion. Four have their first coordinate in $S$ and four have their second coordinate in $S$. The two lists have exactly three pairs in common: $(2,8)$, $(5,5)$ and $(8,2)$.

#figure(
  plots.affected(),
  alt: "Each column lists one ordered pair with sum ten. In columns 1, 2, 5, 8 and 9 at least one entry belongs to the deleted set. The other six columns survive.",
  caption: [Each column is one ordered pair. Shading marks entries in $S$; a cross marks a lost pair. The middle column counts once.],
) <deletion>

We lose $2·4-3=5$ pairs, leaving six. This example attains the bound of Lemma 2. It also shows why the correction term is $r_(S)(n)$ rather than the number of unordered pairs in $S$.

== Formal verification

In `Challenge.lean`, `Set.ncard` counts the pairs. The proof library instead sums products of indicators. For each $x$ in `Finset.range (n + 1)`, the only possible partner is $n-x$. Their product of indicators is one precisely when both belong to $A$. So the two definitions agree, even on the diagonal. `Solution.lean` proves this identity and its counterpart for $s(n)$.

The cast `: ℝ` converts the count to a real number before division. Lean takes the ratios at zero and one to be zero. Neither value affects `Tendsto … atTop (nhds c)`, which requires convergence to $c$ through all natural targets.

== What the kernels checked <checked-claims>

Comparator matches the following eight claims in `Challenge.lean` with the proofs in `Solution.lean`. Each claim uses the same counting convention as @deletion.

#block(above: 9pt, below: 10pt, breakable: false)[
  #set text(size: 9.6pt)
  #set par(justify: false, leading: 0.41em)
  #table(
    columns: (auto, 1fr), stroke: none, inset: (x: 4pt, y: 5pt),
    table.hline(stroke: rule),
    table.header([*Lean name*], [*Mathematical assertion*]),
    table.hline(stroke: rule),
    [`stability`], [Proposition 1, (ii) $⇔$ (i).],
    [`zero_test`], [Proposition 1, (iii) $⇔$ (i).],
    [`sharp_bound`], [Lemma 2, including equality.],
    [`attainable`], [The finite limits are exactly $c≥0$, even with $0∉A$.],
    [`erdos_66`], [A nonzero limit exists. The proof takes #box[$c=1$].],
    [`prescribe`], [All patterns on a sparse mask are possible, even at zero.],
    [`words`], [One set realizes all the words in Corollary 3.],
    [`continuum`], [Reading the first bits recovers the input set.],
    table.hline(stroke: rule),
  )
]

The placement of the quantifiers matters. In `stability`, `AgreeOff` fixes membership only outside $S$. In `zero_test` the hypothesis concerns _every_ set of limit zero. Checking just the empty set would miss the example of the powers of two.

The proofs use `simpa only` to pass between the two counting conventions. The proof of `attainable` draws on `Erdos66/PrescribedLimit.lean`. The proof of `stability` does not need a set with positive limit.

The Lean 4.37.1 kernel accepted the proofs, as did con-ron and NanoDa. The comparison allows three axioms: `propext`, `Classical.choice` and `Quot.sound`.

= Conclusions

At the positions $2^(j^2)$ we may make any changes we like. At the positions $2^j$ we have no such guarantee. Logarithmically many positions can all acquire partners at the same sum. The reflections arrange this infinitely often while contributing too few pairs on their own to affect the limit.

For each $c≥0$ we need only one starting set. Corollary 3 then gives continuum many. In particular, we can require $r_(A)(n) ∼ log n$ and still choose every bit at the positions $b_k$. Appendix A shows how to read them back.

Fang's prescribed-limit theorem and formalization #bib(3) precede this work. Published Epoch proofs give $1/4$ and $1$ in the same ordered convention #bib(9). We make no priority claim for the problem or the stability criterion.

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

#pdf.attach("/erdos-66-lean.zip", read("/.lake/paper/erdos-66-lean.zip", encoding: none),
  mime-type: "application/zip", relationship: "supplement",
  description: "Complete Lean project, attribution, build inputs, Typst paper and figures")
#set page(columns: 1, header: running([Appendix · Worked examples]))
#set heading(numbering: none)
#set par(justify: false)
= Appendix A. Two finite examples <appendix>

== A.1. Where the extra pairs come from

Let $X={1,4,8}$ and $Y={19,16,12}$ as in @mirror. There are $6^2=36$ ordered pairs in $(X ∪ Y)^2$. Of these, 18 stay on one side of the reflection and 18 cross from one side to the other.

#figure(
  plots.sum-profile(),
  alt: "Stacked counts for sums from zero through forty. The tallest bar is six at twenty and consists entirely of pairs crossing between X and Y. The bars are symmetric about twenty.",
  caption: [The solid part counts pairs on one side of 10. The striped part counts pairs crossing 10.],
) <profile>

At $n=20$ neither $X$ nor $Y$ alone contributes a pair. The three arcs in @mirror each give two orders. For the infinite argument we count just one order per original point, since a point at the center could be its own partner.

== A.2. Reading a set from the first bit

Here are the first four windows in Corollary 3. The first row contains four freely chosen words. The second uses the same first bits to encode $T={0,2}$ by repeating each bit throughout its word.

#figure(
  plots.words(),
  alt: "The freely chosen words are 1, 01, 110 and 0010. The repeated-bit code is 1, 00, 111 and 0000. In both rows the first bits are 1, 0, 1 and 0.",
  caption: [Each box is one integer position. Gaps between windows are not to scale. The marks below the first boxes identify the bit that recovers membership of $k$ in $T$.],
) <slots>

== A.3. The decoder in Lean

In this excerpt from `Erdos66.lean`, `S` denotes the set called $T$ above, and `slot k` is $b_k$. The line beginning `have code` states the decoding rule. If two outputs agree, the rule recovers the same input at every $k$, proving injectivity.

#let source = read("/Erdos66.lean").split("\n")
#let start = source.position(l => l.starts-with("theorem sumRep_limit_family "))
#let stop = source.position(l => l == "end Erdos66")
#block(width: 100%, inset: (x: 8pt, y: 6pt), stroke: (left: 1.4pt + plots.blue), breakable: false)[
  #set text(size: 9.45pt)
  #set par(leading: 0.41em)
  #raw(source.slice(start, stop).join("\n").trim("\n", at: end), block: true, lang: "lean", theme: none)
]

#set page(header: running([Appendix · Convolution estimates]))
= Appendix B. The ends of the convolution

The middle terms of the model convolution suggest an integral, but its integrand diverges at both endpoints. We can estimate the omitted terms without interchanging an improper integral and a limit.

Put $u_k=binom(2k,k)/4^k$. Squaring the generating series $(1-z)^(-1/2)$ gives $(1-z)^(-1)$, so
$ sum_(k=0)^n u_k u_(n-k) = 1. $
The Lean proof uses the coefficient recurrence directly. @endpoints plots the individual summands for $n=64$.

#figure(
  plots.endpoints(),
  alt: "The 65 terms are symmetric. The outermost terms are largest, and the terms in the middle are almost equal. Shading identifies the first and last eight terms.",
  caption: [The shaded ends correspond to $d=1/8$. The middle interval includes its endpoints $k=8$ and $k=56$. These are exact convolution weights, not sampled representation counts.],
) <endpoints>

#columns(2, gutter: 19pt)[
  #set par(justify: true)
  *Lower bound.* Wallis bounds give, for $k≥1$,
  $ 1/sqrt(π(k+1/2)) ≤ u_k ≤ 1/sqrt(π k). $
  On $d n≤k≤(1-d)n$, with $0<d<1/2$, the logarithmic factor in $frac(w(k)w(n-k),c)$ is at least $log(d n)$. In the convolution of the $u_k$, each discarded end has mass at most
  $ 1/sqrt(π n) + 2/π sqrt(d/(1-d)), $
  by summing $1/sqrt(k)$ and separating $k=0$. Hence the lower limit of $frac((w∗w)(n),c log n)$ is at least $1-4/π sqrt(d/(1-d))$. Let $d$ decrease to zero.
  #colbreak()
  *Upper bound.* Fix $K≥1$. If both indices are at least $K$, the product of $1/sqrt(π k)$ and $1/sqrt(π(n-k))$ is at most $1+1/(2K)$ times $u_k u_(n-k)$. At the ends, use $k(n-k)≥n-1$ for $1≤k<n$. These indices contribute at most $frac(2K, π sqrt(n-1))$ before restoring the common upper factor $log(n+2)$.

  First send $n$ and then $K$ to infinity. The upper limit of the quotient is at most one. Together the two estimates give $(w∗w)(n) ∼ c log n$.
]

== Reproducing the proof and figures

#columns(2, gutter: 19pt)[
  The attached `erdos-66-lean.zip` contains every Lean file, the dependency manifest, the licences and the Typst sources. Extract it with a PDF viewer or `pdfdetach -saveall erdos-66.pdf`. The same sources are available at #link(repo)[github.com/cetagostini/erdos-66-lean].

  Run `python3 paper/build.py` with Typst 0.15.1 to regenerate the paper. `paper/figures.typ` computes the counts and weights from the examples.
  #colbreak()
  With Lean 4.37.1 run `lake exe cache get` and `lake build`. On Linux with Bubblewrap, make NanoDa visible and compare:
  #block(above: 4pt, below: 5pt)[
    #text(size: 9pt)[`export PATH="$(lean --print-prefix)/bin:$PATH"`\
      `lake comparator --config comparator.json`]
  ]
  The eight `sorry` terms in `Challenge.lean` mark the statements given to Comparator. The proofs in `Solution.lean` contain none.
]
#v(6pt)
#text(size: 9pt, fill: gray)[Supplement SHA-256 #h(4pt) #raw(sys.inputs.at("source-digest"))]
#context {
  let body = counter(page).at(<appendix>).first() - 1
  assert(body <= 7, message: "The main text exceeds seven pages.")
  assert(counter(page).final().first() - body <= 10, message: "The appendix exceeds ten pages.")
}

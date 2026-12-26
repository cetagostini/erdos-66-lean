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
    *Abstract.* Let $r_(A)(n)$ count ordered representations of $n$ as a sum of two elements of $A$.
    We characterize the sets $S$ on which membership may be changed arbitrarily without disturbing
    any existing finite limit of $r_(A)(n) \/ log n$. The exact condition is $|S ∩ [0,n]| = o(log n)$.
    For necessity it suffices to test whether adjoining $S$ preserves limit zero. We prove this
    by reflecting selected prefixes of $S$ so that the reflected set has limit zero but its union
    with $S$ has spikes. Combining stability with Chengyi Fang's prescribed-limit theorem gives
    continuum many witnesses for each nonnegative limit, with arbitrary finite words at fixed
    positions. We give the stability argument in full and explain our alternative finite-digit
    construction within Fang's proof. The Lean development accompanies the paper.
  ]
  #v(5pt)
  #line(length: 100%, stroke: rule)
]

= What can be changed?

Let $ℕ={0,1,2,…}$. For $A ⊆ ℕ$ put
$ r_(A)(n) = |{(a,b) ∈ A^2 : a+b=n}|. $
For example, $A={2,5,8}$ gives $r_(A)(10)=3$: the two orders of $2+8$ and the single pair $(5,5)$. Write $L(A)=c$ if
$ lim_(n → ∞) frac(r_(A)(n), log n) = c ∈ ℝ. $
The logarithm is natural. We take $n≥2$ and let $n$ run through *all* integers in this range. Even an infinite exceptional set of density zero would change the question.

Erdős asked whether a nonzero limit could occur #bib(1), and later asked specifically for $c=1$ #bib(2). Both are possible. Fang proved the stronger assertion that any prescribed $c>0$ occurs #bib(3). Here we ask how much freedom remains once such a limit exists.

Call $S ⊆ ℕ$ a *mask*: membership inside $S$ is open to changes, and outside $S$ it is fixed. Write $s(n)=|S ∩ [0,n]|$, including both endpoints.

*Theorem 1 (sharp stability).* The following conditions on $S$ are equivalent.

#enum(numbering: "(i)", spacing: 4pt,
  [$s(n)=o(log n)$.],
  [For every $A,B$ agreeing off $S$ and every finite $c$, if $L(A)=c$ then $L(B)=c$.],
  [For every $A$ with $L(A)=0$, one has $L(A ∪ S)=0$.],
)

The order of the quantifiers matters. For example, take $S={2^j : j≥0}$. Binary expansion gives $r_(S)(n)≤2$, so replacing $S$ by the empty set preserves its zero limit. But $s(n)$ grows like $log_2 n$. The theorem says that some *other* zero-limit set is spoiled just by adjoining these powers of two. By contrast, the positions $2^(j^2)$ number only $O(sqrt(log n))$ up to $n$. Every change confined to them is safe.

= Counting the affected pairs

*Lemma 2.* If $A$ and $B$ agree off $S$, then
$ |r_(A)(n)-r_(B)(n)| ≤ 2s(n)-r_(S)(n). $
Equality holds for $A=ℕ$ and $B=ℕ ∖ S$ at every $n$.

_Proof._ Each candidate pair is $(x,n-x)$ for exactly one $x∈[0,n]$. Its contribution can change only if $x∈S$ or $n-x∈S$. Each test holds at $s(n)$ positions. Both hold at $r_(S)(n)$ positions. Inclusion–exclusion gives the bound, including the diagonal. Removing $S$ from the full set loses exactly these pairs.#square

Dividing by $log n$ proves (i) $⇒$ (ii), and (ii) $⇒$ (iii) follows by taking $B=A ∪ S$. Fang's repair estimates #bib(4) also count changed pairs. Epoch's finite incidence identity #bib(5), applied to one target and the full prefix, gives the equality case. But $r_(ℕ)(n)=n+1$: the extremizer has no finite limit after normalization. Sharpness at each $n$ does not prove necessity for actual finite limits.

= Reflecting large prefixes

Assume (iii). Taking $A=∅$ gives $L(S)=0$. If (i) fails, there is an $ε>0$ and there are arbitrarily large $q$ such that
$ s(q) ≥ ε log q. $ <large>
We shall make many of the elements counted at such a $q$ represent a *single* target, $2q$, with partners from a second set $R$.

*One block.* Reflect the occupied positions up to $q$:
$ B(q) = {2q-x : x∈S, x≤q} ⊆ [q,2q]. $
For example, suppose $q=10$ and the prefix of $S$ consists of $1,4,8$. The following three pairs already give three representations in the union:

#align(center, table(
  columns: (auto, auto, auto, auto), align: (left, center, center, center),
  stroke: none, inset: (x: 5.5pt, y: 2.4pt),
  table.hline(stroke: rule),
  [Point of $S$], [1], [4], [8],
  [Reflected partner], [19], [16], [12],
  table.hline(stroke: rule),
  [Sum], [20], [20], [20],
))

This works without any disjointness assumption. Different first coordinates suffice, even when $q∈S$ and the partner of $q$ is $q$ itself. As soon as $R$ contains $B(q)$,
$ r_(R ∪ S)(2q) ≥ s(q). $
Yet a sum of two members of the *reflected block* is a different matter. Reflect both coordinates back. A pair summing to $n$ becomes a pair in $S^2$ summing to $4q-n$. This map is injective, so
$ r_(B(q))(n) ≤ r_(S)(4q-n) quad (n≤4q), $
and the left side vanishes for $n>4q$.

*Small reflected sums.* We need control even when $4q-n$ stays bounded. In fact,
$ M(q) := max_(0≤m≤4q) r_(S)(m) = o(log q). $
Given $δ>0$, choose $m_0≥2$ so that $r_(S)(m)≤δ log m$ for $m≥m_0$. For $q≥4$ and $m_0≤m≤4q$, this is at most $2δ log q$. The finitely many smaller values are bounded by a constant independent of $q$. Divide by $log q$ and let $δ$ decrease to zero.

*Choosing the gaps.* Start with $q_0=4$. For each $k≥1$, choose $q_k>q_(k-1)$ satisfying the large-prefix condition and
$ 2(2q_(k-1)+1) ≤ (log q_k)/k, quad M(q_k) ≤ (log q_k)/k. $
Both inequalities eventually hold with the previous choices fixed. Put $R=⋃_(k≥0) B(q_k)$.

For $q_k≤n<q_(k+1)$, no later block can contribute. A pair involving an earlier block has one coordinate at most $2q_(k-1)$. There are at most $2(2q_(k-1)+1)$ such ordered pairs, since either coordinate fixes the other. The pairs wholly in the current block contribute at most $M(q_k)$. Consequently
$ 0 ≤ frac(r_(R)(n), log n) ≤ frac(2 log q_k, k log n) ≤ 2/k. $
So $L(R)=0$. On the other hand,
$ frac(r_(R ∪ S)(2q_k), log(2q_k)) ≥ frac(ε log q_k, log(2q_k)) ≥ ε/2. $
This contradicts (iii) and proves Theorem 1.#square

= Prescribing infinitely many words

*Theorem 3.* Even for sets omitting zero, the attainable finite limits are precisely the nonnegative reals. Each has continuum many distinct witnesses. Moreover, one can prescribe an arbitrary binary word of length $k+1$ at each start
$ b_k = 2^((k+1)^3), quad k=0,1,2,…, $
with all words realized by one witness.

_Proof._ Nonnegativity is necessary, and the empty set gives zero. For $c>0$ use Fang's prescribed-limit theorem #bib(3), discussed below. In either case we have a witness $D$ excluding zero. Indeed, deleting zero never affects a limit, by Theorem 1. For any mask satisfying (i) and any pattern $P⊆ℕ$, take
$ A=(D ∖ S) ∪ (P ∩ S). $
Then $L(A)=c$ by (ii), and $A$ agrees with $P$ on $S$. This general operation may put zero into $A$ if the pattern asks for it.

For the words take the union of the integer intervals $[b_k,b_k+k]$. The first three are $[2,2]$, $[256,257]$ and $[2^27,2^27+2]$. They avoid zero and never overlap: $k<b_k$ and $2 b_k≤b_(k+1)$. For $b_k≤n<b_(k+1)$,
$ s(n) ≤ sum_(i=0)^k (i+1) ≤ (k+1)^2, $
whereas $log n≥(k+1)^3 log 2$. Thus (i) holds. Choose $P$ to put the requested bits in those intervals.

In particular, encode a set $T⊆ℕ$ by filling word $k$ with ones if $k∈T$ and zeros otherwise. Reading the starts recovers $T$, giving an injection into the witnesses. There are at most continuum many since all are subsets of $ℕ$.#square

= Why the logarithm appears

We now explain the positive-limit input to Theorem 3. This part is a guide to the formal proof, not a second full proof of Fang's theorem. First replace the unknown indicator of a set by a real weight. For $x>0$ put
$ w(x)=sqrt((c log(x+2))/(π x)), quad w(0)=0. $
Write $(f∗g)(n)=sum_(x=0)^n f(x)g(n-x)$. Why expect $(w∗w)(n) ∼ c log n$? Away from the ends, the logarithms look like $log n$. The remaining factors look like a Riemann sum for
$ 1/π integral_0^1 (dif t)/sqrt(t(1-t)) = 1. $
The endpoint singularities make it worth checking this directly.

*Discrete normalization.* Put $u_k=binom(2k,k)/4^k$. Its self-convolution is identically one: squaring the generating series $(1-z)^(-1/2)$ gives $(1-z)^(-1)$. The Lean proof uses the coefficient recurrence directly. Wallis bounds give, for $k≥1$,
$ 1/sqrt(π(k+1/2)) ≤ u_k ≤ 1/sqrt(π k). $
On $d n≤k≤(1-d)n$, with $0<d<1/2$, the logarithmic factor in $frac(w(k)w(n-k),c)$ is at least $log(d n)$. In the convolution of the $u_k$, each discarded end has mass at most
$ 1/sqrt(π n) + 2/π sqrt(d/(1-d)), $
by summing $1/sqrt(k)$ and separating $k=0$. Hence the lower limit of $frac((w∗w)(n),c log n)$ is at least $1-4/π sqrt(d/(1-d))$. Let $d$ decrease to zero.

For the reverse inequality, fix $K≥1$. If both indices are at least $K$, the factors $1/sqrt(π k)$ and $1/sqrt(π(n-k))$ together cost at most $1+1/(2K)$ times the corresponding product of the $u$'s. At the ends, use $k(n-k)≥n-1$ for $1≤k<n$. These indices contribute at most $frac(2K, π sqrt(n-1))$ before restoring the common upper factor $log(n+2)$. First send $n$ and then $K$ to infinity. This proves the claimed asymptotic.

The hard step is turning the model into a single set. Approximating an expectation at one target says little about simultaneous errors at every large target. Moreover, the model weight need not itself be a probability at small arguments.

= A finite digit that serves many targets

The construction first chooses eligible positions and then samples them in groups. The following finite problem captures what one digit must accomplish. It explains both the role of the labels and why a small number of different tables matters.

Fix $0<δ<1/2$. For all sufficiently large radices $q$, suppose we are given at most $(log q)^5$ test sets in $[0,q)$. We must choose *one* set of digits $D⊆[0,q)$ and a label $τ(x)$ on each digit. The constant $C=C(δ)$ and the threshold for $q$ must work regardless of the tests supplied.

*What a table records.* For each target digit $v$, count pairs $x,y∈D$ in cells indexed by the two labels and a carry $e∈{0,1}$:
$ x+y=v+e q, quad τ(x)=a, quad τ(y)=b. $
For instance, modulo ten the pairs $(1,2)$ and $(6,7)$ both give digit three, but only the second passes a carry to the next position. A cyclic count alone forgets this distinction.

Put $μ=frac(|D|^2,q)$, the mean of the cyclic counts. The finite input in `Fang/Factory.lean` requires:

- $1≤μ≤C$. Each target's total differs from $μ$ by at most $δ μ$.
- At most $q^δ$ different whole tables occur. A cell has at most $2^96$ pairs, and the total mass in cells holding more than one pair is at most $δ μ$ in each table.
- Fixing the incoming carry, the target digit and the two labels determines the outgoing carry whenever the cell occurs.

For the last point, keep one bit saying whether $2x<q$. Two numbers in the same half differ by less than $q/2$. With both halves fixed, the sums differ by less than $q$, so two sums congruent modulo $q$ must coincide. Any refinement of the labels keeps this information.

*What the tests control.* Let $N(P,E;v)$ count pairs from $P×E$ with sum $v$ modulo $q$. Write $D_a$ for the digits of label $a$ and
$ H(q)=ceil(exp((log q)/(log log q)^2)). $
For each supplied $P$, each $v$ and each $a$, we need
$ N(P,D;v) ≤ C(log q)^3 (1+frac(|P|,sqrt(q))), $
$ N(P,D_a;v) ≤ 20(log log q)^2 + frac(20|P|,sqrt(q) H(q)). $
The first bound limits how often a digit can meet older positions. The second keeps those meetings from concentrating on a single sampling variable.

*Building the digit.* In `Oracle/Construction.lean` a block uses sixteen finite planes. A parabola gives a simple reason to use two coordinates: fixing a sum on $y=x^2$ reduces the count to a quadratic equation. Several slopes and small corrections to exceptional classes give upper and lower bounds together. A coloring separates symmetric pairs; translations depending on earlier coordinates spread the test weights. These ingredients build on the finite constructions in #bib(3, 6, 7, 8).

Here is the arithmetic behind one plane. Over a field of odd prime order $p$, asking two points on the parabola to sum to $(s,t)$ amounts to solving
$ x^2+(s-x)^2=t. $
Since $(2x-s)^2=2t-s^2$, the raw count is zero, one or two according to the square class on the right. A single parabola is therefore far from flat. The construction combines classes so that the deviations on each plane largely cancel. With $m_i$ classes the bounds used on plane $i$ are
$ m_i ± (8 sqrt(m_i log m_i)+6). $
The error divided by $m_i$ tends to zero. There are only sixteen factors, so their product can be made as close to its nominal value as required.

Each plane contributes two vector digits and one class digit, hence 48 places. The extra choices indexed by a filler of size $f$ cushion the effect of a carry on the number of available digits. The period is
$ Q=(p f)^32 product_(i=1)^16 (m_i f). $
Repeat this block up to $q$ and cut off the last copy; $q$ need not be a multiple of the period. If $K=floor(q/Q)$ and $A,B$ are the products of the lower and upper plane bounds, the cyclic counts lie between
$ (K-1)(f-1)^48 A quad "and" quad (K+2)(f+1)^48 B. $
Choosing $f$ large and then taking $K$ sufficiently large makes the boundary losses small. The proof also bounds the mass lost to label collisions inside complete blocks.

A separate record for every residue would give $q$ tables rather than the required maximum of $q^δ$. The construction records only the branching choices of the sixteen planes and comparisons with the cutoffs of the last copy and the half-digit. Two targets with the same record give the same lists of label pairs, separately for each carry. A final hash subdivides the label classes while controlling how many different tables this produces. It retains the half-digit bit. The bound $2^49 · 6^16≤2^96$ on the number of pairs incident to one label supplies the cell cap. `Oracle/Transfer.lean` proves that these estimates meet the finite input above.

= From tables to one set

*Sampling.* Following Fang #bib(3), partition the tail into stages $I_j=[X_j,X_(j+1))$ with $X_(j+1)/X_j→∞$. Within a stage, read the low digits in columns of length $Q_j$. A position must first pass the digit restrictions. If the eligible fraction in a column is $ρ_j$, the sampling probability at a column starting at $z$ is $w(z)/ρ_j$. The schedule makes this at most one. Dividing by $ρ_j$ compensates for thinning: the expected number of selected positions in that column is $Q_j w(z)$.

Eligible positions in the same stage and column with the same encoded low label share one Bernoulli variable. Distinct keys use independent variables. Thus pairs are edges between keys, not independent trials. Sharing variables helps because many different target sums now ask for the very same edge counts.

*Nearby stages.* For a stage paired with itself or its predecessor, align the two digit strings. At a shared restricted place one uses the nearly constant cyclic counts; an unrestricted side gives exact flatness. The carry rule lets the tables compose without guessing an extra bit at each place. The number of distinct tests for unequal columns depends on the table records and the high column sum, not on all possible low digits. Equal-column terms are bounded separately.

For depth $d$ there are at most $16d$ common restricted places. A multiplicity of $2^96$ at one place thus costs at most $2^(1536d)$ in a product cell. Fang's #link("https://github.com/F1Justin/MathLab/releases/tag/erdos-66-limit-v1.0.0")[Lean release] uses $2^16$ and $2^(256d)$ respectively. We compensate by tightening the precision from $exp(-2^(512d))/4$ to $exp(-2^(3072d))/4$. The truncation order remains $2^20 d$ (`Fang/Quality.lean`, `Fang/DigitsConstants.lean`). Depth grows slowly enough that the finite estimates apply before it increases again.

*Far apart.* When pairing $[0,X_j)$ with $I_(j+1)$, the test sets above come from projections of earlier digit restrictions. The two test bounds control the total edge weight and the weight seen at a fixed key. To see the point, a graph with many distinct edges must have either a large matching or a high-degree vertex: the endpoints of any maximal matching cover every edge. A matching needs many independent successes; a large star needs many neighbors of one key. The proof treats repeated edges and the very smallest old positions separately. Here the probability is small enough to sum over the actual targets, not just distinct tables.

*Simultaneous control.* At stage $j$ ask, for every target, for the following three bounds with tolerance $η log X_(j+1)$:

+ For $I_(j+1)$ paired with itself, the actual count differs from the model convolution by at most the tolerance.
+ The same holds for $I_j$ paired with $I_(j+1)$.
+ The actual count for $[0,X_j)$ paired with $I_(j+1)$ is at most the tolerance.

In each comparison restrict the two summands to the indicated intervals. On the *same* finite sample space the near and far estimates give the following conclusion (`Fang/ExperimentLimit.lean`). For every $η>0$ there is $J(η)$ such that for every $j≥J(η)$ and every finite horizon $N>j$,
$ Pr_N ("any failure at stage " j) ≤ 1/4 · 2^(-j). $
The uniformity in $N$ is essential. Take tolerances decreasing to zero sufficiently slowly, passing to $1/m$ only after its threshold has been reached. The sum of the failure bounds is at most $1/2$. So at each finite horizon one sample succeeds simultaneously at all required stages. No independence between stages is needed.

*Passing to infinity.* A condition at $j$ only inspects membership below $X_(j+2)$, despite referring to all targets. It is therefore closed in the compact space ${0,1}^ℕ$. Any finite collection of these conditions holds for some sample. Compactness gives a single set satisfying all of them. The samples at different horizons need not agree.

Finally choose $j$ with $X_(j+2)≤n<X_(j+3)$. For large $j$, two summands below $X_(j+1)$ cannot reach $n$. Group pairs by the stage of the larger summand: it lies in $I_(j+1)$ or $I_(j+2)$. Thus exactly two consecutive stage estimates suffice, doubling the cross terms to count both orders. In each far term the older interval has length $o(n)$, so its ideal mass is $o(log n)$ by the endpoint estimate of Section 5. The remaining errors are also $o(log n)$, since both tolerances tend to zero. This proves $r_(A)(n)=(w∗w)(n)+o(log n)$ along the full sequence, and hence $L(A)=c$.

= Provenance and scope

Fang's prescribed-limit theorem and formalization #bib(3) precede this work. Published Epoch proofs give $1/4$ and $1$ in the same ordered convention #bib(9). The alternative finite input here plugs into an adaptation of Fang's sampling and near/far proofs. The elementary stability theorem uses neither that construction nor any existence theorem. We make no priority claim for the problem or the stability criterion.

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

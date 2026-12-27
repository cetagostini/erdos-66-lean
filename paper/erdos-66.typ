#import "figures.typ" as plots
#let title = [Which changes preserve logarithmic representation limits?]
#let disclosure = [AI-generated mathematics and exposition; formal proofs checked in Lean 4.]
#let lead = "Carlos Trujillo"
#let repo = "https://github.com/cetagostini/erdos-66-lean"
#let checked = "e1a53856651699bf5e5678791ec5bf50baba43ee"
#let preflight = repo + "/actions/runs/52021112185"
#let mathlab = "https://github.com/F1Justin/MathLab/tree/f0f9d9b8d42bcefc034d34df5224a9cdb61180e1/papers/editions/erdos-66-limit/lean"
#let fang = "https://zenodo.org/records/25121854/files/erdos-66-limit.pdf"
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
#set text(font: "Libertinus Serif", size: 11pt, lang: "en")
#set par(justify: true, leading: 0.59em, spacing: 0.8em)
#set heading(numbering: "1.1.")
#show heading: set text(font: "Libertinus Serif", fill: ink, size: 13.5pt, weight: "bold")
#show heading: set block(above: 16pt, below: 10pt, sticky: true)
#show heading.where(level: 2): set text(size: 11.8pt)
#show heading.where(level: 2): set block(above: 13pt, below: 8pt)
#set figure(kind: image, gap: 5pt)
#set figure.caption(separator: [. ])
#show figure: set block(above: 9pt, below: 10pt)
#show figure.caption: set text(size: 9.3pt, fill: ink)
#show figure.caption: set par(justify: false, leading: 0.46em)
#show math.equation.where(block: true): set block(above: 8pt, below: 8pt)
#show link: set text(fill: ink)
#show raw: set text(font: ("DejaVu Sans Mono", "New Computer Modern Math", "Libertinus Serif"))

#place(top + center, float: true, scope: "parent", clearance: 12pt)[
  #align(center)[
    #text(size: 18.5pt, weight: "bold")[#title]
    #v(3pt)
    #text(size: 12.2pt, style: "italic")[A sharp criterion for ordered sums in Erdős Problem 66]
    #v(4pt)
    #text(size: 10.6pt, fill: ink)[#disclosure]
    #v(2pt)
    #text(size: 10pt)[_Project lead:_ #lead · _Review (§7):_ AI for this revision, human for an earlier draft · December 2026]
  ]
  #v(6pt)
  #block(inset: (x: 13pt))[
    #set align(left)
    #set text(size: 10.5pt)
    *Abstract.* For $A⊆ℕ$ let $r_(A)(n)$ count ordered pairs in $A^2$ with sum $n$. Arbitrary changes to $A$ at positions in $S$ preserve every finite limit of $r_(A)(n) \/ log n$ exactly when #box[$|S∩[0,n]|=o(log n)$]. It suffices to test whether adjoining $S$ preserves the limit zero. If $S$ itself has limit zero, we use reflection to attain the largest possible increase from zero: twice the upper limit of $|S∩[0,n]| \/ log n$. Together with Fang's existence theorem, the criterion gives continuum many sets for every limit $c≥0$. Lean 4 verifies these results.
  ]
  #v(5pt)
  #line(length: 100%, stroke: rule)
]

= Introduction

The set ${2,5,8,9}$ represents $10$ in three ways:
$ 2+8, quad 8+2, quad 5+5. $
Removing $2$ costs two representations. Removing $9$ costs none, since its partner $1$ is missing. In general, for $A⊆ℕ={0,1,2,…}$ write
$ r_(A)(n) = |{(x,y)∈A^2 : x+y=n}|. $
A _basis_ represents every sufficiently large integer. Erdős asked how regularly it could do so. Write
$ L(A)=c quad "if" quad frac(r_(A)(n),log n) → c∈ℝ $
along _all_ integers $n≥2$, with natural logarithms. Can this limit be nonzero #bib(1)? Can it equal one #bib(2)? Both answers are yes.

We ask how much freedom such a limit leaves. Changing membership at $x$ affects at most two pairs at any sum $n$, since the partner must be $n-x$. Finitely many changes therefore preserve the limit. Which infinite sets of positions allow the same freedom, whatever the starting set?

*Theorem 1.* Let $S⊆ℕ$, $s(n)=|S∩[0,n]|$ and
$ σ=limsup_(n→∞) frac(s(n),log n) ∈ [0,∞]. $
(a) If $A$ and $B$ agree outside $S$, then
$ limsup_(n→∞) frac(|r_(A)(n)-r_(B)(n)|, log n) ≤ 2σ. $
(b) If $L(S)=0$, some $R$ with $L(R)=0$ satisfies
$ limsup_(n→∞) frac(r_(R∪S)(n), log n) = 2σ. $

Part (a) gives stability if $s(n)=o(log n)$. Otherwise adding $S$ spoils the zero limit of $∅$ or of the set $R$ in (b). When $σ=∞$, the ratio in (b) is unbounded along a subsequence.

#colbreak()
== From existence to stability

Erdős's independent random model #bib(1) almost surely gives a positive limit outside a set of density zero but no limit along the full sequence.

For each fixed $h≥2$, Erdős and Tetali #bib(6) constructed a set where the number of strictly increasing $h$-tuples with sum $n$ lies between positive multiples of $log n$ for large $n$. For two summands and $c>0$, Erdős and Sárközy #bib(7) ruled out root-mean-square error $o(sqrt(log N))$ about $c log n$ over $n≤N$. Horváth #bib(8) proved
$ limsup_(n→∞) frac(|r_(A)(n)-c log n|,sqrt(c log n)) ≥ 1. $
A square-root error is still $o(log n)$.

On 11 December 2026 Cinna Davis #bib(19) posted a written argument for every $c>0$, with a choice of side: there are sets $A,B$ of limit $c$ such that eventually
$ r_(A)(n) ≤ c log n ≤ r_(B)(n). $
Davis's later Lean proof builds on Chengyi Fang's formalization #bib(3). Fang reports JenW1N's Lean verification of the nonzero-limit statement on 11 December #bib(11). Epoch AI #bib(12) gave proofs for $c=1\/4$ and $c=1$.

Fang's theorem gives every $c>0$. For $0<c<1$ his sets are bases and so contradict Táfula's Conjecture 1.6 #bib(9), which predicts an upper limit of at least one for every basis in this case. Astronage #bib(10) gave a basis with limit zero.

*Deleting from a basis.* Erdős and Nathanson constructed a basis that survives every finite deletion but no infinite one #bib(15). If $r_(A)(n)→∞$, some infinite deletion preserves divergence #bib(16).

They also proved that an eventual count above $a log n$ for pairs $x≤y$, with $a>1\/log(4\/3)$, guarantees a minimal subbasis, one with no proper subbasis #bib(17). Larsen and Larsen #bib(18) showed this fails for some small $a>0$. Here we fix the positions first and ask which changes preserve the limit for every starting set.

#pagebreak(weak: true)
= Proof of stability

== Counting the affected pairs

*Lemma 2.* If $A$ and $B$ agree outside $S$, then
$ |r_(A)(n)-r_(B)(n)| ≤ 2s(n)-r_(S)(n). $
Equality holds for $A=ℕ$ and $B=ℕ∖S$ at every $n$.

_Proof._ List all pairs $(x,n-x)$ for $0≤x≤n$. Mark an entry if it belongs to $S$. Only pairs with a mark can change. There are $s(n)$ marks in each row, and $r_(S)(n)$ columns have two marks. Subtracting these columns once gives the bound. Deleting $S$ from $ℕ$ loses every marked column.#square

#figure(
  plots.affected(),
  alt: "The eleven pairs summing to ten are columns. The marked entries are 2, 5, 8 and 9. Removing them loses the columns starting at 1, 2, 5, 8 and 9.",
  caption: [Delete $S={2,5,8,9}$ from $ℕ$. This time $9$ has a partner: both $(1,9)$ and $(9,1)$ disappear. In all we lose $2·4-3=5$ pairs at sum $10$.],
) <deletion>

Divide by $log n$, drop the nonpositive term and take upper limits to get Theorem 1(a). Epoch's incidence identity #bib(5) gives the equality case of Lemma 2. Fang #bib(4), Corollary 8.5, counts affected pairs in aggregate.

== Giving every summand a partner

The equality case starts from $ℕ$, whose count is $n+1$. Part (b) asks us to start from a set of limit zero. We can afford to supply every missing partner if we do so only at widely separated sums.

Assume $L(S)=0$. If $σ=0$, take $R=∅$. Otherwise reflect the part of $S$ up to $q$ about $q$:
$ F(q)={2q-x:x∈S, x≤q}⊆[q,2q]. $

#figure(
  plots.reflection(),
  alt: "Reflecting 2, 5, 8 and 9 about 10 gives 18, 15, 12 and 11. Each arc joins a pair with sum 20.",
  caption: [Neither side alone represents $20$. Together the two sides give four pairs in both orders, hence eight representations.],
) <reflection>

Each $x∈S∩[0,q]$ now gives $(x,2q-x)$ and its reverse. Only $(q,q)$ can appear in both lists. Thus any $R$ containing $F(q)$ satisfies
$ r_(R∪S)(2q) ≥ 2s(q)-1. $

#colbreak()
*Keeping the count small inside $R$.* Reflecting both entries sends distinct pairs of $F(q)$ with sum $n$ to distinct pairs of $S$ with sum $4q-n$. Since $L(S)=0$,
$ M(q) := max_(0≤m≤4q) r_(S)(m) = o(log q). $
Indeed, given $ε>0$, all sufficiently large $m≤4q$ have $r_(S)(m)≤ε log(4q)$. The remaining finitely many counts stay bounded.

Pairs between blocks require a different precaution. Once the earlier blocks are fixed, we can make their total size negligible compared with the logarithm of the next starting point.

Set $q_0=4$. From a sequence with $s(q) \/ log q → σ$ choose increasing $q_k$ so that for $k≥1$,
$ 2(2q_(k-1)+1) ≤ frac(log q_k,k), quad M(q_k) ≤ frac(log q_k,k). $
We can always do this: $q_(k-1)$ is already fixed and $M(q) \/ log q→0$. Put
$ R=union.big_(k≥0) F(q_k). $

#figure(
  plots.blocks(),
  alt: "S consists of all powers of two. Three reflected blocks on a broken base-two log axis each span one unit. At the right ends the guaranteed ratios for the union approach two over log two.",
  caption: [For powers of two, the strips show the first three blocks of $R$ at $q_k=2^(m_k)$, with $m_k=2,32,2^36$. Breaks omit gaps. The bars bound $r_(R∪S)(2q_k) \/ log(2q_k)$ from below.],
) <blocks>

Let $q_k≤n<q_(k+1)$, $k≥1$. No later block contributes. A pair meeting an earlier block has an entry at most $2q_(k-1)$, giving at most $2(2q_(k-1)+1)$ pairs. Within $F(q_k)$ there are at most $M(q_k)$ pairs by reflection, and none if $n>4q_k$. Thus
$ r_(R)(n) ≤ 2(2q_(k-1)+1)+M(q_k) ≤ (2\/k) log n. $
This proves $L(R)=0$.

*The count in the union.* At the chosen sums,
$ frac(r_(R∪S)(2q_k),log(2q_k)) ≥ frac(2s(q_k)-1, log q_k+log 2) → 2σ. $
The lower bound also works for $σ=∞$. Part (a) applied to $R$ and $R∪S$ gives the reverse bound on the upper limit, proving (b).#square

#pagebreak(weak: true)
= Consequences

== Why testing at zero suffices

*Corollary 3.* The following are equivalent:
#enum(numbering: "(i)", spacing: 4pt,
  [$s(n)=o(log n)$.],
  [Whenever $A$ and $B$ agree outside $S$ and $L(A)=c$ is finite, $L(B)=c$.],
  [For every $A$ with $L(A)=0$, $L(A∪S)=0$.],
)

_Proof._ Theorem 1(a) gives (i) $⇒$ (ii). Take $B=A∪S$ for (iii). Conversely, (iii) applied to $∅$ gives $L(S)=0$. Applied to the $R$ of Theorem 1(b), it forces $2σ=0$, which gives (i).#square

*Two sets of powers.* Take $S={2^j:j≥0}$. Binary expansion gives $r_(S)(n)≤2$, so adding $S$ to the empty set looks harmless. But (iii) tests _every_ starting set of limit zero.

Up to $n$, there are $m+1$ powers of two and only $floor(sqrt(m))+1$ with a square exponent, where $m=floor(log_2 n)$. Only the second count is $o(log n)$.

#figure(
  plots.prefixes(),
  alt: "The normalized count for powers of two approaches one over log two. For powers with square exponents it drops towards zero, with a small jump at each square.",
  caption: [Prefix counts divided by $log n$ at $n=2^m$. Both sets have representation limit zero.],
) <prefixes>

For all powers of two, Theorem 1(b) gives a largest upper limit of $2 \/ log 2 ≈ 2.88539$. At $q=2^5000$ the lower bound from a single block is already
$ frac(2·5001-1,5001 log 2) ≈ 2.88510. $

*An infinite upper limit.* Take for $S$ the integers with exactly two ones in binary. There are $m(m-1)\/2$ below $2^m$, so $σ=∞$. Yet $r_(S)(n)≤6$.

Adding two members starts with four powers of two. Each carry replaces two equal powers by one. If $n$ has four ones, choose two for the first summand in six ways. At $15$ these are $3+12$, $5+10$, $6+9$ and their reverses. With three ones, choose which came from the carry and order the other two.

With fewer ones, unequal summands must share a power $a$. Its carry $2a$ must match another power. The pair is then $(3a,a+b)$ up to order, so $n=4a+b$. Binary expansion determines the two powers $4a,b$ up to order, even when equal. This gives at most four ordered pairs plus a possible diagonal. Thus $L(S)=0$, yet the union in (b) has unbounded ratio.

#colbreak()
== Prescribing membership

Read membership as a string of bits. Writing `0`, `11`, `000`, `1111`, and so on far apart forces arbitrarily long gaps and runs of members without changing the limit.

*Corollary 4.* Fix $c≥0$. For each $k≥0$ choose a binary word of length $k+1$. Continuum many sets omitting zero have limit $c$ and display every chosen word starting at $b_k=2^((k+1)^3)$.

_Proof._ Start with $∅$ if $c=0$. For $c>0$ use Fang's theorem #bib(3), also proved here in Lean. Put the word in $[b_k,b_k+k]$ and reserve $3b_k$ for one extra bit. Since $b_k>k$ and $b_(k+1)≥128b_k$, the positions are disjoint:
$ b_k+k < 3b_k < b_(k+1). $

For $b_k≤n<b_(k+1)$ the total number of reserved positions up to $n$ is at most
$ sum_(j=0)^k (j+2) = (k+1)(k+4)\/2, $
whereas $log n≥(k+1)^3 log 2$. Corollary 3 applies. For each $T⊆ℕ$ put $3b_k$ in the set exactly when $k∈T$. Reading these bits recovers $T$, and there are only continuum many subsets of $ℕ$.#square

Fang reports no independent human check of the positive-limit proof.

= A conditional extension

Can we test just the limit $c=1$? We must still vary $A$: if $S=A$, adjoining $S$ changes nothing, yet deleting it leaves the empty set.

*Proposition 5.* Assume Fang's sampling estimates #bib(3), §§5–8, with the digits of Proposition~6. Fix $c>0$. Then $L(A∪S)=c$ for _every_ $A$ with $L(A)=c$ if and only if $s(n)=o(log n)$. For $L(S)=0$ we have
$ max_(L(A)=c) limsup_(n→∞) frac(r_(A∪S)(n),log n) = c+2σ. $

We need a basis of limit $c$ that forms very few pairs with the reflected blocks. Such mixed pairs caused the spikes in §2. Lemma 7 in Appendix C controls them here.

Fang's Lean proof follows his Appendix A, not the almost-sure estimates in his main text #bib(3), pp. 20–21. Proposition 5 and Lemma 7 are outside our formal proof. Neither is needed for Problem 66.

#pagebreak(weak: true)
= A basis for each positive limit

For $c>0$ we need _one_ set $A$ such that
$ r_(A)(n)=c log n + o(log n). $
The case $c=1$ answers Erdős's question. We outline the existence proof here. Appendix A gives the finite estimates and their Lean declarations.

== How often to choose an integer

There are $n+1$ possible ordered pairs at sum $n$. If both entries are of size comparable to $n$, choosing each with probability about $sqrt(log n \/ n)$ suggests a count of order $log n$. To get the constant right, replace the indicator of the set by a weight:
$ w(x)=sqrt((c log(x+2))/(π x)) quad (x≥1), quad w(0)=0. $
In $(w∗w)(n)=sum_(x=0)^n w(x)w(n-x)$ put $t=x\/n$. Away from the ends both logarithms are close to $log n$. After division by $c log n$ the sum approaches
$ 1/π integral_0^1 (dif t)/sqrt(t(1-t)) = 1. $
This explains the factor $π$. Appendix B bounds the two ends, where the approximation is not uniform.

== Sharing choices across sums

Getting the expected count right still leaves the problem of exceptional sums. Fang #bib(3) groups integers and tosses one coin per group. If two sums use exactly the same pairs of groups, with the same multiplicities, any choice of coins gives them equal counts.

Consider the units digit. Both $1+2$ and $6+7$ end in $3$, but only the second sends a carry to the next place. Give each allowed digit a label. For each target digit a table counts pairs by their labels and carry. Identical tables let us treat many targets together.

Proposition 6 in Appendix A.1 supplies digits with nearly equal table totals and few distinct tables. It also limits the number of pairs in each cell, so that one pair of labels cannot account for too much of the total.

The construction partitions each interval into shorter blocks called columns. Some groups of bits must form allowed digits. The remaining bits are free. Within a column, integers with the same free bits and digit labels share a coin. The estimates give successful choices on every finite stretch. By keeping a subsequence that eventually agrees at each position, we get one set that works for all large sums.

#colbreak()
= Formal verification and trust

#block[
  #set par(justify: false)
  Comparator checks the proofs in `Solution.lean` against the eleven statements in `Challenge.lean`. The names below belong to `Erdos66.Submission`. The counts are ordered. Lean assigns the ratio zero at $n=0,1$, which does not affect the limit.
]

#block(above: 9pt, below: 10pt, breakable: false)[
  #set text(size: 10pt)
  #set par(justify: false, leading: 0.5em)
  #table(
    columns: (auto, 1fr), stroke: none, inset: (x: 3pt, y: 4.5pt),
    table.hline(stroke: rule),
    table.header([*Lean name*], [*Assertion*]),
    table.hline(stroke: rule),
    [`limsup_bound`], [Theorem 1(a).],
    [`limsup_attained`], [Theorem 1(b), including $∞$.],
    [`stability`], [Corollary 3, (ii) $⇔$ (i).],
    [`zero_test`], [Corollary 3, (iii) $⇔$ (i).],
    [`sharp_bound`], [Lemma 2, including equality.],
    [`attainable`], [Exactly $c≥0$ occur, even with zero excluded.],
    [`erdos_66`], [Some nonzero limit occurs; the proof takes $c=1$.],
    [`prescribe`], [Every pattern on a set satisfying (i) is possible.],
    [`words`], [One set realizes all the words.],
    [`continuum`], [Without fixed words, bits at $b_k$ recover the index set.],
    [`words_continuum`], [Corollary 4, with fixed words and code bits at $3b_k$.],
    table.hline(stroke: rule),
  )
]

*What the proof uses.* Theorem 1 and Corollary 3 require no existence theorem. For positive limits we adapt #link(mathlab)[Fang's Lean code]. The MathLab notice marks 105 of 142 Lean files: 13,045 of 39,475 lines (33%), including edits. Parts of `PrescribedLimit.lean` also come from Fang.

The comparison allows `propext`, `Classical.choice` and `Quot.sound`. Proposition 6 is a step in `attainable`. Proposition 5 and Appendix C lie outside the comparison.

*Scope of the checks.* The Lean sources are unchanged from #link(repo + "/commit/" + checked)[commit `e1a5385`]. All eleven statements passed #link(preflight)[Palomar preflight 52021112185] there. Lean and NanoDa accepted the solution. The hosted con-ron check accepted 82,300 declarations. Appendix B gives the local commands.

The kernels check the formal proofs, not the prose or citations. We claim no priority for Problem 66 or for the criterion.

*Conclusion.* The powers of two give at most two representations of any integer on their own. With the right partners they give logarithmically many representations at infinitely many sums. This is why the stability test counts the available summands rather than the sums they already make.

#set page(columns: 1)
= AI use and review

#columns(2, gutter: 19pt)[
  #set par(justify: false)
  *Development.* AI agents developed the arguments, wrote Lean proofs, searched the literature and drafted the text and figures. In Antigravity, Gemini Helium explored approaches. Gemini 4 Neon coordinated the work, ran experiments and wrote proofs. Gemini 4 Carbon and Claude Opus 5.5 reviewed the arguments.

  In Oh My Pi, Claude Opus 5.5 and 5.6 worked on the schedule. GPT-6.3 Astra, GPT-6.2 Sol, GPT-6.1 Terra and Claude Opus 5.5 integrated the proofs and ran checks. The #link(repo)[repository] records token usage separately.
  #colbreak()
  *Review.* The AI reviewer Claude Opus 5.6 suggested counting both orders along a sequence attaining $σ$ and placing the code bits at $3b_k$. Its review of v1.3.0 was not independent of those suggestions. GPT-6.3 Astra read pages 1–3 of v1.3.0, revised the paper and checked the typeset text. GPT-6.2 Sol and Claude Opus 5.5 checked sources.

  #lead directed the project and reviewed an earlier draft. No human review of Theorem 1 in its present form, Proposition 5 or Appendix C is documented. We claim no independent human peer review.
]

#heading(numbering: none)[References]
#columns(2, gutter: 19pt)[
  #set text(size: 10.5pt)
  #set par(justify: false, leading: 0.56em)
  #set enum(numbering: "[1]", spacing: 8pt)
  + P. Erdős. #link("https://users.renyi.hu/~p_erdos/1956-17.pdf#page=5")[Problems and results in additive number theory]. _Colloque sur la théorie des nombres_, Bruxelles, 1955 (1956), 127–137, pp. 130–131, (6)–(7).
  + P. Erdős. #link("https://users.renyi.hu/~p_erdos/1980-03.pdf#page=10")[A survey of problems in combinatorial number theory]. _Ann. Discrete Math._ *6* (1980), 89–115, p. 98, (4).
  + C. Fang (MathLab). #link(fang)[Prescribed logarithmic limits for additive representations in Erdős problem 66]. 2026, Theorem 1, Proposition 4, §§4–8 and Appendix A. #link("https://doi.org/10.5281/zenodo.25121854")[doi:10.5281/zenodo.25121854]. #link("https://palomar-registry.org/entry?id=PALOMAR-2026-12-14-000045&version=1")[Palomar 000045, v1].
  + C. Fang. #link("https://hexagonmath.org/pdf/2612.01081v1#page=22")[Prescribed logarithmic counts for sums of two integers]. Hexagon 2612.01081v1 (2026), Corollary 8.5, p. 22.
  + Epoch AI. #link("https://github.com/epoch-research/LeanOpenProblems-results/blob/75414cedbdb671746455ce7c523c62e7677451d3/runs/erdos-gpt-6-astra-1000usd-t4aijzkukl7718bm/Erdos66.erdos_66/Submission/UnrestrictedRepairIncidenceExplore.lean#L23")[Incidence identity for unrestricted repair]. _LeanOpenProblems-results_, 75414ced, 2026.
  + P. Erdős and P. Tetali. #link("https://tetali.math.gatech.edu/PUBLIS/et.pdf#page=2")[Representations of integers as the sum of $k$ terms]. _Random Struct. Algorithms_ *1* (1990), 245–261, Theorem 1. #link("https://doi.org/10.1002/rsa.3240010302")[doi:10.1002/rsa.3240010302].
  + P. Erdős and A. Sárközy. #link("https://users.renyi.hu/~p_erdos/1985-24.pdf#page=2")[Problems and results on additive properties of general sequences. I]. _Pacific J. Math._ *118* (1985), 347–357, p. 348, (7)–(13). #link("https://doi.org/10.2140/pjm.1985.118.347")[doi:10.2140/pjm.1985.118.347].
  + G. Horváth. #link("https://real.mtak.hu/65700/")[An improvement of a theorem of Erdős and Sárközy]. _Pollack Periodica_ *2*, suppl. 1 (2007), 155–161. #link("https://doi.org/10.1556/Pollack.2.2007.S.14")[doi:10.1556/Pollack.2.2007.S.14].
  + C. Táfula. #link("https://arxiv.org/pdf/2405.01530v3#page=4")[Representation functions with prescribed rates of growth]. _Random Struct. Algorithms_ *69* (2026), e70088. #link("https://doi.org/10.1002/rsa.70088")[doi:10.1002/rsa.70088]. See arXiv:2405.01530v3, (1.1) and Conjecture 1.6.
  #colbreak()
  #set enum(start: 10)
  + A. Astronage. #link("https://hexagonmath.org/2612.00888v1")[A thin asymptotic basis with sublogarithmic representation function]. Hexagon 2612.00888v1 (2026), Theorem L.
  + JenW1N. #link("https://conjectures.io/results/dd63ba31-a22e-425a-a036-5f8318fd39ee")[Erdős problem 66]. Conjectures.io, 11 December 2026 UTC. See #link("https://github.com/conjectures-io/conjectures-tasks/blob/f5dab9b843c460bf946e0ec7b0e6ad2f2f739eb8/versions/fc-v2-erdos66-erdos-66-ece5b4c68f03624e4828ac43-formalized/source-metadata.json")[archived statement], #link("https://zenodo.org/records/25121854/files/README.md")[Fang's archived citation] and #link("https://github.com/plasma-ai/erdos/blob/14395a4a7365b2a9884b34bd8436f879cf6b9974/wiki/problems/additive_bases/E0066/claims/2026_12_11_jenw1n.md")[Plasma AI's account of the verification]. We have no copy of the verifier report.
  + Epoch AI. _LeanOpenProblems-results_, Erdős 66, 2026. #link("https://github.com/epoch-research/LeanOpenProblems-results/blob/bc034f995df7176a1a44199f665f936b18ea0d17/runs/bloom68-gpt62astra-swarm32/b68p-sw32-e66-b26qqi7ycqx1rjck/Erdos66.erdos_66/Submission/prover-9/Spec.lean")[GPT-6.2 Astra swarm, prover 9] and #link("https://github.com/epoch-research/LeanOpenProblems-results/blob/c8a4bc90c56fd3f2ba82e3d8ad41a67313ae0029/runs/erdos-gpt-6.3-astra_max-01a269b4-94cd-723a-b0c3-a95c32da48f7/Erdos66.erdos_66/Submission/Spec.lean")[GPT-6.3 Astra], `Spec.lean`.
  + J. Cilleruelo, I. Z. Ruzsa and C. Vinuesa. #link("https://arxiv.org/abs/0909.5024")[Generalized Sidon sets]. _Adv. Math._ *225* (2010), 2786–2807.
  + R. Shi and Y. Dong. #link("https://arxiv.org/abs/2607.20752")[An improved upper bound for colorings without symmetrically colored $k$-term arithmetic progressions]. arXiv:2607.20752 (2026), §§3–4.
  + P. Erdős and M. B. Nathanson. #link("https://users.renyi.hu/~p_erdos/1975-29.pdf#page=3")[Oscillations of bases for the natural numbers]. _Proc. Amer. Math. Soc._ *53* (1975), 253–258, Theorem 2.
  + P. Erdős and M. B. Nathanson. #link("https://matwbn.icm.edu.pl/ksiazki/aa/aa52/aa5246.pdf#page=4")[Additive bases with many representations]. _Acta Arith._ *52* (1989), 399–406, Theorem 4.
  + P. Erdős and M. B. Nathanson. #link("https://users.renyi.hu/~p_erdos/1979-25.pdf#page=12")[Systems of distinct representatives and minimal bases in additive number theory]. _Lecture Notes in Math._ *751* (1979), 89–107, Theorem 2.
  + D. Larsen and M. Larsen. #link("https://arxiv.org/pdf/2601.18507v1#page=1")[Robust additive bases without minimal subbases]. arXiv:2601.18507v1 (2026), Theorem 1.
  + C. Davis. #link("https://github.com/1337isnot1337/solved-conjectures/blob/66062219faab4da8203f4a34f30746acde3b7f36/research/erdos-66-logarithmic-bases/limit/README.md")[Erdős's logarithmic representation problem]. #link("https://itsdavis.com/solved-conjectures/results/erdos-66-logarithmic-bases/")[Solved conjectures], #link("https://github.com/1337isnot1337/solved-conjectures/issues/1382#issuecomment-7638780567")[11 December 2026]. See also #link("https://github.com/1337isnot1337/solved-conjectures/blob/6b9cd46b58c84d019b783ef72df67df69a0c9279/lean/Conjectures/LogBasisOneSided.lean")[`LogBasis.one_sided`] and the #link("https://itsdavis.com/solved-conjectures/docs/verification/shared-lean-20261218/#logbasisonesided")[Lean proof credits].
]

#pdf.attach("/erdos-66-lean.zip", read("/.lake/paper/erdos-66-lean.zip", encoding: none),
  mime-type: "application/zip", relationship: "supplement",
  description: "Complete Lean project, verification workflow, attribution, Typst paper and figures")
#set page(columns: 1, header: running([Appendix · The finite construction]))
#set heading(numbering: none)
#set par(justify: false, leading: 0.65em, spacing: 1em)
#let decl(file, line, name) = link(repo + "/blob/" + checked + "/Erdos66/" + file + ".lean#L" + str(line), raw(name))
#let pointers(..names) = block(above: 7pt, below: 11pt)[
  #set text(size: 9.5pt, fill: gray)
  #set par(leading: 0.38em, justify: false)
  #text(weight: "bold")[Lean] #h(2pt) #names.pos().join([#h(3pt)·#h(3pt)])
]
= Appendix A. From a digit table to a set <appendix>

The proof follows Fang #bib(3). It first chooses digits that make many sums behave alike. It then samples groups of integers, with one coin per group. The links below point to the Lean declarations in the attached sources.

== A.1. What a digit table records

#grid(columns: (1fr, 236pt), gutter: 15pt, [
  *A decimal example.* Label the digits $0,…,4$ low and $5,…,9$ high. To get a final $3$ with no incoming carry, the digits must add to $3$ or $13$. All four pairs summing to $3$ have two low labels. Of the six summing to $13$, four have two high labels. The remaining pairs are $(4,9)$ and $(9,4)$.

  The table has one matrix per outgoing carry. With rows and columns in the order low, high, we get
  $ M_0=mat(4,0;0,0), quad M_1=mat(0,1;1,4). $
  The subscripts give the carry to the next place.
], [
  #figure(
    plots.carries(),
    alt: "Four decimal digit pairs sum to 3 and six sum to 13. Within each quadrant the outgoing carry is constant at this target.",
    caption: [The dashed lines separate low and high digits. Within a quadrant the sums differ by less than ten, so the two labels and the last digit determine the carry.],
  )
])

Suppose we keep only low digits for the first summand and only high digits for the second. The top right entries tell us exactly what survives: no pair without a carry, and just $(4,9)$ with a carry. Keeping low digits on both sides would instead give four pairs at once. This concentration is what the construction must avoid.

*General radix.* Write $[0,b)={0,…,b-1}$. Give the allowed digits $D⊆[0,b)$ labels $τ:D→[0,b)$. For a target digit $v$, the table consists of both outgoing carries $e∈{0,1}$. Its cell $(α,β,e)$ counts ordered pairs $(x,y)∈D^2$ with
$ τ(x)=α, quad τ(y)=β, quad x+y=v+e b. $
Averaging the table totals over $v$ gives $μ=|D|^2 \/ b$, since each pair contributes to just one target.

*Proposition 6 (finite digits).* Fix $0<δ<1\/2$. There is a constant $C_δ≥1$ such that for every sufficiently large integer $b$ and every family of at most $(log b)^5$ test sets $E⊆[0,b)$, we can choose $D$ and $τ$ satisfying all the following conditions.

- We have $1≤μ≤C_δ$. Each table has total within $δ μ$ of $μ$.
- There are at most $b^δ$ distinct tables. Each cell has at most $2^96$ pairs. At most $δ μ$ pairs per table lie in cells with more than one pair.
- For either incoming carry $h∈{0,1}$, the labels and $v$ determine the outgoing carry in $x+y+h=v+e b$ whenever a pair exists.
- For each test $E$, target $v$ and label $α$ the two bounds below hold. Here $N_b(E,J;v)$ counts ordered pairs in $E×J$ with sum $v$ modulo $b$, $D_α={x∈D:τ(x)=α}$ and $H_b=ceil(exp((log b) \/ (log log b)^2))$.

$ N_(b)(E,D;v) ≤ C_(δ)(log b)^3 (1+frac(|E|,sqrt(b))), quad
  N_(b)(E,D_α;v) ≤ 20(log log b)^2+frac(20|E|,sqrt(b) H_b). $

The first test limits the number of partners a set of earlier digits can find. The second does so within one label class. Its extra factor $H_b$ in the denominator limits the effect of a single coin.

The decimal example illustrates the definitions but fails the second condition. With all ten digits allowed, $μ=10$. Eight pairs lie in cells of multiplicity four, whereas $δ μ<5$.
#pointers(decl("Fang/Factory", 18, "Digit.FiniteInput"), decl("Fang/DigitsTileBounds", 34, "Tile.Good"), decl("Oracle/Transfer", 388, "Oracle.finite_digit"))

#pagebreak()
== A.2. What changes in the finite construction?

Both constructions use sixteen planes, store parabola indices as digits and translate using earlier coordinates #bib(3, 10, 13, 14). Fang puts sixteen class indices first, then a buffer and 32 coordinates. We put the coordinates first and give _every_ place a filler. One carry calculation serves all 48 places. The price is a weaker cell bound, $2^96$ instead of $2^16$.

#figure(
  plots.layouts(),
  alt: "Fang puts 16 class indices and a buffer before the 32 coordinates. The variant puts the coordinates first and adds fillers to each of the 16 class places.",
  caption: [One box per place, from least to most significant. A gray strip marks an unrestricted filler within a place. Widths count places, not bits.],
)

*Plane sums.* On plane $i$ over the field of prime order $p$, the $m_i$ classes $F_(i,a)$ are punctured parabolas with extra points on the vertical axis. For every point sum $z∈𝔽_p^2$ and class sum $g$ modulo $m_i$, the quantity
$ sum_(a+a'≡g mod m_i) |{(u,u')∈F_(i,a)×F_(i,a') : u+u'=z}| $
differs from $m_i$ by at most $8sqrt(m_i log m_i)+6$. A single ordered class pair contributes at most six. When the parabola equations have two ordinary solutions, their normalized first coordinates are symmetric about a common center. Coloring by layered norms limits how often these two coordinates receive the same color. It need not separate every pair.
#pointers(decl("Planes/Classes", 15, "patchedClass"), decl("Planes/Collisions", 303, "singlePlane_collision_bound"), decl("Planes/Collisions", 616, "multiPlane_ap_color_realization"))

*Places and carries.* A place of base $a$ stores $r+a j$ with $0≤r<a$ and $0≤j<f$. The period is #box[$Π=(p f)^32 product_(i=1)^16 (m_i f)$]. The filler transition counts sum to between $f-1$ and $f+1$. With the first label fixed there are at most $2^49$ carry patterns and six continuations per plane, giving #box[$2^49·6^16≤2^96$]. This bounds a whole row for one first label. Fang's $2^16$ bounds a cell with both labels fixed.
#pointers(decl("Digits/Buffers", 1138, "classBufferedBlock48_props"), decl("Digits/Labels", 449, "block48_label_multiplicity"))

== A.3. Repeating the block and refining labels

*Arbitrary radix.* Repeat the period and stop at $b$. A prime in a prescribed progression keeps the number $J_0=floor(b \/ Π)$ of complete copies between two large constants depending only on $δ$. The two carries split the first digit into $[0,v]$ and $(v,b)$. Between them they contain at least $J_0-1$ full periods and meet at most $J_0+2$ full or partial periods. The proof bounds pairs at copy and filler boundaries separately from color collisions. It counts the whole mass in repeated cells, not just the excess over one pair per cell.
#pointers(decl("Digits/Periodic", 18, "ap_prime_select_48block"), decl("Digits/Cyclic", 568, "periodic_lift_cycConv_bounds"), decl("Oracle/Rows", 850, "rejected_le"))

*Why there are few tables.* The label of a digit records the copy, the half of $[0,b)$, the fillers, class indices and plane colors. To recover the table at a target, follow a tree of possible partial solutions, one plane per level. Record carry choices, class and color pairs, and the comparisons needed at the two cutoffs $b$ and $ceil(b\/2)$. This determines multiplicities, even in the final incomplete copy.

At level $i$ there are $O(product_(j≤i)(2m_j))$ nodes. Put $k_i=ceil(m_i^(3\/4))$. The log of the palette size is at most $O(1)+(2\/k_i^2)log p$. Once earlier sizes are fixed, $m_i\/k_i^2$ tends to zero as $m_i$ grows. Choosing the $m_i$ successively large makes the coefficient of $log p$ in the log of the record count as small as needed.
#pointers(decl("Digits/Labels", 1063, "block48_labeledTree_list_count"), decl("Arithmetic/Parameters", 160, "hierarchical_plane_params"))

*One choice for all tests.* A linear change of coordinates and successive translations give the first bound of A.1. Each translation depends only on the preceding planes, so we can count both endpoints plane by plane. Splitting each label into smaller classes gives the second bound. The proof reserves part of the $b^δ$ allowance for the extra tables this split creates.
#pointers(decl("Projection/Translations", 951, "weighted_projection_prefix_translation"), decl("Digits/Refinement", 258, "randomHash_exists_weighted_cap"), decl("Oracle/Construction", 315, "strong"), decl("Oracle/Transfer", 337, "to_finite_input"))

#pagebreak()
== A.4. How the sampling probabilities cancel the digit densities

*Intervals and coins.* Divide the tail into stages $I_j=[X_j,X_(j+1))$ with $X_(j+1) \/ X_j → ∞$. Each stage consists of columns of length $Q_j$, a power of two. Some groups of bits in a column must form allowed digits. The rest are free. In a column starting at $z$, group the eligible integers by their free bits and labels. Select each group, or _key_, with probability $w(z) \/ ρ_j$, where $ρ_j$ is the eligible fraction. Different keys use independent coins. The expected number selected in the column is $Q_j w(z)$.

The probability is at most one once we start sufficiently late. Indeed $ρ_j≥1\/sqrt(Q_j)$, while the schedule gives $Q_j log X_j=o(X_j)$. Thus $w(z) \/ ρ_j$ tends to zero uniformly for $z≥X_j$.
#pointers(decl("Fang/Timing", 42, "schedule_exists"), decl("Fang/Experiment", 51, "Experiment.selected"), decl("Fang/ExperimentProb", 37, "Experiment.prob"), decl("Fang/Bernoulli", 53, "bernoulli_law"))

*Aligning the digits.* Within a column there are $a$ lower groups of bits, one free group and $2r$ upper groups. Each lower group consists of one or two restricted digits and each upper group of one. Lean measures the partition by $d=a+1+r$. Before two digits merge into one restricted digit, their bits spend a stage unrestricted. Thus adjacent stages align: either both read the same restriction or at least one side is free. A later boundary never cuts an earlier restricted digit.
#pointers(decl("Fang/Grid", 30, "Grid.d"), decl("Fang/GridChange", 59, "Valid.align"), decl("Fang/GridChange", 89, "earlier_edges"), decl("Fang/GridBudget", 69, "match_pair"))

*Why both carries matter.* For stages $i=j$ or $i=j-1$, express both sides in columns of length $Q_j$ without changing the keys or their probabilities. Write the two summands as $z+x$ and $z'+y$, with column starts $z,z'$ and $0≤x,y<Q_j$. For $n=t Q_j+v$, $0≤v<Q_j$, we need
$ x+y=v+e Q_j, quad z+z'=(t-e)Q_j, quad e∈{0,1}. $
Fixing $z$ leaves two adjacent possibilities for $z'$. The two columns have nearly equal weights. At most two boundary rows have just one partner. In the other contributing rows, composing the tables gives approximately $Q_j ρ_i ρ_j$ eligible pairs of low parts across both carries.

For distinct keys the selection probabilities multiply. Using one representative partner weight for the two adjacent columns, the main term is
$ (Q_j ρ_i ρ_j) frac(w(z),ρ_i) frac(w(z'),ρ_j) = Q_j w(z) w(z'). $
The restrictions have disappeared from this expression. If both entries use the same key with probability $p$, the selection probability is $p$, not $p^2$. The proof estimates that contribution separately.
#pointers(decl("Fang/DigitsMean", 136, "Flat.row_error"), decl("Fang/DigitsColumns", 50, "one_partner_card"), decl("Fang/DigitsEstimate", 124, "estimate_error"))

== A.5. Controlling all targets in one sample

*Same or adjacent stages.* Two ordinary tables, at $v$ and $v-1$ modulo the radix, and a flag for $v=0$ handle both incoming carries. At fixed target and carry, the column pairs with smaller index first share no column. For a self-count, double their contribution and handle the one possible equal-column pair separately. Even distinct integers in that column may share a key.

Keep a column pair's weight when exactly one distinct pair of keys is selected, then bound the cost of the other outcomes. With $d$ from the earlier stage, at most $16d$ common restricted digits contribute a factor of at most $2^96$ each. The resulting cap $G=2^(1536d)$ requires the small digit tolerance $exp(-G^2) \/ 4$. The schedule waits until the digits are wide enough for this tolerance.
#pointers(decl("Fang/DigitsRecords", 98, "card_graphs_le_rows"), decl("Fang/DigitsColumns", 64, "columns_disjoint"), decl("Fang/DigitsOrientation", 105, "conv_self"), decl("Fang/DigitsFiniteTail", 101, "NearData.Sized.simultaneous"), decl("Fang/ExperimentNear", 43, "Experiment.near"))

*Distant stages.* For a new restriction, test the earlier supports projected onto its bits, both with earlier free bits varying and with them set to zero. Also test a short initial interval. At a given sum, group pairs from $[0,X_j)×I_(j+1)$ by their two keys. Treat repeated pairs as one edge with its multiplicity. Many selected edges force either many disjoint edges or many edges at one vertex. The tests in A.1 bound the multiplicities. Very small first entries are estimated separately.
#pointers(decl("Fang/Supply", 34, "tests_budget"), decl("Fang/Supply", 94, "test_earlier"), decl("Fang/RemoteBands", 43, "Remote.Rectangle"), decl("Fang/GraphStar", 91, "many_edges_le"), decl("Fang/RemoteFar", 36, "Experiment.far"))

#pagebreak()
== A.6. One infinite set from finite samples

A different set for each finite interval would not answer Erdős's question. A successful sample for a longer interval need not extend the earlier one. The point is that we can choose the error tolerances before we decide where to stop.

*Requirements at stage $j$.* For every sum, compare the count within $I_(j+1)$ and the count between $I_j$ and $I_(j+1)$ with the corresponding weighted sums. Allow each an error at most $ε log X_(j+1)$. Also require that the actual count between $[0,X_j)$ and $I_(j+1)$, in one order, is at most the same bound. For each fixed $ε>0$ and all sufficiently late $j$, the probability that any requirement at $j$ fails is at most $2^(-j) \/ 4$, uniformly in the final stage sampled.

*Keeping the tolerances fixed across samples.* For each integer $m≥1$ choose a threshold $J_m$ beyond which the probability bound holds for $ε=1\/m$. Increase the thresholds if necessary so that they are strictly increasing. Use tolerance $1\/m$ throughout $J_m≤j<J_(m+1)$. These tolerances tend to zero. At any finite stopping point the probability of even one failure from $J_1$ onwards is at most
$ sum_(j≥J_1) 2^(-j) \/ 4 ≤ 1\/2. $
Thus there is a successful sample for every stopping point.

*Passing to a limit.* Choose one such sample at each stopping point, putting zeros beyond its end. Infinitely many samples agree at position $0$. Among those, infinitely many agree at position $1$, and so on. The successive decisions define a set $A$. For any fixed $j≥J_1$, its requirements read only positions below $X_(j+2)$. Some sample extending past that stage agrees with $A$ on this entire prefix. Hence $A$ meets the requirements at $j$. This is the compactness argument in the Lean proof.
#pointers(decl("Fang/FullTail", 15, "StageGood"), decl("Fang/ExperimentLimit", 18, "Experiment.all_errors"), decl("Fang/Compact", 49, "exists_finite_horizon"), decl("Compactness", 45, "exists_set_forall_ge_of_local_finite_approx"))

== A.7. Why two stages suffice

#grid(columns: (241pt, 1fr), gutter: 15pt, [
  #figure(
    plots.stage-pairs(),
    alt: "Rows and columns group the two summands by stage. Both cannot precede stage j minus one. The two diagonal cells are self-counts. Pairs in neighboring stages and more distant pairs each occur in both orders.",
    caption: [Partition of the ordered pairs when $n∈I_j$ and $2X_(j-1)≤n$. Dashes mark the excluded square. The cells need not all contribute at a given $n$.],
  )
], [
  For large $n∈I_j$ we have $2X_(j-1)≤n$, so the larger summand belongs to $I_j$ or $I_(j-1)$. For each of these stages take its self-count, twice the count against its predecessor and twice the count against all earlier stages.

  The distant model terms have a summand below $X_(j-1)$, so Appendix B bounds them by $o(log n)$. The corresponding actual count is small by A.6. The factors of two in the other cells account for the two orders of the summands.
])

For any $ε>0$, once both tolerances are at most $ε$, the error from the three requirements at each stage is at most $(1+2+2)ε log n$. Summing over the two stages and restoring the distant model terms gives
$ |r_(A)(n)-(w∗w)(n)| ≤ 10ε log n + o(log n). $
As $ε$ is arbitrary and $(w∗w)(n)∼c log n$ by Appendix B, we obtain $L(A)=c$ along all integers.#square
#pointers(decl("Fang/Blocks", 90, "full_tail_identity"), decl("Fang/FullTail", 76, "tail_estimate"), decl("PrescribedLimit", 101, "prescribed_sumRep_limit"))

#set page(header: running([Appendix · Convolution and reproduction]))
= Appendix B. The ends of the convolution

Squaring the generating series $(1-z)^(-1\/2)$ gives $(1-z)^(-1)$. Comparing coefficients yields
$ u_k=frac(binom(2k,k),4^k), quad sum_(k=0)^n u_k u_(n-k) = 1. $
Lean uses the coefficient recurrence directly. The large terms at the two ends explain why an ordinary Riemann sum argument on the full interval would need justification.

#figure(
  plots.endpoints(),
  alt: "The 65 terms are symmetric. The outermost terms are largest. Shading identifies the first and last eight terms.",
  caption: [Comparison weights for $n=64$, not sampled counts. The middle interval $8≤k≤56$ includes both boundary points.],
) <endpoints>

#columns(2, gutter: 19pt)[
  #set par(justify: true)
  *Lower bound.* Wallis bounds give, for $k≥1$,
  $ frac(1,sqrt(π(k+1\/2))) ≤ u_k ≤ frac(1,sqrt(π k)). $
  On $α n≤k≤(1-α)n$, with $0<α<1\/2$, the product $w(k)w(n-k)$ is at least $c log(α n) u_k u_(n-k)$ for large $n$. The comparison mass at each omitted end is at most
  $ frac(1,sqrt(π n)) + frac(2,π) sqrt(frac(α,1-α)), $
  by separating $k=0$ and summing $1\/sqrt(k)$. First send $n$ to infinity, then $α$ to zero.
  #colbreak()
  *Upper bound.* Fix an integer $K≥1$. When both indices are at least $K$, the product $1 \/ (π sqrt(k(n-k)))$ is at most $(1+1\/(2K))u_k u_(n-k)$. At the ends, use $k(n-k)≥n-1$ for $1≤k<n$. Thus
  $ frac((w∗w)(n), c log(n+2)) ≤ 1+frac(1,2K)+frac(2K,π sqrt(n-1)). $
  Send $n$ and then $K$ to infinity. Together the estimates give $(w∗w)(n)∼c log n$.
]

*The moving cutoff in A.7.* For $0<m<n$ the sum over $0≤k<m$ is at most #box[$(2c\/π) log(n+2) sqrt(m\/(n-m))$], since $n-k≥n-m$ and $sum_(1≤k<m) k^(-1\/2)≤2sqrt(m)$. For $m≤X_j$ and $n≥X_(j+1)$ this is $o(log n)$ uniformly, by the gaps between stages.
#pointers(decl("Analysis/Wallis", 297, "centralBinomNormSelfConv"), decl("Analysis/Convolution", 654, "weightedConvTendsto"), decl("Fang/Endpoint", 53, "ideal_pair_uniform"))

== Reproducing the checks and figures

#columns(2, gutter: 19pt)[
  The attached `erdos-66-lean.zip` contains every Lean file, the manifest, licences, verification workflow and Typst sources. Extract it with `pdfdetach -saveall erdos-66.pdf` or use the #link(repo)[public repository]. Run `python3 paper/build.py` with Typst 0.15.1 to regenerate the paper.
  #colbreak()
  With Lean 4.37.1 run `lake exe cache get` and `lake build`. On Linux with Bubblewrap the local comparison uses Lean and NanoDa:
  #block(above: 4pt, below: 5pt)[
    #text(size: 9pt)[`export PATH="$(lean --print-prefix)/bin:$PATH"`\
      `lake comparator --config comparator.json`]
  ]
  The hosted #link(repo + "/blob/" + checked + "/.github/workflows/palomar.yml")[workflow] also runs con-ron: #link(preflight)[run 52021112185] at #link(repo + "/commit/" + checked)[`e1a5385`]. The eleven `sorry` terms belong to `Challenge.lean` alone.
]
#v(6pt)
#text(size: 9pt, fill: gray)[Supplement SHA-256 #h(4pt) #raw(sys.inputs.at("source-digest"))]

#set page(header: running([Appendix · Testing one positive limit]))
= Appendix C. Testing a fixed positive limit

*Scope.* We use Proposition 6 for the digits. We assume the almost-sure estimates (15) and (21) of Fang #bib(3), §§5–8, for his main-text schedule with these digits. They control pairs from nearby and distant stages, respectively. Neither the application of those estimates nor the argument below is part of the kernel checks.

== C.1. The mixed count we need

Write $r_(C,W)(n)$ for the number of pairs in $C×W$ with sum $n$, in this order only. We will take $W=V$ or $W=V∪R$, with $V⊆S$ and $R$ the reflected set of §2.

*Lemma 7.* Fix $c>0$ and a set $W$ with
$ |W∩[0,x]| = O(log(x+3) log log(x+3)). $ <growth>
There is a set $C$ disjoint from $W$ such that $L(C)=c$ and $r_(C,W)(n)=o(log n)$.

*Deduction of Proposition 5.* Suppose $σ>0$. Choose $V⊆S$ with the growth bound in Lemma~7 and the same normalized prefix upper limit $σ$. For finite $σ$ take $V=S$. For $σ=∞$ scan $S$ in order and keep $x$ if the number kept so far is below $floor(log(x+3)log log(x+3))$. This increasing cap gives the bound. Infinitely many skips give infinite upper limit since the count meets the cap at each skip. Finitely many skips do not change $σ$.

If $r_(V)(n) \/ log n$ does not tend to zero, apply Lemma 7 with $W=V$. Disjointness gives
$ r_(C∪S)(n) ≥ r_(C)(n) + r_(V)(n). $
The upper limit after division by $log n$ is strictly larger than $c$. This already disproves preservation at level $c$.

Otherwise $L(V)=0$. Apply Theorem 1(b) to $V$, using the reflected set $R$ of §2. For $q_k≤n<q_(k+1)$ with $k≥1$, earlier blocks contain at most $2q_(k-1)+1$ points and the current block contains $|V∩[0,q_k]|$. Later blocks lie above $n$. Thus $W=V∪R$ still satisfies the growth bound, since the spacing in §2 gives
$ |W∩[0,n]| ≤ 2 |V∩[0,n]| + (log n) \/ (2k). $
Apply Lemma 7 to this $W$ and set $A=C∪R$. Now
$ 0 ≤ r_(A)(n)-r_(C)(n) = 2r_(C,R)(n)+r_(R)(n) = o(log n), $
so $L(A)=c$. On adjoining $S$, disjointness gives $r_(A∪S)≥r_(C)+r_(V∪R)$. Hence the normalized upper limit is at least $c+2σ$, and Theorem 1(a) gives equality. When $L(S)=0$ this second case always applies, since $V⊆S$. When $σ=0$, Corollary 3 gives preservation and Fang's theorem supplies a starting set. This proves both assertions assuming Lemma 7.#square

== C.2. Extra tests in Fang's construction

Here $d$ counts stages in Fang's main text, not the grid parameter of A.4. In epoch $k$ put $U=2^k$. The $d$ stages partition $[2^U,2^(2U))$, with $d→∞$ and $d=O(log log U)$. Each stage uses at most $4d$ restricted digits, each of radix $b$ with $Y=log b$ comparable to $U\/d$. A key fixes all free bits, including the top bits, and a label at every restriction. Distinct keys use independent coins with probabilities at most $exp(-κ U\/d)$ for some fixed $κ>0$ by #bib(3), §5.3, (14).

At the creation of a restriction in a stage starting at $X_j$, Fang's §5.2 uses at most $2 log_2 X_j+1=O(U)$ tests. We add $O(Y^4)$ tests from C.3. Since $U=O(d Y)$, the total is below $Y^5$ for large radices. Choose all restrictions before sampling, starting late enough to meet the thresholds of Proposition 6 as in #bib(3), §5.1.

*Why the larger cell bound suffices.* Proposition 6 gives (3)–(6) of #bib(3) and the same carry and repeated-pair bounds. Only the cell bound changes, from $2^16$ to $2^96$. For two fixed keys and a fixed sum, a free digit determines its partner once the incoming carry is known. Each common restriction fixes the outgoing carry and allows at most $2^96$ pairs. Thus in Fang's §6.2 we may take $G=(2^96)^(4d)=2^(384d)$, with at most $2G$ after combining orders in one column.

Write $u=log X_j$ and $δ_*=exp(-exp((d\/4)^3))$. Fang's (12) allows any fixed coefficient in the exponent: $G=u^(o(1))$ and $log(1\/δ_*) \/ G → ∞$. Thus the discarded weight $O(G u^(3\/5))$ is $o(u)$ and the tail bound for large weights in his §6.3 remains summable. His §7 uses no cell bound. With (15) and (21), his §8 gives $L(C)=c$ almost surely.

#pagebreak()
== C.3. How many candidates can share a coin?

We show that each key has at most $P\/sqrt(U)$ candidates for all large epochs and dyadic $U≤P≤2^(3U)$. Put $W_P=W∩[0,2^P]$. A candidate for a fixed sum $n$ is an eligible $x$ in the key with $n-x∈W_P$.

For each new restriction, use every power of two $1≤P≤2^(3Y^2)$. Project $W_P$ onto the digit's bits, padding with zeros. Let $ν_z$ count the elements projecting to $z$. Supply the heavy set and all nonempty light groups
$ E_*={z:ν_z>P\/Y^3}, quad E_ℓ={z:2^ℓ≤ν_z<2^(ℓ+1), ν_z≤P\/Y^3} quad (ℓ≥0). $
There are $O(Y^2)$ choices of $P$. Since $|W_P|=O(P log(2P))$, each needs $O(Y^2)$ groups. This proves the claimed budget. The tests use only $W$, the bit positions and the radix. While the restriction is in use, $Y^2≥U$ for large epochs, so the tests cover every required $P$.

Fix a stage, key, sum $n$ and scale $P$ in the stated range. At each restriction the key fixes the label of $x$. For any supplied set $E$ of possible digits of $n-x$, the second bound of A.1 leaves at most
$ O((log Y)^2+|E|\/sqrt(b)) $
possible digit pairs. We allow both incoming carries and drop the factor $H_b$ in the denominator.

*All digits heavy.* We have $|W_P|=O(P Y^2)$, hence $|E_*|=O(Y^5)$. The last estimate leaves $O((log Y)^2)$ possible digits of $x$ per restriction. The key fixes its free bits. Thus at most $exp(O((log log U)^2))=U^(o(1))=o(P\/sqrt(U))$ candidates are heavy at every restriction.

*At least one digit light.* At one restriction multiply the estimate for $E_ℓ$ by $2^(ℓ+1)$, since each projected digit stands for at most that many partners and each partner fixes $x$. Sum over $ℓ$. The geometric sum and $sum_ℓ 2^ℓ |E_ℓ|≤|W_P|$ give
$ O(frac(P(log Y)^2,Y^3)+frac(P Y^2,sqrt(b))). $
Summing over at most $4d$ restrictions still gives $o(P\/sqrt(U))$, since $Y$ is comparable to $U\/d$. This proves the bound uniformly in the key, sum and scale.

== C.4. Sampling and summing the errors

Let $Z$ count the selected candidates at this stage for fixed $P,n$, over all keys. Write $Z sqrt(U) \/ P=sum_i a_i ξ_i$ with independent Bernoulli variables $ξ_i$, where $a_i$ is the number of candidates in key $i$ times $sqrt(U)\/P$. Thus $0≤a_i≤1$. Each partner fixes $x$, so $sum_i a_i≤|W_P|sqrt(U)\/P=O(U^(3\/2))$. For $λ=κ U\/(2d)$ convexity gives $exp(λ a_i)-1≤a_(i)(exp(λ)-1)$. Independence and $log(1+x)≤x$ for $x≥0$ yield
$ log 𝔼 exp(λ Z sqrt(U)\/P) ≤ (exp(λ)-1) exp(-κ U\/d) sum_i a_i = o(1). $
Markov's inequality gives $"Pr"(Z>P U^(-1\/4)) ≤ exp(-Ω(U^(5\/4)\/d))$. At most $2^(2U)|W_P|=exp(O(U))$ targets can occur: each is a sum of a stage position and a point of $W_P$. Since $U^(1\/4)\/d→∞$, the probabilities are summable over these targets, the $O(U)$ choices of $P$, the $d$ stages and the epochs. If $P>2^(3U)$, a whole stage has at most $2^(2U)<P U^(-1\/4)$ positions.

By Borel–Cantelli the bound holds simultaneously in all sufficiently late epochs, almost surely. For each large $n$ take the least power of two $P≥log_2 n$. Then $P<2 log_2 n$ and every possible partner belongs to $W_P$. Only epochs with $U≤P$ contribute. Write $d_k$ for the number of stages in epoch $k$. For every sufficiently late starting epoch $k_0$,
$ frac(r_(C,W)(n),P) ≤ frac(2^(2^(k_0)), P) + sum_(k≥k_0) d_k 2^(-k\/4). $
The first term counts at most one partner per $x<2^(2^(k_0))$. Let $n$ tend to infinity and then $k_0$ to infinity. The series converges, so $r_(C,W)(n)=o(log n)$.

On the same probability-one event $L(C)=c$. Delete $C∩W$ from $C$: at most $2r_(C,W)(n)$ pairs are lost, and the mixed count cannot increase. This proves Lemma 7.#square

#context {
  let body = counter(page).at(<appendix>).first() - 1
  assert(body <= 7, message: "The main text exceeds seven pages.")
  assert(counter(page).final().first() - body <= 10, message: "The appendix exceeds ten pages.")
}

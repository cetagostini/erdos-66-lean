#import "figures.typ" as plots
#let title = [Sharp stability of logarithmic representation limits]
#let disclosure = [AI-generated mathematics and exposition; formal proofs checked in Lean 4.]
#let lead = "Carlos Trujillo"
#let repo = "https://github.com/cetagostini/erdos-66-lean"
#let checked = "abf40cd77340afbe0b5b82a7f5709916abb9b60a"
#let preflight = repo + "/actions/runs/52019109406"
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
#set par(justify: true, leading: 0.62em, spacing: 0.92em)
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
    #text(size: 20pt, weight: "bold")[#title]
    #v(3pt)
    #text(size: 12.2pt, style: "italic")[Erdős Problem 66 and a formalization in Lean 4]
    #v(4pt)
    #text(size: 10.6pt, fill: ink)[#disclosure]
    #v(2pt)
    #text(size: 10pt)[_Project lead and internal reviewer:_ #lead #h(7pt) · #h(7pt) December 2026]
  ]
  #v(6pt)
  #block(inset: (x: 13pt))[
    #set align(left)
    #set text(size: 10.5pt)
    *Abstract.* For $A ⊆ ℕ$ let $r_(A)(n)$ count ordered pairs in $A^2$ with sum $n$. Arbitrary changes on $S$ preserve every finite limit of $r_(A)(n) \/ log n$ exactly when $s(n)=|S ∩ [0,n]|=o(log n)$. It suffices to test whether adjoining $S$ preserves the limit zero. If $S$ itself has limit zero, the largest upper limit attainable by adjoining $S$ to a set of limit zero is twice the upper limit of $s(n) \/ log n$. Together with Chengyi Fang's prescribed-limit theorem, the criterion gives continuum many sets for each limit $c≥0$, even after fixing arbitrary binary words at specified positions. Lean 4 verifies the sharp bound, its attainment, the criterion and this consequence.
  ]
  #v(5pt)
  #line(length: 100%, stroke: rule)
]

= Introduction

Which positions in a set of integers can we change without disturbing its representation limit? For $A ⊆ ℕ={0,1,2,…}$ put
$ r_(A)(n) = |{(x,y)∈A^2 : x+y=n}|. $
For $A={2,5,8}$ the sum $10$ occurs three times: $(2,8)$, $(8,2)$ and $(5,5)$. Write $L(A)=c$ if $r_(A)(n) \/ log n → c∈ℝ$ through _all_ integers $n≥2$. We use natural logarithms.

Changing one position affects at most two pairs at any sum. The difficulty is to make many changes matter at the same sum, infinitely often, while keeping the starting set's own count small.

*Theorem 1.* Let $S⊆ℕ$, $s(n)=|S∩[0,n]|$ and
$ σ=limsup_(n→∞) frac(s(n),log n) ∈ [0,∞]. $
(a) If $A$ and $B$ agree outside $S$, then
$ limsup_(n→∞) frac(|r_(A)(n)-r_(B)(n)|, log n) ≤ 2σ. $
(b) If $L(S)=0$, some $R$ with $L(R)=0$ satisfies
$ limsup_(n→∞) frac(r_(R∪S)(n), log n) = 2σ. $

The upper limit in (b) can be infinite: the quotient then grows without bound along a subsequence. We do not assert that it tends to infinity.

Thus $s(n)=o(log n)$ is necessary as well as sufficient for preserving every finite limit. If $σ>0$, adjoining $S$ either spoils the zero limit of the empty set or spoils that of the set $R$ in (b).

#colbreak()
== Erdős's question and previous work

Erdős #bib(1) reported that a random set gives a nonzero limit outside a set of sums of density zero. He asked whether one could dispense with the exceptions, and later asked for limit one #bib(2). Erdős and Tetali #bib(6) proved two-sided logarithmic bounds for each fixed number of summands $h≥2$. They count strictly increasing tuples. For $h=2$ we double their count and add the possible diagonal.

How small can the error be? For $c>0$, Erdős and Sárközy #bib(7) ruled out root-mean-square error $o(sqrt(log N))$ about $c log n$ over $n≤N$. Horváth #bib(8) sharpened the pointwise obstruction to
$ limsup_(n→∞) frac(|r_(A)(n)-c log n|,sqrt(c log n)) ≥ 1. $
Both results leave room for error $o(log n)$.

Fang #bib(3) proved that every $c>0$ occurs. For #box[$0<c<1$] his sets represent every large integer but contradict Táfula's Conjecture 1.6 #bib(9). For two summands with coefficients one, it predicts an upper limit of at least one for every such basis. Astronage #bib(10) gave a basis with limit zero.

Fang reports JenW1N's Lean verification of the nonzero-limit question on 11 December 2026 #bib(11). Epoch AI's proofs give $1\/4$ and $1$ #bib(12). We claim no priority for Problem 66 or for the criterion.

Theorem 1 uses no existence theorem. For positive limits we reuse #link(mathlab)[Fang's Lean code]. In #link(repo + "/tree/v1.2.0")[v1.2.0], 105 of 141 Lean files bore the MathLab adaptation notice: 13,045 of 39,165 lines. The same 105 files account for 33% of this edition. These totals count whole files, including edits. Parts of `PrescribedLimit.lean` also come from Fang.

#pagebreak(weak: true)
= Proof of stability

== Counting the affected pairs

*Lemma 2.* If $A$ and $B$ agree outside $S$, then
$ |r_(A)(n)-r_(B)(n)| ≤ 2s(n)-r_(S)(n). $
Equality holds for $A=ℕ$ and $B=ℕ∖S$ at every $n$.

_Proof._ In the list $(x,n-x)$, $0≤x≤n$, a pair can change only if its first or second entry lies in $S$. Each condition picks out $s(n)$ pairs. The overlap consists of the $r_(S)(n)$ pairs in $S^2$. Deleting $S$ from $ℕ$ loses exactly this union of lists.#square

#figure(
  plots.affected(),
  alt: "The eleven pairs summing to ten are columns. The marked entries are 2, 5, 8 and 9. Removing them loses the columns starting at 1, 2, 5, 8 and 9.",
  caption: [Delete $S={2,5,8,9}$ at sum $10$. Three columns have both entries marked, so $2·4-3=5$ pairs disappear.],
) <deletion>

Divide by $log n$ and take upper limits to get (a). Epoch's incidence identity #bib(5) gives the finite equality case. Fang #bib(4), Corollary 8.5, counts affected pairs in aggregate for a different repair problem.

The equality case starts from $ℕ$, where the quotient tends to infinity. For (b) we need a starting set with limit zero.

== Reflecting a prefix

Assume $L(S)=0$. If $σ=0$, take $R=∅$. Otherwise, for each chosen $q$ give every $x∈S∩[0,q]$ a partner at the same sum $2q$. Put
$ F(q)={2q-x:x∈S, x≤q}⊆[q,2q]. $

#figure(
  plots.reflection(),
  alt: "Reflecting 1, 4 and 8 about 10 gives 19, 16 and 12. Each arc joins a pair with sum 20.",
  caption: [Three original points and their reflections give six ordered pairs. A point at $q$ would add just one.],
) <reflection>

#colbreak()
*Separating the blocks.* We have
$ M(q) := max_(0≤m≤4q) r_(S)(m) = o(log q). $
Indeed, given $ε>0$, all sufficiently large $m≤4q$ have $r_(S)(m)≤ε log(4q)$. The finitely many smaller counts stay bounded as $q$ grows.

Start with $q_0=4$. From a sequence along which $s(q) \/ log q → σ$, choose increasing $q_k$ so far apart that for each $k≥1$,
$ 2(2q_(k-1)+1) ≤ frac(log q_k,k), quad M(q_k) ≤ frac(log q_k,k). $
The left side of the first inequality is fixed before we choose $q_k$. The estimate on $M$ gives the second. We impose neither condition on the seed $q_0$. Put
$ R=union.big_(k≥0) F(q_k). $

#figure(
  plots.blocks(),
  alt: "S consists of all powers of two. Three reflected blocks on a broken base-two log axis each span one unit. At the right ends the guaranteed ratios for the union approach two over log two.",
  caption: [Take $S={2^j:j≥0}$ and $q_k=2^(m_k)$. The strips show $R$ for $m_k=2,32,2^36$; breaks omit the gaps. Marks near the right ends merge. Bars give lower bounds for $r_(R∪S)(2q_k) \/ log(2q_k)$, not for $R$ alone.],
) <blocks>

*Why $L(R)=0$.* Let $q_k≤n<q_(k+1)$, $k≥1$. No later block contributes. A pair meeting an earlier block has an entry at most $2q_(k-1)$, so there are at most #box[$2(2q_(k-1)+1)$] such pairs.

Reflecting both entries of a pair in $F(q_k)^2$ gives a pair in $S^2$ with sum $4q_k-n$. If $n>4q_k$ there is no such pair. Thus
$ r_(R)(n) ≤ 2(2q_(k-1)+1)+M(q_k) ≤ (2\/k) log n. $

*Why the union attains the bound.* For $q=q_k$ each $x∈S∩[0,q]$ gives $(x,2q-x)$ and its reverse. The lists meet only at $(q,q)$, so
$ r_(R∪S)(2q_k) ≥ 2s(q_k)-1. $
Since $log(2q_k) \/ log q_k → 1$, the upper limit is at least $2σ$, even for $σ=∞$. Apply (a) to $R$ and $R∪S$ for the reverse inequality.#square

#pagebreak(weak: true)
= Consequences

== Which changes are safe?

*Corollary 3.* The following are equivalent:
#enum(numbering: "(i)", spacing: 4pt,
  [$s(n)=o(log n)$.],
  [Whenever $A$ and $B$ agree outside $S$ and $L(A)=c$ is finite, $L(B)=c$.],
  [For every $A$ with $L(A)=0$, $L(A∪S)=0$.],
)

_Proof._ Theorem 1(a) gives (i) $⇒$ (ii). Take $B=A∪S$ for (iii). Conversely, (iii) applied to $∅$ gives $L(S)=0$. Applied to the $R$ of Theorem 1(b), it forces $2σ=0$, which gives (i).#square

*Example.* Compare ${2^j:j≥0}$ and ${2^(j^2):j≥0}$. Up to $n$ their sizes are $m+1$ and $floor(sqrt(m))+1$, where $m=floor(log_2 n)$. Only the second set allows arbitrary changes.

#figure(
  plots.prefixes(),
  alt: "The normalized count for powers of two approaches one over log two. For powers with square exponents it drops towards zero, with a small jump at each square.",
  caption: [Prefix counts divided by $log n$ at $n=2^m$. Both sets have representation limit zero.],
) <prefixes>

For the powers of two, binary expansion gives $r_(S)(n)≤2$. Testing just the empty set would miss the failure of (iii). The largest upper limit in Theorem 1(b) is $2 \/ log 2 ≈ 2.88539$. At $q=2^5000$, one reflected block already gives
$ frac(2·5001-1,5001 log 2) ≈ 2.88510. $

*An infinite upper limit.* Let $S$ consist of sums of two distinct powers of two. There are $m(m-1)\/2$ below $2^m$, so $σ=∞$. Yet $r_(S)(n)≤36$. To write $n$ as four powers of two, start with its binary expansion and undo carries by splitting a power into equal halves. There are at most $1·2·3$ ways to reach four terms and at most six choices of two for the first summand. Thus #box[$L(S)=0$].

== Prescribing membership

Given one set with limit $c$, we can prescribe membership on any $S$ satisfying (i): erase $S$ and put back exactly the requested elements. The limit stays $c$, even if the request changes membership at zero.

#colbreak()

*Corollary 4.* Fix $c≥0$. For each $k≥0$ choose a binary word of length $k+1$. Continuum many sets omitting zero have limit $c$ and display every chosen word starting at $b_k=2^((k+1)^3)$.

_Proof._ Start with the empty set if $c=0$. For $c>0$ use Fang's theorem #bib(3), also proved in this Lean project. Put the word in $[b_k,b_k+k]$ and reserve $3b_k$ for a separate bit. Since
$ b_k+k < 3b_k < b_(k+1), $
the two instructions never compete. Indeed, $b_k>k$ and $b_(k+1)≥128b_k$.

For $b_k≤n<b_(k+1)$ the total number of reserved positions up to $n$ is at most
$ sum_(j=0)^k (j+2) = (k+1)(k+4)\/2, $
whereas $log n≥(k+1)^3 log 2$. Corollary 3 applies. For each $T⊆ℕ$ put $3b_k$ in the set exactly when $k∈T$. Reading these bits recovers $T$, and there are only continuum many subsets of $ℕ$.#square

For instance, put only ones in the even-numbered words and only zeros in the odd-numbered words. Each set then has arbitrarily long runs of members and arbitrarily long gaps.

The positive case depends on the existence proof. Fang claims no independent human check of that proof.

== Does one positive limit suffice?

*Proposition 5 (written argument only).* Assume Fang's Proposition 4 and the sampling estimates of #bib(3), §§5–8. Fix $c>0$. If $L(A∪S)=c$ for _every_ $A$ with $L(A)=c$, then $s(n)=o(log n)$. Conversely this size condition suffices. When $L(S)=0$ we also have
$ max_(L(A)=c) limsup_(n→∞) frac(r_(A∪S)(n),log n) = c+2σ. $

At zero the empty set was a useful first test. At a positive limit we need a starting set that makes very few pairs with the reflected blocks. An arbitrary witness to Fang's theorem need not come with this guarantee.

Appendix C imposes extra tests when choosing Fang's digits. They let us keep the old pairs contributing $c log n$ while the reflections supply the extra pairs. This argument uses the estimates in Fang's written proof, beyond the existence statement verified here.

One starting set is not enough. Take $S=A$ with $L(A)=c>0$. Adjoining $S$ changes nothing, yet deleting $S$ leaves the empty set. Thus $S$ fails the size test.

#pagebreak(weak: true)
= Existence, in brief

For $c>0$, why expect the logarithm at all? Replace the indicator of a set by the weight
$ w(x)=sqrt((c log(x+2))/(π x)) quad (x≥1), quad w(0)=0. $
Write $(w∗w)(n)=sum_(x=0)^n w(x)w(n-x)$. Away from the ends both logarithms are close to $log n$. After division by $c log n$ the sum approaches
$ 1/π integral_0^1 (dif t)/sqrt(t(1-t)) = 1. $
Appendix B controls the two ends. The hard part is to find _one set_ whose counts follow this model for every sufficiently large sum.

== A finite table for many sums

In radix $b$, a pair of digits $x,y$ gives a target $v$ and a carry $e$ by $x+y=v+e b$. Give each allowed digit a label. For fixed $v$, the table records the number of ordered pairs in each cell $(τ(x),τ(y),e)$. Many targets can then use the same table.

*Proposition 6 (finite digits).* Fix $0<δ<1\/2$. There is a constant $C_δ$ such that for every sufficiently large integer $b$ and any family of at most $(log b)^5$ test sets $E⊆[0,b)$, one can choose $D⊆[0,b)$ and labels $τ:D→[0,b)$ as follows. Here $[0,b)$ denotes the integers from $0$ to $b-1$.

- With $μ=|D|^2 \/ b$, we have $1≤μ≤C_δ$. Each table has total within $δ μ$ of $μ$.
- There are at most $b^δ$ different tables. Each cell has at most $2^96$ pairs. At most $δ μ$ pairs per table lie in cells with more than one pair.
- Given $v$, the labels and either incoming carry $h$, the outgoing carry in $x+y+h=v+e b$ is unique whenever a pair exists.
- All tests satisfy the two bounds in Appendix A.1, which control sums with earlier stages.

*From digits to a set.* In each successive interval of integers, Fang #bib(3), §§5–8, groups eligible numbers by their unrestricted bits and the labels of their restricted digits, then tosses one coin per group. The tables limit the number of different counts to control, and the tests bound the effect of distant intervals. In Lean, each finite stretch admits a successful choice; compactness gives one infinite set because every individual requirement reads only finitely many bits.

#colbreak()
= Formal verification and trust

Comparator matches the statements in `Challenge.lean` to the proofs in `Solution.lean`. The namespace is `Erdos66.Submission`. The counts are ordered, and division by zero at $n=0,1$ has no effect on a limit.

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

The upper limits take values in the extended nonnegative reals. The comparison allows `propext`, `Classical.choice` and `Quot.sound`. Proposition 6 is an internal step in `attainable`. Proposition 5 and Appendix C are outside the comparison.

*Scope of the checks.* All eleven statements passed #link(preflight)[Palomar preflight 52019109406] at #link(repo + "/commit/" + checked)[commit `abf40cd`]. Lean and NanoDa accepted the solution. The hosted con-ron check accepted 82,300 declarations. The #link(repo + "/actions/runs/52012434523")[earlier run] at #link(repo + "/commit/4b201e578165465dcc74835b4690caf5b6d42b57")[`4b201e5`] covered eight statements. Appendix B gives the local commands.

The kernels check the formal proofs against their statements. They do not check the prose, the citations or a claim of novelty. A reader can check Theorem 1 and Corollary 3 without taking any of the digit or sampling estimates on trust.

*Conclusion.* Stability turns on how many positions can change, even when those positions make very few sums among themselves. The reflected blocks supply the missing partners. Their spacing keeps the starting limit zero, and counting both orders gives the factor two.

#set page(columns: 1)
= AI use and review

#columns(2, gutter: 19pt)[
  AI agents developed the mathematical arguments, wrote Lean proofs, searched the literature and drafted the text and figures. Feedback on the earlier manuscript suggested counting both orders along a sequence attaining $σ$ and moving the code bits to $3b_k$.

  In Antigravity, Gemini Helium explored possible approaches. Gemini 4 Neon coordinated the work, ran experiments and wrote Lean proofs. Gemini 4 Carbon and Claude Opus 5.5 reviewed the arguments.
  #colbreak()
  In Oh My Pi, Claude Opus 5.5 and Claude Opus 5.6 worked on the schedule for the construction. GPT-6.3 Astra, GPT-6.2 Sol, GPT-6.1 Terra and Claude Opus 5.5 integrated the proofs and ran verification checks. The #link(repo)[repository] lists token usage separately.

  #lead directed the project and reviewed the earlier manuscript internally. We claim neither a full human check of the arguments and citations nor independent human peer review.
]

#heading(numbering: none)[References]
#columns(2, gutter: 19pt)[
  #set text(size: 10.8pt)
  #set par(justify: false, leading: 0.65em)
  #set enum(numbering: "[1]", spacing: 15pt)
  + P. Erdős. #link("https://users.renyi.hu/~p_erdos/1956-17.pdf#page=5")[Problems and results in additive number theory]. _Colloque sur la théorie des nombres_, Bruxelles, 1955 (1956), 127–137, p. 131, (6)–(7).
  + P. Erdős. #link("https://users.renyi.hu/~p_erdos/1980-03.pdf#page=10")[A survey of problems in combinatorial number theory]. _Ann. Discrete Math._ *6* (1980), 89–115, p. 98, (4).
  + C. Fang (MathLab). #link(fang)[Prescribed logarithmic limits for additive representations in Erdős problem 66]. 2026, Theorem 1, Proposition 4, §§4–8 and Appendix A. #link("https://doi.org/10.5281/zenodo.25121854")[doi:10.5281/zenodo.25121854]. #link("https://palomar-registry.org/entry?id=PALOMAR-2026-12-14-000045&version=1")[Palomar 000045, v1].
  + C. Fang. #link("https://hexagonmath.org/pdf/2612.01081v1#page=22")[Prescribed logarithmic counts for sums of two integers]. Hexagon 2612.01081v1 (2026), Corollary 8.5, p. 22.
  + Epoch AI. #link("https://github.com/epoch-research/LeanOpenProblems-results/blob/75414cedbdb671746455ce7c523c62e7677451d3/runs/erdos-gpt-6-astra-1000usd-t4aijzkukl7718bm/Erdos66.erdos_66/Submission/UnrestrictedRepairIncidenceExplore.lean#L23")[Incidence identity for unrestricted repair]. _LeanOpenProblems-results_, 75414ced, 2026.
  + P. Erdős and P. Tetali. #link("https://tetali.math.gatech.edu/PUBLIS/et.pdf#page=2")[Representations of integers as the sum of $k$ terms]. _Random Struct. Algorithms_ *1* (1990), 245–261, Theorem 1. #link("https://doi.org/10.1002/rsa.3240010302")[doi:10.1002/rsa.3240010302].
  + P. Erdős and A. Sárközy. #link("https://users.renyi.hu/~p_erdos/1985-24.pdf#page=2")[Problems and results on additive properties of general sequences. I]. _Pacific J. Math._ *118* (1985), 347–357, p. 348, (7)–(13). #link("https://doi.org/10.2140/pjm.1985.118.347")[doi:10.2140/pjm.1985.118.347].
  #colbreak()
  #set enum(start: 8)
  + G. Horváth. #link("https://real.mtak.hu/65700/")[An improvement of a theorem of Erdős and Sárközy]. _Pollack Periodica_ *2*, suppl. 1 (2007), 155–161. #link("https://doi.org/10.1556/Pollack.2.2007.S.14")[doi:10.1556/Pollack.2.2007.S.14].
  + C. Táfula. #link("https://arxiv.org/pdf/2405.01530v3#page=4")[Representation functions with prescribed rates of growth]. _Random Struct. Algorithms_ *69* (2026), e70088. #link("https://doi.org/10.1002/rsa.70088")[doi:10.1002/rsa.70088]. See arXiv:2405.01530v3, (1.1) and Conjecture 1.6.
  + A. Astronage. #link("https://hexagonmath.org/2612.00888v1")[A thin asymptotic basis with sublogarithmic representation function]. Hexagon 2612.00888v1 (2026), Theorem L.
  + JenW1N. #link("https://conjectures.io/results/dd63ba31-a22e-425a-a036-5f8318fd39ee")[Erdős problem 66]. Conjectures.io, Lean verification record, 11 December 2026 UTC, as reported in #bib(3), p. 1 and reference 7.
  + Epoch AI. _LeanOpenProblems-results_, Erdős 66, 2026. #link("https://github.com/epoch-research/LeanOpenProblems-results/blob/bc034f995df7176a1a44199f665f936b18ea0d17/runs/bloom68-gpt62astra-swarm32/b68p-sw32-e66-b26qqi7ycqx1rjck/Erdos66.erdos_66/Submission/prover-9/Spec.lean")[GPT-6.2 Astra swarm, prover 9] and #link("https://github.com/epoch-research/LeanOpenProblems-results/blob/c8a4bc90c56fd3f2ba82e3d8ad41a67313ae0029/runs/erdos-gpt-6.3-astra_max-01a269b4-94cd-723a-b0c3-a95c32da48f7/Erdos66.erdos_66/Submission/Spec.lean")[GPT-6.3 Astra], `Spec.lean`.
  + J. Cilleruelo, I. Z. Ruzsa and C. Vinuesa. #link("https://arxiv.org/abs/0909.5024")[Generalized Sidon sets]. _Adv. Math._ *225* (2010), 2786–2807.
  + R. Shi and Y. Dong. #link("https://arxiv.org/abs/2607.20752")[An improved upper bound for colorings without symmetrically colored $k$-term arithmetic progressions]. arXiv:2607.20752 (2026), §§3–4.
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

This is a guide to the proofs in the attachment. Each declaration links to its source. The construction follows Fang #bib(3). We give the exact input to the sampling argument first, then explain how to find it in Lean.

== A.1. Tests against earlier digits

#grid(columns: (1fr, 236pt), gutter: 15pt, [
  Let $D_α={x∈D:τ(x)=α}$ and let $N_(b)(E,J;v)$ count ordered pairs in $E×J$ with sum $v$ modulo $b$. Write
  $ H_b=ceil(exp(frac(log b,(log log b)^2))). $
  The two bounds of Proposition 6, for every supplied test $E$, target $v$ and label $α$, are
  $ N_(b)(E,D;v) ≤ C_(δ)(log b)^3 (1+frac(|E|,sqrt(b))), $
  $ N_(b)(E,D_α;v) ≤ 20(log log b)^2+frac(20|E|,sqrt(b) H_b). $
  The second bounds how many pairs can depend on one random choice. The table bound $b^δ$ in §4 is for incoming carry zero and includes both outgoing slices with their multiplicities.
], [
  #figure(
    plots.carries(),
    alt: "Four decimal digit pairs sum to 3 and six sum to 13. Within each quadrant the outgoing carry is constant at this target.",
    caption: [With target $3$ and no incoming carry, $(1,2)$ and $(6,7)$ differ by a carry. Recording the half of each digit fixes that carry: sums within one quadrant differ by less than the radix.],
  )
])
#pointers(decl("Fang/Factory", 18, "Digit.FiniteInput"), decl("Fang/DigitsTileBounds", 34, "Tile.Good"), decl("Oracle/Transfer", 388, "Oracle.finite_digit"))

== A.2. What changes in the finite construction?

Both constructions use sixteen planes, encode parabola indices as digits, color by layered norms and translate using earlier coordinates #bib(3, 10, 13, 14). Fang orders the places as sixteen class indices, a single buffer, then 32 coordinate places. Our variant puts the coordinates first and gives _every_ place a filler. This lets one carry calculation serve all 48 places. The price is a weaker cell bound, $2^96$ instead of $2^16$.

#figure(
  plots.layouts(),
  alt: "Fang puts 16 class indices and a buffer before the 32 coordinates. The variant puts the coordinates first and adds fillers to each of the 16 class places.",
  caption: [One box per place, from least to most significant. A gray strip marks an unrestricted filler within a place. Widths count places, not bits.],
)

*Plane sums.* On plane $i$ over the field of prime order $p$, the $m_i$ classes $F_(i,a)$ are punctured parabolas with extra points on the vertical axis. For every point sum $z∈𝔽_p^2$ and class sum $g$ modulo $m_i$, the quantity
$ sum_(a+a'≡g mod m_i) |{(u,u')∈F_(i,a)×F_(i,a') : u+u'=z}| $
differs from $m_i$ by at most $8sqrt(m_i log m_i)+6$. A single ordered class pair contributes at most six. The coloring limits how often two solutions can share the first class and color.
#pointers(decl("Planes/Classes", 15, "patchedClass"), decl("Planes/Collisions", 303, "singlePlane_collision_bound"), decl("Planes/Collisions", 616, "multiPlane_ap_color_realization"))

*Places and carries.* A place of base $a$ stores $r+a j$ with $0≤r<a$ and $0≤j<f$. The period is #box[$Π=(p f)^32 product_(i=1)^16 (m_i f)$]. The filler transition counts sum to between $f-1$ and $f+1$. With the first label fixed there are at most $2^49$ carry patterns and six continuations per plane, giving #box[$2^49·6^16≤2^96$]. This bounds a whole row for one first label. Fang's $2^16$ bounds a cell with both labels fixed.
#pointers(decl("Digits/Buffers", 1138, "classBufferedBlock48_props"), decl("Digits/Labels", 449, "block48_label_multiplicity"))

#pagebreak()
== A.3. Repeating the block and refining labels

*Arbitrary radix.* Repeat the period and stop at $b$. A prime in a prescribed progression keeps the number $J_0=floor(b \/ Π)$ of complete copies between two large constants depending only on $δ$. The two carries split the first digit into $[0,v]$ and $(v,b)$. Between them they contain at least $J_0-1$ full periods and meet at most $J_0+2$ full or partial periods. The proof bounds pairs at copy and filler boundaries separately from color collisions. It counts the whole mass in repeated cells, not just the excess over one pair per cell.
#pointers(decl("Digits/Periodic", 18, "ap_prime_select_48block"), decl("Digits/Cyclic", 568, "periodic_lift_cycConv_bounds"), decl("Oracle/Rows", 850, "rejected_le"))

*Why there are few tables.* The label of a digit records the copy, the half of $[0,b)$, the fillers, class indices and plane colors. To recover the table at a target, follow a tree of possible partial solutions, one plane per level. Record carry choices, class and color pairs, and the comparisons needed at the two cutoffs $b$ and $ceil(b\/2)$. This determines multiplicities, even in the final incomplete copy.

At level $i$ there are $O(product_(j≤i)(2m_j))$ nodes. Put $k_i=ceil(m_i^(3\/4))$. The log of the palette size is at most $O(1)+(2\/k_i^2)log p$. Once earlier sizes are fixed, $m_i\/k_i^2$ tends to zero as $m_i$ grows. Choosing the $m_i$ successively large makes the coefficient of $log p$ in the log of the record count as small as needed.
#pointers(decl("Digits/Labels", 1063, "block48_labeledTree_list_count"), decl("Arithmetic/Parameters", 160, "hierarchical_plane_params"))

*One choice for all tests.* A linear change of coordinates and successive translations give the first bound of A.1. Each translation depends only on the preceding planes, so we can count both endpoints plane by plane. Splitting each label into smaller classes gives the second bound. The proof reserves part of the $b^δ$ allowance for the extra tables this split creates.
#pointers(decl("Projection/Translations", 951, "weighted_projection_prefix_translation"), decl("Digits/Refinement", 258, "randomHash_exists_weighted_cap"), decl("Oracle/Construction", 315, "strong"), decl("Oracle/Transfer", 337, "to_finite_input"))

== A.4. How the sampling probabilities cancel the digit densities

*Intervals and coins.* Divide the tail into stages $I_j=[X_j,X_(j+1))$ with $X_(j+1) \/ X_j → ∞$. Each stage consists of columns of length $Q_j$, a power of two. Some groups of bits in a column must form allowed digits. The rest are free. In a column starting at $z$, group the eligible integers by their free bits and labels. Select each group, or _key_, with probability $w(z) \/ ρ_j$, where $ρ_j$ is the eligible fraction. Different keys use independent coins. The expected number selected in the column is $Q_j w(z)$.

The probability is at most one once we start sufficiently late. Indeed $ρ_j≥1\/sqrt(Q_j)$, while the schedule gives $Q_j log X_j=o(X_j)$. Thus $w(z) \/ ρ_j$ tends to zero uniformly for $z≥X_j$.
#pointers(decl("Fang/Timing", 42, "schedule_exists"), decl("Fang/Experiment", 51, "Experiment.selected"), decl("Fang/ExperimentProb", 37, "Experiment.prob"), decl("Fang/Bernoulli", 53, "bernoulli_law"))

*Aligning the digits.* Within a column there are $a$ lower groups of bits, one free group and $2r$ upper groups. Each lower group consists of one or two restricted digits and each upper group of one. Lean measures the partition by $d=a+1+r$. Before two digits merge into one restricted digit, their bits spend a stage unrestricted. Thus adjacent stages align: either both read the same restriction or at least one side is free. A later boundary never cuts an earlier restricted digit.
#pointers(decl("Fang/Grid", 30, "Grid.d"), decl("Fang/GridChange", 59, "Valid.align"), decl("Fang/GridChange", 89, "earlier_edges"), decl("Fang/GridBudget", 69, "match_pair"))

*Why both carries matter.* For stages $i=j$ or $i=j-1$, express both sides in columns of length $Q_j$ without changing the keys or their probabilities. At a fixed target, composing the tables gives approximately $Q_j ρ_i ρ_j$ eligible pairs of low parts, counting both outgoing carries together. The carries lead to adjacent partner columns with nearly equal weights. At most two boundary rows have just one partner. In the other contributing rows, multiplying by the two sampling probabilities cancels the factor $ρ_i ρ_j$ and recovers the model sum up to a small relative error. This product calculation requires a separate correction when two entries share a key.
#pointers(decl("Fang/DigitsMean", 136, "Flat.row_error"), decl("Fang/DigitsColumns", 50, "one_partner_card"), decl("Fang/DigitsEstimate", 124, "estimate_error"))

#pagebreak()
== A.5. Controlling all targets in one sample

*Same or adjacent stages.* Two ordinary tables, at $v$ and $v-1$ modulo the radix, and a flag for $v=0$ handle both incoming carries. At fixed target and carry, the column pairs with smaller index first share no column. For a self-count, double their contribution and handle the one possible equal-column pair separately. Even distinct integers in that column may share a key.

Keep a column pair's weight when exactly one distinct pair of keys is selected, then bound the cost of the other outcomes. With $d$ from the earlier stage, at most $16d$ common restricted digits contribute a factor of at most $2^96$ each. The resulting cap $G=2^(1536d)$ requires the small digit tolerance $exp(-G^2) \/ 4$. The schedule waits until the digits are wide enough for this tolerance.
#pointers(decl("Fang/DigitsRecords", 98, "card_graphs_le_rows"), decl("Fang/DigitsColumns", 64, "columns_disjoint"), decl("Fang/DigitsOrientation", 105, "conv_self"), decl("Fang/DigitsFiniteTail", 101, "NearData.Sized.simultaneous"), decl("Fang/ExperimentNear", 43, "Experiment.near"))

*Distant stages.* For a new restriction, test the earlier supports projected onto its bits, both with earlier free bits varying and with them set to zero. Also test a short initial interval. At a given sum, group pairs from $[0,X_j)×I_(j+1)$ by their two keys. Treat repeated pairs as one edge with its multiplicity. Many selected edges force either many disjoint edges or many edges at one vertex. The tests in A.1 bound the multiplicities. Very small first entries are estimated separately.
#pointers(decl("Fang/Supply", 34, "tests_budget"), decl("Fang/Supply", 94, "test_earlier"), decl("Fang/RemoteBands", 43, "Remote.Rectangle"), decl("Fang/GraphStar", 91, "many_edges_le"), decl("Fang/RemoteFar", 36, "Experiment.far"))

*One set.* Require, at every sum, errors at most $ε log X_(j+1)$ for the self-count on $I_(j+1)$ and the count against $I_j$. Require the actual distant count in one order to be at most that same bound. For fixed $ε>0$, the probability of failing any of these requirements is at most $2^(-j) \/ 4$ for every sufficiently late $j$, uniformly in the last sampled stage beyond it.

Choose tolerances tending to zero slowly enough to retain the probability bound. Since $sum_(j≥0) 2^(-j) \/ 4=1\/2$, a union bound gives a successful sample for every finite stretch. Each requirement depends only on membership below $X_(j+2)$. Compactness of ${0,1}^ℕ$ gives a single set satisfying all the late requirements, even though the samples need not agree.
#pointers(decl("Fang/FullTail", 15, "StageGood"), decl("Fang/ExperimentLimit", 18, "Experiment.all_errors"), decl("Fang/Compact", 49, "exists_finite_horizon"), decl("Compactness", 45, "exists_set_forall_ge_of_local_finite_approx"))

== A.6. Why two stages suffice

#grid(columns: (241pt, 1fr), gutter: 15pt, [
  #figure(
    plots.stage-pairs(),
    alt: "Rows and columns group the two summands by stage. Both cannot precede stage j minus one. The two diagonal cells are self-counts. Pairs in neighboring stages and more distant pairs each occur in both orders.",
    caption: [Partition of the ordered pairs when $n∈I_j$ and $2X_(j-1)≤n$. Dashes mark the excluded square. The cells need not all contribute at a given $n$.],
  )
], [
  For large $n∈I_j$ we have $2X_(j-1)≤n$, so the larger summand belongs to $I_j$ or $I_(j-1)$. For each of these stages take its self-count, twice the count against its predecessor and twice the count against all earlier stages.

  The distant model terms have a summand below $X_(j-1)$, so Appendix B bounds them by $o(log n)$. The same terms in the actual count are small by A.5. Each stage costs at most $(1+2+2)ε log n$ for large $n$, hence $r_(A)(n)=(w∗w)(n)+o(log n)$.
])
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

*The moving cutoff in A.6.* For $0<m<n$ the sum over $0≤k<m$ is at most #box[$(2c\/π) log(n+2) sqrt(m\/(n-m))$], since $n-k≥n-m$ and $sum_(1≤k<m) k^(-1\/2)≤2sqrt(m)$. For $m≤X_j$ and $n≥X_(j+1)$ this is $o(log n)$ uniformly, by the gaps between stages.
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
  The hosted #link(repo + "/blob/" + checked + "/.github/workflows/palomar.yml")[workflow] also runs con-ron: #link(preflight)[run 52019109406] at #link(repo + "/commit/" + checked)[`abf40cd`]. The eleven `sorry` terms belong to `Challenge.lean` alone.
]
#v(6pt)
#text(size: 9pt, fill: gray)[Supplement SHA-256 #h(4pt) #raw(sys.inputs.at("source-digest"))]

#set page(header: running([Appendix · Testing one positive limit]))
= Appendix C. Testing a fixed positive limit

*Scope.* This is a written proof of Proposition 5, not a result of the kernel checks. It uses Fang's Proposition 4 and the sampling estimates of #bib(3), §§5–8. Merely knowing that a set with limit $c$ exists would not control how often it pairs with a prescribed set.

== C.1. The mixed count we need

For $A_1,A_2⊆ℕ$ write $r_(A_1,A_2)(n)$ for the number of pairs in $A_1×A_2$ with sum $n$, in this order only. We apply the lemma with $T=V$ or $T=V∪R$, where $V⊆S$ is chosen below and $R$ is the reflected set of §2.

*Lemma 7.* Fix $c>0$ and a set $T$ with
$ |T∩[0,x]| = O(log(x+3) log log(x+3)). $ <growth>
There is a set $C$ disjoint from $T$ such that $L(C)=c$ and $r_(C,T)(n)=o(log n)$.

*Deduction of Proposition 5.* Suppose $σ>0$. We first choose $V⊆S$ satisfying the growth bound of Lemma 7 but with the same normalized prefix upper limit $σ$. For finite $σ$ take $V=S$. For $σ=∞$ scan $S$ in increasing order and keep $x$ if the number already kept is less than $floor(log(x+3)log log(x+3))$. This increasing cap gives the growth bound. At each skipped $x$ the count has reached the cap, so infinitely many skips give infinite upper limit. Finitely many skips do not change it.

If $r_(V)(n) \/ log n$ does not tend to zero, apply Lemma 7 with $T=V$. Disjointness gives
$ r_(C∪S)(n) ≥ r_(C)(n) + r_(V)(n). $
The upper limit after division by $log n$ is strictly larger than $c$. This already disproves preservation at level $c$.

Otherwise $L(V)=0$. Apply Theorem 1(b) to $V$, using the reflected set $R$ of §2. For $q_k≤n<q_(k+1)$ with $k≥1$, earlier blocks contain at most $2q_(k-1)+1$ points and the current block contains $|V∩[0,q_k]|$. Later blocks lie above $n$. Thus $T=V∪R$ still satisfies the growth bound, since the spacing in §2 gives
$ |T∩[0,n]| ≤ 2 |V∩[0,n]| + (log n) \/ (2k). $
Apply Lemma 7 to this $T$ and set $A=C∪R$. Now
$ 0 ≤ r_(A)(n)-r_(C)(n) = 2r_(C,R)(n)+r_(R)(n) = o(log n), $
so $L(A)=c$. On adjoining $S$, disjointness gives $r_(A∪S)≥r_(C)+r_(V∪R)$. Hence the normalized upper limit is at least $c+2σ$, and Theorem 1(a) gives equality. When $L(S)=0$ this second case always applies, since $V⊆S$. When $σ=0$, Corollary 3 gives preservation and Fang's theorem supplies a starting set. This proves both assertions assuming Lemma 7.#square

== C.2. Extra tests in Fang's construction

We use the schedule in the main text of #bib(3), not its formalization appendix. In epoch $k$ put $U=2^k$. Fang divides $[2^U,2^(2U))$ into $d$ stages, with $d=O(log log U)$. Each stage uses at most $4d$ restricted digits, each of radix $b$ with $Y=log b$ comparable to $U\/d$. A key fixes all free bits, including the top bits, and a label at every restriction. The choices for distinct keys are independent and each probability is at most $exp(-κ U\/d)$ for a fixed $κ>0$ by #bib(3), §5.3, (14).

When a new restriction first appears in the stage starting at $X_j$, Fang's §5.2 uses at most $2 log_2 X_j+1=O(U)$ tests. We add $O(Y^4)$ tests. Since $U=O(d Y)$, the total is less than $Y^5$ for large radices. Start the schedule sufficiently late. All tests are fixed before sampling. The resulting digits satisfy every original condition, so §§6–8 of #bib(3) still give $L(C)=c$ almost surely for the sampled set $C$.

#pagebreak()
== C.3. How many candidates can share a coin?

For each power of two $H≥1$ put $T_H=T∩[0,2^H]$, so $|T_H|=O(H log(2H))$. When choosing a restriction, use all such $H≤2^(3Y^2)$. Project the elements of $T_H$ onto that digit's bit positions, padding with zeros. Let $w_z$ be the number projecting to $z$. Supply as tests the heavy set and all nonempty light groups
$ E_*={z:w_z>H\/Y^3}, quad E_ℓ={z:2^ℓ≤w_z<2^(ℓ+1), w_z≤H\/Y^3} quad (ℓ≥0). $
There are $O(Y^2)$ choices of $H$ and $O(Y^2)$ groups per choice. This proves the claimed budget. The tests depend only on $T$, the bit positions and the radix. Whenever this restriction is in use, $Y^2≥U$ for large epochs, so the tests cover every $H≤2^(3U)$ needed below.

Fix a stage, a key, a target $n$ and $U≤H≤2^(3U)$. A candidate is an eligible $x$ in this key with $t=n-x∈T_H$. At each restricted digit the label of $x$ is fixed. For any supplied set $E$ of possible digits of $t$, Fang's bound (6) gives at most
$ O((log Y)^2+|E|\/sqrt(b)) $
possible digit pairs for this sum. Indeed the target digit is fixed, and the two possible incoming carries cost only a factor of two. We dropped a saving in (6).

*All digits heavy.* We have $|T_H|=O(H Y^2)$, hence $|E_*|=O(Y^5)$. Applying the last estimate to $E_*$ leaves $O((log Y)^2)$ possible digits of $x$ at each restriction. Its free bits are fixed. Thus the number of candidates heavy at every restriction is at most $exp(O((log log U)^2))=U^(o(1))=o(H\/sqrt(U))$.

*At least one digit light.* At one restriction multiply the estimate for $E_ℓ$ by $2^(ℓ+1)$, since each projected digit stands for at most that many $t$ and each $t$ fixes $x$. Sum over $ℓ$. The geometric sum and $sum_ℓ 2^ℓ |E_ℓ|≤|T_H|$ give
$ O(frac(H(log Y)^2,Y^3)+frac(H Y^2,sqrt(b))). $
Summing over at most $4d$ restrictions still gives $o(H\/sqrt(U))$, since $Y$ is comparable to $U\/d$. Thus every key has at most $H\/sqrt(U)$ candidates, uniformly for large epochs.

== C.4. Sampling and summing the errors

Let $Z$ count the selected candidates at this stage for fixed $H,n$, now over all keys. Write $Z sqrt(U) \/ H=sum_i a_i ξ_i$ with independent Bernoulli variables $ξ_i$, where $a_i$ is the number of candidates in key $i$ times $sqrt(U)\/H$. The bound just proved gives $0≤a_i≤1$. Each $t$ fixes $x$, so $sum_i a_i≤|T_H|sqrt(U)\/H=O(U^(3\/2))$. For $λ=κ U\/(2d)$ convexity gives $exp(λ a_i)-1≤a_(i)(exp(λ)-1)$. Independence and $log(1+x)≤x$ for $x≥0$ yield
$ log 𝔼 exp(λ Z sqrt(U)\/H) ≤ (exp(λ)-1) exp(-κ U\/d) sum_i a_i = o(1). $
Markov's inequality gives $"Pr"(Z>H U^(-1\/4)) ≤ exp(-Ω(U^(5\/4)\/d))$. At most $2^(2U)|T_H|=exp(O(U))$ targets can occur: each is a sum of a stage position and a point of $T_H$. The probabilities are summable over these targets, the $O(U)$ choices of $H$, the $d$ stages and the epochs. If $H>2^(3U)$, a whole stage has at most $2^(2U)<H U^(-1\/4)$ positions.

By Borel–Cantelli the bound holds simultaneously in all sufficiently late epochs, almost surely. For each large $n$ take the least power of two $H≥log_2 n$. Then $H<2 log_2 n$ and every possible partner $t$ belongs to $T_H$. Only epochs with $U≤H$ contribute. Write $d_k$ for the number of stages in epoch $k$. For every sufficiently late starting epoch $K$,
$ frac(r_(C,T)(n),H) ≤ frac(2^(2^K), H) + sum_(k≥K) d_k 2^(-k\/4). $
The first term bounds the contribution from $x<2^(2^K)$, since each $x$ has only one possible partner. Let $n$ tend to infinity and then $K$ to infinity. The series converges, so $r_(C,T)(n)=o(log n)$.

On the same probability-one event $L(C)=c$. Delete $C∩T$ from $C$: at most $2r_(C,T)(n)$ pairs are lost, and the mixed count cannot increase. This proves Lemma 7.#square

#context {
  let body = counter(page).at(<appendix>).first() - 1
  assert(body <= 7, message: "The main text exceeds seven pages.")
  assert(counter(page).final().first() - body <= 10, message: "The appendix exceeds ten pages.")
}

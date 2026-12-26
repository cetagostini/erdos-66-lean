module

public import Erdos66.Coloring.Basic

/-! # Balanced signs and representation counts on scaled parabolas -/

@[expose] public section

namespace Erdos66

/-- For a sign vector ε on Fin m and a natural number h, the antidiagonal convolution sum of ε(s) *
ε(t) over all ordered pairs (s, t) in (Fin m)² with s + t = h. -/
noncomputable def signAntidiagSum : ∀ (m : ℕ), (Fin m → ℤ) → ℕ → ℤ :=
  fun (m : ℕ) (ε : Fin m → ℤ) (h : ℕ) => Finset.sum (Finset.filter (fun (st : Prod (Fin m) (Fin m)) =>
    Fin.val (Prod.fst st) + Fin.val (Prod.snd st) = h) (Finset.univ : Finset (Prod (Fin m) (Fin m))))
    (fun (st : Prod (Fin m) (Fin m)) => ε (Prod.fst st) * ε (Prod.snd st))

/-- For every prime p and every element d of ZMod p, at most two elements t in ZMod p satisfy t² = d. -/
theorem zmod_square_root_card_le_two :
    ∀ (p : ℕ), Nat.Prime p → ∀ (d : ZMod p), Set.ncard (Set.ofPred (fun (t : ZMod p) => t ^ 2 = d)) ≤
      2 := by
  intro p hp d
  have hpFact : Fact (Nat.Prime p) := Fact.mk hp
  set S : Set (ZMod p) := Set.ofPred (fun (t : ZMod p) => t ^ 2 = d)
  by_cases hempty : S = ∅
  · rw [hempty, Set.ncard_empty]
    exact Nat.zero_le 2
  · -- Pick one root t₀; every root t satisfies (t - t₀)(t + t₀) = 0 in the field ZMod p.
    have hne : S.Nonempty := Set.ne_empty_iff_nonempty.mp hempty
    rcases hne with ⟨t₀, ht₀⟩
    have ht₀eq : t₀ ^ 2 = d := ht₀
    have hsub : S ⊆ ({t₀, -t₀} : Set (ZMod p)) := by
      intro t ht
      have hteq : t ^ 2 = d := ht
      have hfac : (t - t₀) * (t + t₀) = 0 := by
        have hstep : (t - t₀) * (t + t₀) = t ^ 2 - t₀ ^ 2 := by ring
        rw [hstep, hteq, ht₀eq, sub_self]
      rcases mul_eq_zero.mp hfac with hsub0 | hadd0
      · left
        exact sub_eq_zero.mp hsub0
      · right
        exact eq_neg_of_add_eq_zero_left hadd0
    -- Bound the cardinality of S by the cardinality of {t₀, -t₀}.
    have hpair_le : Set.ncard ({t₀, -t₀} : Set (ZMod p)) ≤ 2 := by
      have hstep : Set.ncard ({t₀, -t₀} : Set (ZMod p)) ≤ Set.ncard ({-t₀} : Set (ZMod p)) + 1 :=
        Set.ncard_insert_le t₀ ({-t₀} : Set (ZMod p))
      rw [Set.ncard_singleton] at hstep
      exact hstep
    exact le_trans (Set.ncard_le_ncard hsub (Set.toFinite ({t₀, -t₀} : Set (ZMod p)))) hpair_le

/-- The scaled parabola in (ZMod p)² with slope u, consisting of all pairs (x, x² * u⁻¹) as x ranges
over ZMod p. -/
noncomputable def scaledParabola : ∀ (p : ℕ), ZMod p → Set (Prod (ZMod p) (ZMod p)) :=
  fun (p : ℕ) (u : ZMod p) => Set.range (fun (x : ZMod p) => Prod.mk x (x ^ 2 * ZMod.inv p u))

/-- For a prime p and nonzero slopes u, v in ZMod p with u + v ≠ 0, points (x, x² u⁻¹) and (y, y²
v⁻¹) sum to (a, b) if and only if x + y = a and ((u + v) x u⁻¹ - a)² = (v u⁻¹)((u + v) b - a²). -/
theorem scaledParabola_sum_iff_sq :
    ∀ (p : ℕ), Nat.Prime p → ∀ (u : ZMod p), ∀ (v : ZMod p), u ≠ (0 : ZMod p) → v ≠ (0 : ZMod p) →
      u + v ≠ (0 : ZMod p) → ∀ (a : ZMod p), ∀ (b : ZMod p), ∀ (x : ZMod p),
      ∀ (y : ZMod p), Prod.mk x (x ^ 2 * ZMod.inv p u) + Prod.mk y (y ^ 2 * ZMod.inv p v) =
      Prod.mk a b ↔ x + y = a ∧ ((u + v) * x * ZMod.inv p u - a) ^ 2 =
      (v * ZMod.inv p u) * ((u + v) * b - a ^ 2) := by
  intro p hp u v hu hv huv a b x y
  have hpFact : Fact (Nat.Prime p) := Fact.mk hp
  change Prod.mk (x + y) (x ^ 2 * u⁻¹ + y ^ 2 * v⁻¹) = Prod.mk a b ↔
    x + y = a ∧ ((u + v) * x * u⁻¹ - a) ^ 2 = (v * u⁻¹) * ((u + v) * b - a ^ 2)
  have hfac_nz : (u + v) * v * u⁻¹ ≠ 0 :=
    mul_ne_zero (mul_ne_zero huv hv) (inv_ne_zero hu)
  constructor
  · intro hpair
    have h1 : x + y = a := congrArg Prod.fst hpair
    have h2 : x ^ 2 * u⁻¹ + y ^ 2 * v⁻¹ = b := congrArg Prod.snd hpair
    have hy : y = a - x := eq_sub_of_add_eq' h1
    constructor
    · exact h1
    · -- Clear denominators by multiplying x² u⁻¹ + (a - x)² v⁻¹ - b = 0 by (u + v) v u⁻¹.
      have hzero : (u + v) * v * u⁻¹ * (x ^ 2 * u⁻¹ + y ^ 2 * v⁻¹ - b) = 0 := by
        rw [h2, sub_self, mul_zero]
      rw [hy] at hzero
      have hident :
          (u + v) * v * u⁻¹ * (x ^ 2 * u⁻¹ + (a - x) ^ 2 * v⁻¹ - b) =
            ((u + v) * x * u⁻¹ - a) ^ 2 - (v * u⁻¹) * ((u + v) * b - a ^ 2) := by
        field_simp [hu, hv]
        ring
      rw [hident] at hzero
      exact sub_eq_zero.mp hzero
  · rintro ⟨h1, hsq⟩
    have hy : y = a - x := eq_sub_of_add_eq' h1
    have hident :
        (u + v) * v * u⁻¹ * (x ^ 2 * u⁻¹ + (a - x) ^ 2 * v⁻¹ - b) =
          ((u + v) * x * u⁻¹ - a) ^ 2 - (v * u⁻¹) * ((u + v) * b - a ^ 2) := by
      field_simp [hu, hv]
      ring
    have hprod : (u + v) * v * u⁻¹ * (x ^ 2 * u⁻¹ + y ^ 2 * v⁻¹ - b) = 0 := by
      rw [hy, hident, hsq, sub_self]
    have h2 : x ^ 2 * u⁻¹ + y ^ 2 * v⁻¹ = b :=
      sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left hfac_nz)
    exact Prod.ext h1 h2

/-- For a prime p, nonzero u in ZMod p, and arbitrary v, w in ZMod p, the Jacobi symbol of ((v *
u⁻¹) * w).val modulo p equals the product of the Jacobi symbols of u.val, v.val, and w.val modulo p.
-/
theorem zmod_jacobi_mul_inv_eq :
    ∀ (p : ℕ), Nat.Prime p → ∀ (u : ZMod p), ∀ (v : ZMod p), ∀ (w : ZMod p), u ≠ (0 : ZMod p) →
      jacobiSym (ZMod.val ((v * ZMod.inv p u) * w) : ℤ) p =
      jacobiSym (ZMod.val u : ℤ) p * jacobiSym (ZMod.val v : ℤ) p * jacobiSym (ZMod.val w : ℤ) p := by
  intro p hp u v w hu
  have hpFact : Fact (Nat.Prime p) := Fact.mk hp
  rw [← jacobiSym.legendreSym.to_jacobiSym p,
      ← jacobiSym.legendreSym.to_jacobiSym p,
      ← jacobiSym.legendreSym.to_jacobiSym p,
      ← jacobiSym.legendreSym.to_jacobiSym p]
  have hcong : ∀ (a b : ℤ), (a : ZMod p) = (b : ZMod p) → legendreSym p a = legendreSym p b :=
    fun (a : ℤ) (b : ℤ) (hab : (a : ZMod p) = (b : ZMod p)) => congrArg (quadraticChar (ZMod p)) hab
  -- Since u ≠ 0, u and u⁻¹ have the same ±1 Legendre symbol.
  have hinv : legendreSym p (ZMod.val (ZMod.inv p u) : ℤ) = legendreSym p (ZMod.val u : ℤ) := by
    have hprod_cast : (((ZMod.val u : ℤ) * (ZMod.val (ZMod.inv p u) : ℤ) : ℤ) : ZMod p) = ((1 : ℤ) : ZMod p) := by
      simp only [Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val, Int.cast_one]
      exact mul_inv_cancel₀ hu
    have hprod_leg : legendreSym p (ZMod.val u : ℤ) * legendreSym p (ZMod.val (ZMod.inv p u) : ℤ) = 1 := by
      rw [← legendreSym.mul, hcong ((ZMod.val u : ℤ) * (ZMod.val (ZMod.inv p u) : ℤ)) 1 hprod_cast, legendreSym.at_one]
    have hunz : legendreSym p (ZMod.val u : ℤ) ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hprod_leg
      norm_num at hprod_leg
    have htri : legendreSym p (ZMod.val u : ℤ) = 0 ∨ legendreSym p (ZMod.val u : ℤ) = 1 ∨ legendreSym p (ZMod.val u : ℤ) = -1 := by
      rw [jacobiSym.legendreSym.to_jacobiSym]
      exact jacobiSym.trichotomy (ZMod.val u : ℤ) p
    rcases htri with h0 | h1 | hm1
    · exact absurd h0 hunz
    · rw [h1, one_mul] at hprod_leg
      rw [h1, hprod_leg]
    · rw [hm1] at hprod_leg ⊢
      linarith
  have hprod_eq :
      ((ZMod.val ((v * ZMod.inv p u) * w) : ℤ) : ZMod p) =
        (((ZMod.val v : ℤ) * (ZMod.val (ZMod.inv p u) : ℤ) * (ZMod.val w : ℤ) : ℤ) : ZMod p) := by
    simp only [Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
  rw [hcong (ZMod.val ((v * ZMod.inv p u) * w) : ℤ)
      ((ZMod.val v : ℤ) * (ZMod.val (ZMod.inv p u) : ℤ) * (ZMod.val w : ℤ)) hprod_eq,
      legendreSym.mul, legendreSym.mul, hinv]
  ring

/-- The finite set of strictly ordered pairs (s, t) in (Fin m)² satisfying s + t = h and s < t. -/
noncomputable def signLowerPairs : ∀ (m : ℕ), ℕ → Finset (Prod (Fin m) (Fin m)) :=
  fun (m : ℕ) (h : ℕ) => Finset.filter (fun (st : Prod (Fin m) (Fin m)) =>
    Fin.val (Prod.fst st) + Fin.val (Prod.snd st) = h ∧ Fin.val (Prod.fst st) < Fin.val (Prod.snd st))
    (Finset.univ : Finset (Prod (Fin m) (Fin m)))

/-- For an odd prime p and any element d of ZMod p, the number of square roots of d in ZMod p equals
1 + jacobiSym d.val p as an integer. -/
theorem zmod_square_root_ncard_eq_jacobi :
    ∀ (p : ℕ), Nat.Prime p → p ≠ 2 → ∀ (d : ZMod p), (Set.ncard (Set.ofPred (fun (t : ZMod p) => t ^ 2 =
      d)) : ℤ) = (1 : ℤ) + jacobiSym (ZMod.val d : ℤ) p := by
  intro p hp hp2 d
  have hpFact : Fact (Nat.Prime p) := Fact.mk hp
  have hcast : ((ZMod.val d : ℤ) : ZMod p) = d := by simp
  rw [← jacobiSym.legendreSym.to_jacobiSym p (ZMod.val d : ℤ)]
  set S : Set (ZMod p) := Set.ofPred (fun (t : ZMod p) => t ^ 2 = d)
  by_cases hd0 : d = 0
  · -- Zero has unique square root 0 and Legendre symbol 0.
    have hS : S = {0} := by
      ext t
      simp [S, hd0]
    have hleg : legendreSym p (ZMod.val d : ℤ) = 0 := by
      rw [legendreSym.eq_zero_iff, hcast]
      exact hd0
    rw [hS, Set.ncard_singleton, hleg]
    norm_num
  · by_cases hsq : IsSquare d
    · -- A nonzero square has two distinct roots t₀ and -t₀ and Legendre symbol 1.
      rcases hsq with ⟨t₀, ht₀⟩
      have ht₀sq : t₀ ^ 2 = d := by rw [sq, ht₀]
      have ht₀nz : t₀ ≠ 0 := by
        intro h0
        apply hd0
        rw [← ht₀sq, h0]
        ring
      have hne : t₀ ≠ -t₀ := by
        intro heq
        have h2 : (2 : ZMod p) * t₀ = 0 := by linear_combination heq
        exact (mul_eq_zero.mp h2).elim (zmod_two_ne_zero_of_odd_prime p hp hp2) ht₀nz
      have hS : S = {t₀, -t₀} := by
        ext t
        constructor
        · intro ht
          have hteq : t ^ 2 = d := ht
          have hfac : (t - t₀) * (t + t₀) = 0 := by
            have hstep : (t - t₀) * (t + t₀) = t ^ 2 - t₀ ^ 2 := by ring
            rw [hstep, hteq, ht₀sq, sub_self]
          rcases mul_eq_zero.mp hfac with h1 | h2
          · left; exact sub_eq_zero.mp h1
          · right; exact eq_neg_of_add_eq_zero_left h2
        · intro ht
          rcases ht with rfl | rfl
          · exact ht₀sq
          · show (-t₀) ^ 2 = d
            rw [neg_sq]
            exact ht₀sq
      have hleg : legendreSym p (ZMod.val d : ℤ) = 1 := by
        rw [legendreSym.eq_one_iff p (by rw [hcast]; exact hd0), hcast]
        exact ⟨t₀, ht₀⟩
      rw [hS, Set.ncard_pair hne, hleg]
      norm_num
    · -- A nonsquare has no square roots and Legendre symbol -1.
      have hS : S = ∅ := by
        ext t
        simp only [Set.mem_empty_iff_false, iff_false]
        intro ht
        exact hsq ⟨t, by rw [← sq]; exact ht.symm⟩
      have hleg : legendreSym p (ZMod.val d : ℤ) = -1 := by
        rw [legendreSym.eq_neg_one_iff, hcast]
        exact hsq
      rw [hS, Set.ncard_empty, hleg]
      norm_num

/-- For an odd prime p and nonzero slopes u, v in ZMod p with u + v ≠ 0, every nonzero square root t
of (v u⁻¹)((u + v) b - a²) produces two distinct representations (x₁, y₁) and (x₂, y₂) of (a, b)
with symmetric normalized abscissas x₁ u⁻¹ = a (u + v)⁻¹ + t (u + v)⁻¹ and x₂ u⁻¹ = a (u + v)⁻¹ - t
(u + v)⁻¹ that exhaust all representations. -/
theorem scaledParabola_offDiag_pair :
    ∀ (p : ℕ), Nat.Prime p → p ≠ 2 → ∀ (u : ZMod p), ∀ (v : ZMod p), u ≠ (0 : ZMod p) →
      v ≠ (0 : ZMod p) → u + v ≠ (0 : ZMod p) → ∀ (a : ZMod p), ∀ (b : ZMod p),
      ∀ (t : ZMod p), t ^ 2 = (v * ZMod.inv p u) * ((u + v) * b - a ^ 2) → t ≠ (0 : ZMod p) →
      ∃ (x₁ : ZMod p), ∃ (y₁ : ZMod p), ∃ (x₂ : ZMod p), ∃ (y₂ : ZMod p), x₁ ≠ x₂ ∧
      x₁ * ZMod.inv p u = a * ZMod.inv p (u + v) + t * ZMod.inv p (u + v) ∧
      x₂ * ZMod.inv p u = a * ZMod.inv p (u + v) - t * ZMod.inv p (u + v) ∧
      Prod.mk x₁ (x₁ ^ 2 * ZMod.inv p u) + Prod.mk y₁ (y₁ ^ 2 * ZMod.inv p v) = Prod.mk a b ∧
      Prod.mk x₂ (x₂ ^ 2 * ZMod.inv p u) + Prod.mk y₂ (y₂ ^ 2 * ZMod.inv p v) = Prod.mk a b ∧
      (∀ (x : ZMod p), ∀ (y : ZMod p), Prod.mk x (x ^ 2 * ZMod.inv p u) + Prod.mk y
      (y ^ 2 * ZMod.inv p v) = Prod.mk a b → (x = x₁ ∧ y = y₁) ∨ (x = x₂ ∧ y = y₂)) := by
  intro p hp hp2 u v hu hv huv a b t htsq htnz
  have hpFact : Fact (Nat.Prime p) := Fact.mk hp
  set x₁ : ZMod p := u * (u + v)⁻¹ * (a + t)
  set y₁ : ZMod p := a - x₁
  set x₂ : ZMod p := u * (u + v)⁻¹ * (a - t)
  set y₂ : ZMod p := a - x₂
  -- Verify distinctness, normalized abscissa identities, sum equations, and exhaustiveness.
  have hne : x₁ ≠ x₂ := by
    intro heq
    have hdiff : (2 : ZMod p) * u * (u + v)⁻¹ * t = 0 := by
      have hid : x₁ - x₂ = (2 : ZMod p) * u * (u + v)⁻¹ * t := by dsimp only [x₁, x₂]; ring
      rw [← hid, sub_eq_zero.mpr heq]
    have hnz : (2 : ZMod p) * u * (u + v)⁻¹ * t ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (zmod_two_ne_zero_of_odd_prime p hp hp2) hu) (inv_ne_zero huv)) htnz
    exact hnz hdiff
  have hnorm1 : x₁ * ZMod.inv p u = a * ZMod.inv p (u + v) + t * ZMod.inv p (u + v) := by
    change (u * (u + v)⁻¹ * (a + t)) * u⁻¹ = a * (u + v)⁻¹ + t * (u + v)⁻¹
    field_simp [hu, huv]
  have hnorm2 : x₂ * ZMod.inv p u = a * ZMod.inv p (u + v) - t * ZMod.inv p (u + v) := by
    change (u * (u + v)⁻¹ * (a - t)) * u⁻¹ = a * (u + v)⁻¹ - t * (u + v)⁻¹
    field_simp [hu, huv]
  have hsum1 : Prod.mk x₁ (x₁ ^ 2 * ZMod.inv p u) + Prod.mk y₁ (y₁ ^ 2 * ZMod.inv p v) = Prod.mk a b := by
    apply (scaledParabola_sum_iff_sq p hp u v hu hv huv a b x₁ y₁).mpr
    constructor
    · dsimp only [y₁]; ring
    · have hlin : (u + v) * x₁ * ZMod.inv p u - a = t := by
        change (u + v) * (u * (u + v)⁻¹ * (a + t)) * u⁻¹ - a = t
        field_simp [hu, huv]; ring
      rw [hlin]; exact htsq
  have hsum2 : Prod.mk x₂ (x₂ ^ 2 * ZMod.inv p u) + Prod.mk y₂ (y₂ ^ 2 * ZMod.inv p v) = Prod.mk a b := by
    apply (scaledParabola_sum_iff_sq p hp u v hu hv huv a b x₂ y₂).mpr
    constructor
    · dsimp only [y₂]; ring
    · have hlin : (u + v) * x₂ * ZMod.inv p u - a = -t := by
        change (u + v) * (u * (u + v)⁻¹ * (a - t)) * u⁻¹ - a = -t
        field_simp [hu, huv]; ring
      rw [hlin, neg_sq]; exact htsq
  have hexh : ∀ (x : ZMod p), ∀ (y : ZMod p),
      Prod.mk x (x ^ 2 * ZMod.inv p u) + Prod.mk y (y ^ 2 * ZMod.inv p v) = Prod.mk a b →
      (x = x₁ ∧ y = y₁) ∨ (x = x₂ ∧ y = y₂) := by
    intro x y hsum
    have hpair := (scaledParabola_sum_iff_sq p hp u v hu hv huv a b x y).mp hsum
    have hsq_eq : ((u + v) * x * u⁻¹ - a) ^ 2 = t ^ 2 := by
      change ((u + v) * x * ZMod.inv p u - a) ^ 2 = t ^ 2
      rw [hpair.2, htsq]
    have hfac : ((u + v) * x * u⁻¹ - a - t) * ((u + v) * x * u⁻¹ - a + t) = 0 := by
      have hid : ((u + v) * x * u⁻¹ - a - t) * ((u + v) * x * u⁻¹ - a + t) =
          ((u + v) * x * u⁻¹ - a) ^ 2 - t ^ 2 := by ring
      rw [hid, hsq_eq, sub_self]
    have hy : y = a - x := eq_sub_of_add_eq' hpair.1
    rcases mul_eq_zero.mp hfac with hpos | hneg
    · left
      have hx : x = x₁ := by
        have hlin : (u + v) * x * u⁻¹ = a + t := by linear_combination hpos
        have hstep : u * (u + v)⁻¹ * ((u + v) * x * u⁻¹) = u * (u + v)⁻¹ * (a + t) :=
          congrArg (fun (z : ZMod p) => u * (u + v)⁻¹ * z) hlin
        have hcancel : u * (u + v)⁻¹ * ((u + v) * x * u⁻¹) = x := by field_simp [hu, huv]
        rw [← hcancel]
        exact hstep
      exact ⟨hx, by rw [hy, hx]⟩
    · right
      have hx : x = x₂ := by
        have hlin : (u + v) * x * u⁻¹ = a - t := by linear_combination hneg
        have hstep : u * (u + v)⁻¹ * ((u + v) * x * u⁻¹) = u * (u + v)⁻¹ * (a - t) :=
          congrArg (fun (z : ZMod p) => u * (u + v)⁻¹ * z) hlin
        have hcancel : u * (u + v)⁻¹ * ((u + v) * x * u⁻¹) = x := by field_simp [hu, huv]
        rw [← hcancel]
        exact hstep
      exact ⟨hx, by rw [hy, hx]⟩
  exact ⟨x₁, y₁, x₂, y₂, hne, hnorm1, hnorm2, hsum1, hsum2, hexh⟩

/-- For a prime p and nonzero slopes u, v in ZMod p with u + v ≠ 0, the number of ordered
representations of (a, b) as a sum of points on the scaled parabolas with slopes u and v equals the
number of square roots of (v u⁻¹)((u + v) b - a²) in ZMod p. -/
theorem scaledParabola_rep_ncard_eq :
    ∀ (p : ℕ), Nat.Prime p → ∀ (u : ZMod p), ∀ (v : ZMod p), u ≠ (0 : ZMod p) → v ≠ (0 : ZMod p) →
      u + v ≠ (0 : ZMod p) → ∀ (a : ZMod p), ∀ (b : ZMod p),
      Set.ncard (Set.ofPred (fun (r : Prod (Prod (ZMod p) (ZMod p)) (Prod (ZMod p) (ZMod p))) =>
      Membership.mem (scaledParabola p u) (Prod.fst r) ∧ Membership.mem (scaledParabola p v)
      (Prod.snd r) ∧ Prod.fst r + Prod.snd r = Prod.mk a b)) =
      Set.ncard (Set.ofPred (fun (t : ZMod p) => t ^ 2 = (v * ZMod.inv p u) * ((u + v) * b - a ^ 2))) :=
      by
  intro p hp u v hu hv huv a b
  have hpFact : Fact (Nat.Prime p) := Fact.mk hp
  set R : Set (Prod (Prod (ZMod p) (ZMod p)) (Prod (ZMod p) (ZMod p))) :=
    Set.ofPred (fun (r : Prod (Prod (ZMod p) (ZMod p)) (Prod (ZMod p) (ZMod p))) =>
      Membership.mem (scaledParabola p u) (Prod.fst r) ∧
      Membership.mem (scaledParabola p v) (Prod.snd r) ∧
      Prod.fst r + Prod.snd r = Prod.mk a b)
  set T : Set (ZMod p) :=
    Set.ofPred (fun (t : ZMod p) => t ^ 2 = (v * ZMod.inv p u) * ((u + v) * b - a ^ 2))
  set phi : (r : Prod (Prod (ZMod p) (ZMod p)) (Prod (ZMod p) (ZMod p))) → r ∈ R → ZMod p :=
    fun (r : Prod (Prod (ZMod p) (ZMod p)) (Prod (ZMod p) (ZMod p))) (hr : r ∈ R) =>
      (u + v) * Prod.fst (Prod.fst r) * ZMod.inv p u - a
  -- Forward map lands in the discriminant square-root set T.
  have hmem : ∀ (r : Prod (Prod (ZMod p) (ZMod p)) (Prod (ZMod p) (ZMod p))) (hr : r ∈ R), phi r hr ∈ T := by
    intro r hr
    rcases hr with ⟨⟨x, hx⟩, ⟨y, hy⟩, hsum⟩
    dsimp only at hx hy
    have hpair : Prod.mk x (x ^ 2 * ZMod.inv p u) + Prod.mk y (y ^ 2 * ZMod.inv p v) = Prod.mk a b := by
      rw [hx, hy]
      exact hsum
    have hsq := ((scaledParabola_sum_iff_sq p hp u v hu hv huv a b x y).mp hpair).2
    have hfst : Prod.fst (Prod.fst r) = x := by rw [← hx]
    change ((u + v) * Prod.fst (Prod.fst r) * ZMod.inv p u - a) ^ 2 =
      (v * ZMod.inv p u) * ((u + v) * b - a ^ 2)
    rw [hfst]
    exact hsq
  -- Injectivity: t = (u + v) x u⁻¹ - a uniquely determines x and hence y = a - x.
  have hinj :
      ∀ (r : Prod (Prod (ZMod p) (ZMod p)) (Prod (ZMod p) (ZMod p)))
        (r' : Prod (Prod (ZMod p) (ZMod p)) (Prod (ZMod p) (ZMod p)))
        (hr : r ∈ R) (hr' : r' ∈ R), phi r hr = phi r' hr' → r = r' := by
    intro r r' hr hr' heq
    rcases hr with ⟨⟨x, hx⟩, ⟨y, hy⟩, hsum⟩
    rcases hr' with ⟨⟨x', hx'⟩, ⟨y', hy'⟩, hsum'⟩
    dsimp only at hx hy hx' hy'
    have hfst : Prod.fst (Prod.fst r) = x := by rw [← hx]
    have hfst' : Prod.fst (Prod.fst r') = x' := by rw [← hx']
    change (u + v) * Prod.fst (Prod.fst r) * u⁻¹ - a =
      (u + v) * Prod.fst (Prod.fst r') * u⁻¹ - a at heq
    rw [hfst, hfst'] at heq
    have hmul : (u + v) * u⁻¹ * x = (u + v) * u⁻¹ * x' := by
      have hsub := sub_left_inj.mp heq
      linear_combination hsub
    have hcoeff : (u + v) * u⁻¹ ≠ 0 := mul_ne_zero huv (inv_ne_zero hu)
    have hxx' : x = x' := mul_left_cancel₀ hcoeff hmul
    have hpair : Prod.mk x (x ^ 2 * ZMod.inv p u) + Prod.mk y (y ^ 2 * ZMod.inv p v) = Prod.mk a b := by
      rw [hx, hy]; exact hsum
    have hpair' : Prod.mk x' (x' ^ 2 * ZMod.inv p u) + Prod.mk y' (y' ^ 2 * ZMod.inv p v) = Prod.mk a b := by
      rw [hx', hy']; exact hsum'
    have hxy : x + y = a := congrArg Prod.fst hpair
    have hxy' : x' + y' = a := congrArg Prod.fst hpair'
    have hyy' : y = y' := by
      rw [hxx'] at hxy
      exact add_left_cancel (hxy.trans hxy'.symm)
    exact Prod.ext (by rw [← hx, ← hx', hxx']) (by rw [← hy, ← hy', hyy'])
  -- Surjectivity: reconstruct x = u (u + v)⁻¹ (a + t) and y = a - x from any root t in T.
  have hsurj :
      ∀ (t : ZMod p), t ∈ T →
        ∃ (r : Prod (Prod (ZMod p) (ZMod p)) (Prod (ZMod p) (ZMod p))),
          ∃ (hr : r ∈ R), phi r hr = t := by
    intro t ht
    have htsq : t ^ 2 = (v * ZMod.inv p u) * ((u + v) * b - a ^ 2) := ht
    set x : ZMod p := u * (u + v)⁻¹ * (a + t)
    set y : ZMod p := a - x
    have hadd : x + y = a := by ring
    have hlin : (u + v) * x * ZMod.inv p u - a = t := by
      change (u + v) * (u * (u + v)⁻¹ * (a + t)) * u⁻¹ - a = t
      field_simp [hu, huv]
      ring
    have hsq : ((u + v) * x * ZMod.inv p u - a) ^ 2 = (v * ZMod.inv p u) * ((u + v) * b - a ^ 2) := by
      rw [hlin]
      exact htsq
    have hsum : Prod.mk x (x ^ 2 * ZMod.inv p u) + Prod.mk y (y ^ 2 * ZMod.inv p v) = Prod.mk a b :=
      (scaledParabola_sum_iff_sq p hp u v hu hv huv a b x y).mpr ⟨hadd, hsq⟩
    have hr : Prod.mk (Prod.mk x (x ^ 2 * ZMod.inv p u)) (Prod.mk y (y ^ 2 * ZMod.inv p v)) ∈ R :=
      ⟨⟨x, rfl⟩, ⟨y, rfl⟩, hsum⟩
    exact ⟨Prod.mk (Prod.mk x (x ^ 2 * ZMod.inv p u)) (Prod.mk y (y ^ 2 * ZMod.inv p v)), hr, hlin⟩
  exact Set.ncard_congr phi hmem hinj hsurj

/-- For any ±1 sign vector ε on Fin m and any h, the absolute value of the antidiagonal sum at h is
at most 1 plus twice the absolute value of the sum over strictly ordered pairs s < t with s + t = h.
-/
theorem signAntidiagSum_abs_le_lowerPairs :
    ∀ (m : ℕ), ∀ (ε : Fin m → ℤ), (∀ (s : Fin m), ε s = (1 : ℤ) ∨ ε s = -(1 : ℤ)) →
      ∀ (h : ℕ), abs ((signAntidiagSum m ε h : ℤ) : ℝ) ≤ (1 : ℝ) + (2 : ℝ) * abs ((Finset.sum
      (signLowerPairs m h) (fun (st : Prod (Fin m) (Fin m)) =>
      ε (Prod.fst st) * ε (Prod.snd st)) : ℤ) : ℝ) := by
  intro m ε hε h
  set S := Finset.filter (fun (st : Prod (Fin m) (Fin m)) => st.1.val + st.2.val = h) (Finset.univ : Finset (Prod (Fin m) (Fin m)))
  set L := signLowerPairs m h
  set U := Finset.filter (fun (st : Prod (Fin m) (Fin m)) => st.1.val + st.2.val = h ∧ st.2.val < st.1.val) (Finset.univ : Finset (Prod (Fin m) (Fin m)))
  set D := Finset.filter (fun (st : Prod (Fin m) (Fin m)) => st.1.val + st.2.val = h ∧ st.1.val = st.2.val) (Finset.univ : Finset (Prod (Fin m) (Fin m)))
  -- Partition the antidiagonal S into diagonal, lower, and upper pairs.
  have hS_eq : S = D ∪ (L ∪ U) := by
    ext st
    simp only [S, D, L, U, signLowerPairs, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hsum
      rcases lt_trichotomy st.1.val st.2.val with hlt | heq | hgt
      · right; left; exact ⟨hsum, hlt⟩
      · left; exact ⟨hsum, heq⟩
      · right; right; exact ⟨hsum, hgt⟩
    · rintro (⟨hsum, hcmp⟩ | ⟨hsum, hcmp⟩ | ⟨hsum, hcmp⟩)
      · exact hsum
      · exact hsum
      · exact hsum
  have hLU_disj : Disjoint L U := by
    rw [Finset.disjoint_left]
    intro st hL hU
    have h1 := ((Finset.mem_filter.mp hL).2).2
    have h2 := ((Finset.mem_filter.mp hU).2).2
    omega
  have hD_disj : Disjoint D (L ∪ U) := by
    rw [Finset.disjoint_left]
    intro st hD hLU
    have h1 := ((Finset.mem_filter.mp hD).2).2
    rcases Finset.mem_union.mp hLU with hL | hU
    · have h2 := ((Finset.mem_filter.mp hL).2).2; omega
    · have h2 := ((Finset.mem_filter.mp hU).2).2; omega
  -- Swap bijection equates the upper and lower pair sums.
  have hU_sum :
      Finset.sum U (fun (st : Prod (Fin m) (Fin m)) => ε st.1 * ε st.2) =
        Finset.sum L (fun (st : Prod (Fin m) (Fin m)) => ε st.1 * ε st.2) := by
    apply Finset.sum_bij (fun (st : Prod (Fin m) (Fin m)) (hst : st ∈ U) => Prod.swap st)
    · intro st hst
      have hst' := (Finset.mem_filter.mp hst).2
      simp only [L, signLowerPairs, Finset.mem_filter, Finset.mem_univ, true_and, Prod.fst_swap, Prod.snd_swap]
      exact ⟨by omega, hst'.2⟩
    · intro st1 hst1 st2 hst2 heq
      exact Prod.swap_injective heq
    · intro st hst
      have hst' := (Finset.mem_filter.mp hst).2
      have hmemU : Prod.swap st ∈ U := by
        simp only [U, Finset.mem_filter, Finset.mem_univ, true_and, Prod.fst_swap, Prod.snd_swap]
        exact ⟨by omega, hst'.2⟩
      exact ⟨Prod.swap st, hmemU, Prod.swap_swap st⟩
    · intro st hst
      simp only [Prod.fst_swap, Prod.snd_swap]
      ring
  -- At most one diagonal pair exists, contributing 0 or 1.
  have hD_card : D.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro p1 hp1 p2 hp2
    have h1 := (Finset.mem_filter.mp hp1).2
    have h2 := (Finset.mem_filter.mp hp2).2
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  have hD_sum : Finset.sum D (fun (st : Prod (Fin m) (Fin m)) => ε st.1 * ε st.2) = (D.card : ℤ) := by
    calc Finset.sum D (fun (st : Prod (Fin m) (Fin m)) => ε st.1 * ε st.2)
        = Finset.sum D (fun (st : Prod (Fin m) (Fin m)) => (1 : ℤ)) := by
          apply Finset.sum_congr rfl
          intro st hst
          have heq : st.1 = st.2 := Fin.ext ((Finset.mem_filter.mp hst).2).2
          rw [heq]
          rcases hε st.2 with h1 | hm1
          · rw [h1]; norm_num
          · rw [hm1]; norm_num
      _ = (D.card : ℤ) := by simp
  have hdecomp :
      signAntidiagSum m ε h =
        (D.card : ℤ) + 2 * Finset.sum L (fun (st : Prod (Fin m) (Fin m)) => ε st.1 * ε st.2) := by
    change Finset.sum S (fun (st : Prod (Fin m) (Fin m)) => ε st.1 * ε st.2) =
      (D.card : ℤ) + 2 * Finset.sum L (fun (st : Prod (Fin m) (Fin m)) => ε st.1 * ε st.2)
    rw [hS_eq, Finset.sum_union hD_disj, Finset.sum_union hLU_disj, hD_sum, hU_sum]
    ring
  rw [hdecomp]
  push_cast
  have hD_real : (0 : ℝ) ≤ (D.card : ℝ) ∧ (D.card : ℝ) ≤ (1 : ℝ) :=
    ⟨Nat.cast_nonneg D.card, by exact_mod_cast hD_card⟩
  have htri := abs_add_le (D.card : ℝ)
    ((2 : ℝ) * ((Finset.sum L (fun (st : Prod (Fin m) (Fin m)) => ε st.1 * ε st.2) : ℤ) : ℝ))
  rw [abs_of_nonneg hD_real.1, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at htri
  have hcast_sum :
      ((Finset.sum L (fun (st : Prod (Fin m) (Fin m)) => ε st.1 * ε st.2) : ℤ) : ℝ) =
        Finset.sum L (fun (st : Prod (Fin m) (Fin m)) => (ε st.1 : ℝ) * (ε st.2 : ℝ)) := by
    push_cast
    rfl
  rw [hcast_sum] at htri
  linarith

/-- For all natural numbers m and h, at most m / 2 strictly ordered pairs (s, t) in (Fin m)² satisfy
s + t = h and s < t. -/
theorem signLowerPairs_card_le :
    ∀ (m : ℕ), ∀ (h : ℕ), 2 * Finset.card (signLowerPairs m h) ≤ m := by
  intro m h
  set P := signLowerPairs m h
  set A : Finset (Fin m) := P.image Prod.fst
  set B : Finset (Fin m) := P.image Prod.snd
  -- Both projections are injective on P because s + t = h is fixed.
  have hA : A.card = P.card := by
    apply Finset.card_image_of_injOn
    intro p1 hp1 p2 hp2 hfst
    have hp1' : p1.1.val + p1.2.val = h := ((Finset.mem_filter.mp hp1).2).1
    have hp2' : p2.1.val + p2.2.val = h := ((Finset.mem_filter.mp hp2).2).1
    have h1val : p1.1.val = p2.1.val := congrArg Fin.val hfst
    exact Prod.ext hfst (Fin.ext (by omega))
  have hB : B.card = P.card := by
    apply Finset.card_image_of_injOn
    intro p1 hp1 p2 hp2 hsnd
    have hp1' : p1.1.val + p1.2.val = h := ((Finset.mem_filter.mp hp1).2).1
    have hp2' : p2.1.val + p2.2.val = h := ((Finset.mem_filter.mp hp2).2).1
    have h2val : p1.2.val = p2.2.val := congrArg Fin.val hsnd
    exact Prod.ext (Fin.ext (by omega)) hsnd
  -- Images A and B are disjoint subsets of Fin m because 2 * fst < h < 2 * snd.
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro x hxA hxB
    rcases Finset.mem_image.mp hxA with ⟨p1, hp1, rfl⟩
    rcases Finset.mem_image.mp hxB with ⟨p2, hp2, hxeq⟩
    have h1 := (Finset.mem_filter.mp hp1).2
    have h2 := (Finset.mem_filter.mp hp2).2
    have hval : p2.2.val = p1.1.val := congrArg Fin.val hxeq
    omega
  have hunion : (A ∪ B).card ≤ m := by
    calc (A ∪ B).card ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_le_univ (A ∪ B)
      _ = m := Fintype.card_fin m
  rw [Finset.card_union_of_disjoint hdisj, hA, hB] at hunion
  omega

/-- Summing exp(lam * ∑_{s < t, s + t = h} boolSign(σ s) * boolSign(σ t)) over all σ : Fin m → Bool
yields 2^m * (cosh lam)^|signLowerPairs m h|. -/
theorem signLowerPairs_mgf_eq :
    ∀ (m : ℕ), ∀ (h : ℕ), ∀ (lam : ℝ), Finset.sum (Finset.univ : Finset (Fin m →
      Bool)) (fun (σ : Fin m → Bool) => Real.exp (lam * ((Finset.sum (signLowerPairs m h) (fun
      (st : Prod (Fin m) (Fin m)) => boolSign (σ (Prod.fst st)) * boolSign (σ
      (Prod.snd st))) : ℤ) : ℝ))) = ((2 : ℝ) ^ m) * (Real.cosh lam) ^ (Finset.card
      (signLowerPairs m h)) := by
  intro m h lam
  set P := signLowerPairs m h
  set I : Finset (Fin m) :=
    Finset.filter (fun (s : Fin m) => 2 * s.val < h ∧ h < s.val + m) (Finset.univ : Finset (Fin m))
  have hpartner_lt : ∀ (s : Fin m), s ∈ I → h - s.val < m := by
    intro s hs
    have hs' := (Finset.mem_filter.mp hs).2
    omega
  -- Identify P with I via s ↦ (s, h - s).
  have hI_card : I.card = P.card := by
    apply Finset.card_bij (fun (s : Fin m) (hs : s ∈ I) => Prod.mk s (Fin.mk (h - s.val) (hpartner_lt s hs)))
    · intro s hs
      have hs' := (Finset.mem_filter.mp hs).2
      simp only [P, signLowerPairs, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    · intro s1 hs1 s2 hs2 heq
      exact congrArg Prod.fst heq
    · intro st hst
      have hst' := (Finset.mem_filter.mp hst).2
      have hmemI : st.1 ∈ I := by
        simp only [I, Finset.mem_filter, Finset.mem_univ, true_and]
        have hlt := st.2.isLt
        omega
      exact ⟨st.1, hmemI, Prod.ext rfl (Fin.ext (by dsimp only; omega))⟩
  -- Define the Boolean involution Φ decoupling pairs (s, h - s) for s ∈ I.
  set Phi : (Fin m → Bool) → (Fin m → Bool) := fun (σ : Fin m → Bool) (j : Fin m) =>
    if hj : j ∈ I then (σ j == σ (Fin.mk (h - j.val) (hpartner_lt j hj))) else σ j
  have hpartner_not_I : ∀ (j : Fin m) (hj : j ∈ I), Fin.mk (h - j.val) (hpartner_lt j hj) ∉ I := by
    intro j hj hmem
    have hj' := (Finset.mem_filter.mp hj).2
    have hm' := (Finset.mem_filter.mp hmem).2
    dsimp only at hm'
    omega
  have hPhi_invol : Function.Involutive Phi := by
    intro σ
    funext j
    dsimp only [Phi]
    by_cases hj : j ∈ I
    · have hnot := hpartner_not_I j hj
      rw [dite_eq_left hj, dite_eq_left hj, dite_eq_right hnot]
      cases σ j <;> cases σ (Fin.mk (h - j.val) (hpartner_lt j hj)) <;> rfl
    · rw [dite_eq_right hj, dite_eq_right hj]
  -- Under Φ, the pair sum becomes a linear sum over I.
  have hsum_phi : ∀ (σ : Fin m → Bool),
      Finset.sum P (fun (st : Prod (Fin m) (Fin m)) => boolSign (σ st.1) * boolSign (σ st.2)) =
        Finset.sum I (fun (j : Fin m) => boolSign (Phi σ j)) := by
    intro σ
    symm
    apply Finset.sum_bij (fun (s : Fin m) (hs : s ∈ I) => Prod.mk s (Fin.mk (h - s.val) (hpartner_lt s hs)))
    · intro s hs
      have hs' := (Finset.mem_filter.mp hs).2
      simp only [P, signLowerPairs, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    · intro s1 hs1 s2 hs2 heq
      exact congrArg Prod.fst heq
    · intro st hst
      have hst' := (Finset.mem_filter.mp hst).2
      have hmemI : st.1 ∈ I := by
        simp only [I, Finset.mem_filter, Finset.mem_univ, true_and]
        have hlt := st.2.isLt
        omega
      exact ⟨st.1, hmemI, Prod.ext rfl (Fin.ext (by dsimp only; omega))⟩
    · intro s hs
      dsimp only [Phi]
      rw [dite_eq_left hs]
      cases σ s <;> cases σ (Fin.mk (h - s.val) (hpartner_lt s hs)) <;> rfl
  -- Reindex by Φ and factor the sum of products into a product of single-coordinate sums.
  have hreindex :
      Finset.sum (Finset.univ : Finset (Fin m → Bool))
        (fun (σ : Fin m → Bool) =>
          Real.exp (lam * ((Finset.sum P (fun (st : Prod (Fin m) (Fin m)) => boolSign (σ st.1) * boolSign (σ st.2)) : ℤ) : ℝ))) =
      Finset.sum (Finset.univ : Finset (Fin m → Bool))
        (fun (τ : Fin m → Bool) => Finset.prod (Finset.univ : Finset (Fin m))
          (fun (j : Fin m) => if j ∈ I then Real.exp (lam * (boolSign (τ j) : ℝ)) else (1 : ℝ))) := by
    have hstep1 :
        Finset.sum (Finset.univ : Finset (Fin m → Bool))
          (fun (σ : Fin m → Bool) =>
            Real.exp (lam * ((Finset.sum P (fun (st : Prod (Fin m) (Fin m)) => boolSign (σ st.1) * boolSign (σ st.2)) : ℤ) : ℝ))) =
        Finset.sum (Finset.univ : Finset (Fin m → Bool))
          (fun (τ : Fin m → Bool) => Real.exp (lam * ((Finset.sum I (fun (j : Fin m) => boolSign (τ j)) : ℤ) : ℝ))) := by
      apply Finset.sum_bij (fun (σ : Fin m → Bool) (hσ : σ ∈ (Finset.univ : Finset (Fin m → Bool))) => Phi σ)
      · intro σ hσ; exact Finset.mem_univ (Phi σ)
      · intro σ1 hσ1 σ2 hσ2 heq; exact hPhi_invol.injective heq
      · intro τ hτ; exact ⟨Phi τ, Finset.mem_univ (Phi τ), hPhi_invol τ⟩
      · intro σ hσ; rw [hsum_phi σ]
    rw [hstep1]
    apply Finset.sum_congr rfl
    intro τ hτ
    push_cast
    rw [Finset.mul_sum, Real.exp_sum, ← Finset.prod_filter]
    have hfilt : Finset.filter (fun (j : Fin m) => j ∈ I) (Finset.univ : Finset (Fin m)) = I := by
      ext j; simp
    rw [hfilt]
  rw [hreindex]
  have hfactor :
      Finset.sum (Finset.univ : Finset (Fin m → Bool))
        (fun (τ : Fin m → Bool) => Finset.prod (Finset.univ : Finset (Fin m))
          (fun (j : Fin m) => if j ∈ I then Real.exp (lam * (boolSign (τ j) : ℝ)) else (1 : ℝ))) =
      Finset.prod (Finset.univ : Finset (Fin m))
        (fun (j : Fin m) => Finset.sum (Finset.univ : Finset Bool)
          (fun (b : Bool) => if j ∈ I then Real.exp (lam * (boolSign b : ℝ)) else (1 : ℝ))) := by
    symm
    exact Fintype.prod_sum (fun (j : Fin m) (b : Bool) =>
      if j ∈ I then Real.exp (lam * (boolSign b : ℝ)) else (1 : ℝ))
  rw [hfactor]
  have hcoord :
      Finset.prod (Finset.univ : Finset (Fin m))
        (fun (j : Fin m) => Finset.sum (Finset.univ : Finset Bool)
          (fun (b : Bool) => if j ∈ I then Real.exp (lam * (boolSign b : ℝ)) else (1 : ℝ))) =
      Finset.prod (Finset.univ : Finset (Fin m))
        (fun (j : Fin m) => (2 : ℝ) * (if j ∈ I then Real.cosh lam else (1 : ℝ))) := by
    apply Finset.prod_congr rfl
    intro j hj_u
    by_cases hj : j ∈ I
    · simp only [Fintype.sum_bool, ite_eq_left hj, boolSign, cond]
      rw [Real.cosh_eq]
      norm_num
      ring
    · simp only [Fintype.sum_bool, ite_eq_right hj]
      norm_num
  rw [hcoord, Finset.prod_mul_distrib]
  have hpow2 : Finset.prod (Finset.univ : Finset (Fin m)) (fun (j : Fin m) => (2 : ℝ)) = (2 : ℝ) ^ m := by
    simp
  have hcosh :
      Finset.prod (Finset.univ : Finset (Fin m)) (fun (j : Fin m) => if j ∈ I then Real.cosh lam else (1 : ℝ)) =
        (Real.cosh lam) ^ P.card := by
    rw [← Finset.prod_filter]
    have hfilt : Finset.filter (fun (j : Fin m) => j ∈ I) (Finset.univ : Finset (Fin m)) = I := by
      ext j; simp
    rw [hfilt, Finset.prod_const, hI_card]
  rw [hpow2, hcosh]

/-- For an odd prime p and nonzero slopes u, v in ZMod p with u + v ≠ 0, combines the square-root
representation count, upper bound ≤ 2, exact Jacobi symbol formula 1 + (u/p)(v/p)(((u + v) b -
a²)/p), and symmetric off-diagonal pair characterization for scaled parabolas. -/
theorem scaledParabola_rep_legendre_and_pair :
    ∀ (p : ℕ), Nat.Prime p → p ≠ 2 → ∀ (u : ZMod p), ∀ (v : ZMod p), u ≠ (0 : ZMod p) →
      v ≠ (0 : ZMod p) → u + v ≠ (0 : ZMod p) → ∀ (a : ZMod p),
      ∀ (b : ZMod p), Set.ncard (Set.ofPred (fun (r : Prod (Prod (ZMod p) (ZMod p)) (Prod (ZMod p)
      (ZMod p))) => (∃ (x : ZMod p), Prod.mk x (x ^ 2 * ZMod.inv p u) = Prod.fst r) ∧
      (∃ (y : ZMod p), Prod.mk y (y ^ 2 * ZMod.inv p v) = Prod.snd r) ∧
      Prod.fst r + Prod.snd r = Prod.mk a b)) = Set.ncard (Set.ofPred (fun (t : ZMod p) => t ^ 2 =
      (v * ZMod.inv p u) * ((u + v) * b - a ^ 2))) ∧ Set.ncard (Set.ofPred (fun (t : ZMod p) => t ^ 2 =
      (v * ZMod.inv p u) * ((u + v) * b - a ^ 2))) ≤ 2 ∧ (Set.ncard (Set.ofPred (fun (t : ZMod p) =>
      t ^ 2 = (v * ZMod.inv p u) * ((u + v) * b - a ^ 2))) : ℤ) =
      (1 : ℤ) + jacobiSym (ZMod.val u : ℤ) p * jacobiSym (ZMod.val v : ℤ) p * jacobiSym (ZMod.val
      ((u + v) * b - a ^ 2) : ℤ) p ∧ (∀ (t : ZMod p), t ^ 2 =
      (v * ZMod.inv p u) * ((u + v) * b - a ^ 2) → t ≠ (0 : ZMod p) → ∃ (x₁ : ZMod p), ∃ (y₁ : ZMod p),
      ∃ (x₂ : ZMod p), ∃ (y₂ : ZMod p), x₁ ≠ x₂ ∧ x₁ * ZMod.inv p u =
      a * ZMod.inv p (u + v) + t * ZMod.inv p (u + v) ∧ x₂ * ZMod.inv p u =
      a * ZMod.inv p (u + v) - t * ZMod.inv p (u + v) ∧ Prod.mk x₁ (x₁ ^ 2 * ZMod.inv p u) + Prod.mk y₁
      (y₁ ^ 2 * ZMod.inv p v) = Prod.mk a b ∧ Prod.mk x₂ (x₂ ^ 2 * ZMod.inv p u) + Prod.mk y₂
      (y₂ ^ 2 * ZMod.inv p v) = Prod.mk a b ∧ (∀ (x : ZMod p),
      ∀ (y : ZMod p), Prod.mk x (x ^ 2 * ZMod.inv p u) + Prod.mk y (y ^ 2 * ZMod.inv p v) =
      Prod.mk a b → (x = x₁ ∧ y = y₁) ∨ (x = x₂ ∧ y = y₂))) := by
  intro p hp hp2 u v hu hv huv a b
  have hrep := scaledParabola_rep_ncard_eq p hp u v hu hv huv a b
  have hle2 := zmod_square_root_card_le_two p hp ((v * ZMod.inv p u) * ((u + v) * b - a ^ 2))
  have hjac := zmod_square_root_ncard_eq_jacobi p hp hp2 ((v * ZMod.inv p u) * ((u + v) * b - a ^ 2))
  rw [zmod_jacobi_mul_inv_eq p hp u v ((u + v) * b - a ^ 2) hu] at hjac
  have hpair := scaledParabola_offDiag_pair p hp hp2 u v hu hv huv a b
  exact ⟨hrep, hle2, hjac, hpair⟩

/-- For m ≥ 2 and any natural number h, at most (2 / m^4) * 2^m sign assignments σ : Fin m → Bool
have antidiagonal sum at h exceeding 1 + 4 √(m log m) in absolute value. -/
theorem signAntidiag_bad_card_le :
    ∀ (m : ℕ), 2 ≤ m → ∀ (h : ℕ), ((Finset.card (Finset.filter (fun (σ : Fin m →
      Bool) => (1 : ℝ) + (4 : ℝ) * Real.sqrt ((m : ℝ) * Real.log (m : ℝ)) < abs ((signAntidiagSum m (fun
      (s : Fin m) => boolSign (σ s)) h : ℤ) : ℝ)) (Finset.univ : Finset (Fin m →
      Bool))) : ℕ) : ℝ) ≤ ((2 : ℝ) / ((m : ℝ) ^ 4)) * ((2 : ℝ) ^ m) := by
  intro m hm h
  set P := signLowerPairs m h
  set Bad := Finset.filter (fun (σ : Fin m → Bool) =>
    (1 : ℝ) + (4 : ℝ) * Real.sqrt ((m : ℝ) * Real.log (m : ℝ)) <
      abs ((signAntidiagSum m (fun (s : Fin m) => boolSign (σ s)) h : ℤ) : ℝ))
    (Finset.univ : Finset (Fin m → Bool))
  set t : ℝ := (2 : ℝ) * Real.sqrt ((m : ℝ) * Real.log (m : ℝ))
  set lam : ℝ := (2 : ℝ) * t / (m : ℝ)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm_gt1 : (1 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 1 < m)
  have hlog_pos : (0 : ℝ) < Real.log (m : ℝ) := Real.log_pos hm_gt1
  have hmlog_nonneg : (0 : ℝ) ≤ (m : ℝ) * Real.log (m : ℝ) := le_of_lt (mul_pos hm_pos hlog_pos)
  have ht_pos : (0 : ℝ) < t := mul_pos (by norm_num) (Real.sqrt_pos.mpr (mul_pos hm_pos hlog_pos))
  have hlam_pos : (0 : ℝ) < lam := div_pos (mul_pos (by norm_num) ht_pos) hm_pos
  set Y : (Fin m → Bool) → ℝ := fun (σ : Fin m → Bool) =>
    ((Finset.sum P (fun (st : Prod (Fin m) (Fin m)) => boolSign (σ st.1) * boolSign (σ st.2)) : ℤ) : ℝ)
  -- Exponential Markov inequality for Y(σ) and -Y(σ).
  have hmarkov :
      Real.exp (lam * t) * (Bad.card : ℝ) ≤
        Finset.sum (Finset.univ : Finset (Fin m → Bool))
          (fun (σ : Fin m → Bool) => Real.exp (lam * Y σ) + Real.exp ((-lam) * Y σ)) := by
    have hstep1 :
        Real.exp (lam * t) * (Bad.card : ℝ) =
          Finset.sum Bad (fun (σ : Fin m → Bool) => Real.exp (lam * t)) := by
      simp [mul_comm]
    rw [hstep1]
    calc Finset.sum Bad (fun (σ : Fin m → Bool) => Real.exp (lam * t))
        ≤ Finset.sum Bad (fun (σ : Fin m → Bool) => Real.exp (lam * Y σ) + Real.exp ((-lam) * Y σ)) := by
          apply Finset.sum_le_sum
          intro σ hσ
          have hbad : (1 : ℝ) + (4 : ℝ) * Real.sqrt ((m : ℝ) * Real.log (m : ℝ)) <
              abs ((signAntidiagSum m (fun (s : Fin m) => boolSign (σ s)) h : ℤ) : ℝ) :=
            (Finset.mem_filter.mp hσ).2
          have hsign : ∀ (s : Fin m), boolSign (σ s) = (1 : ℤ) ∨ boolSign (σ s) = -(1 : ℤ) := by
            intro s; cases σ s <;> simp [boolSign]
          have hle := signAntidiagSum_abs_le_lowerPairs m (fun (s : Fin m) => boolSign (σ s)) hsign h
          have hY_gt : t < abs (Y σ) := by
            dsimp only [t, Y, P] at *
            linarith
          have hexp_le : Real.exp (lam * t) ≤ Real.exp (lam * abs (Y σ)) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_of_lt hY_gt) (le_of_lt hlam_pos))
          rcases le_or_gt 0 (Y σ) with hnn | hneg
          · rw [abs_of_nonneg hnn] at hexp_le
            linarith [Real.exp_pos ((-lam) * Y σ)]
          · rw [abs_of_neg hneg] at hexp_le
            have hmul : lam * -(Y σ) = (-lam) * Y σ := by ring
            rw [hmul] at hexp_le
            linarith [Real.exp_pos (lam * Y σ)]
      _ ≤ Finset.sum (Finset.univ : Finset (Fin m → Bool))
            (fun (σ : Fin m → Bool) => Real.exp (lam * Y σ) + Real.exp ((-lam) * Y σ)) := by
          apply Finset.sum_le_univ_sum_of_nonneg
          intro σ
          linarith [Real.exp_pos (lam * Y σ), Real.exp_pos ((-lam) * Y σ)]
  -- Evaluate the MGF sum and bound cosh(lam)^|P| ≤ exp(m * lam^2 / 4).
  have hmgf_sum :
      Finset.sum (Finset.univ : Finset (Fin m → Bool))
        (fun (σ : Fin m → Bool) => Real.exp (lam * Y σ) + Real.exp ((-lam) * Y σ)) =
      (2 : ℝ) * ((2 : ℝ) ^ m) * (Real.cosh lam) ^ P.card := by
    rw [Finset.sum_add_distrib, signLowerPairs_mgf_eq m h lam, signLowerPairs_mgf_eq m h (-lam), Real.cosh_neg]
    ring
  have hcosh_pow : (Real.cosh lam) ^ P.card ≤ Real.exp ((m : ℝ) * lam ^ 2 / 4) := by
    have h1 : (Real.cosh lam) ^ P.card ≤ (Real.exp (lam ^ 2 / 2)) ^ P.card :=
      pow_le_pow_left₀ (le_trans (by norm_num) (Real.one_le_cosh lam)) (Real.cosh_le_exp_half_sq lam) P.card
    rw [← Real.exp_natCast_mul] at h1
    have hcard_le : (P.card : ℝ) ≤ (m : ℝ) / 2 := by
      have hc : (2 : ℝ) * (P.card : ℝ) ≤ (m : ℝ) := by exact_mod_cast signLowerPairs_card_le m h
      linarith
    have h2 : (P.card : ℝ) * (lam ^ 2 / 2) ≤ (m : ℝ) * lam ^ 2 / 4 := by
      have hsq : (0 : ℝ) ≤ lam ^ 2 := sq_nonneg lam
      nlinarith
    exact le_trans h1 (Real.exp_le_exp.mpr h2)
  have hbound1 :
      Real.exp (lam * t) * (Bad.card : ℝ) ≤ (2 : ℝ) * ((2 : ℝ) ^ m) * Real.exp ((m : ℝ) * lam ^ 2 / 4) := by
    rw [hmgf_sum] at hmarkov
    have hcoeff : (0 : ℝ) ≤ (2 : ℝ) * ((2 : ℝ) ^ m) := by positivity
    exact le_trans hmarkov (mul_le_mul_of_nonneg_left hcosh_pow hcoeff)
  have hexp_simp : Real.exp ((m : ℝ) * lam ^ 2 / 4 - lam * t) = (1 : ℝ) / ((m : ℝ) ^ 4) := by
    have hexp_arg : (m : ℝ) * lam ^ 2 / 4 - lam * t = -(4 : ℝ) * Real.log (m : ℝ) := by
      have ht_sq : t ^ 2 = (4 : ℝ) * ((m : ℝ) * Real.log (m : ℝ)) := by
        dsimp only [t]
        rw [mul_pow, Real.sq_sqrt hmlog_nonneg]
        ring
      have hm_ne : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
      dsimp only [lam]
      field_simp [hm_ne]
      nlinarith [ht_sq]
    rw [hexp_arg]
    have hneg : -(4 : ℝ) * Real.log (m : ℝ) = -(((4 : ℕ) : ℝ) * Real.log (m : ℝ)) := by norm_num
    rw [hneg, Real.exp_neg, Real.exp_natCast_mul, Real.exp_log hm_pos, one_div]
  have hfinal :
      (Bad.card : ℝ) ≤ (2 : ℝ) * ((2 : ℝ) ^ m) * Real.exp ((m : ℝ) * lam ^ 2 / 4 - lam * t) := by
    have hpos : (0 : ℝ) < Real.exp (lam * t) := Real.exp_pos (lam * t)
    have hmul : Real.exp (lam * t) * (Bad.card : ℝ) ≤
        Real.exp (lam * t) * ((2 : ℝ) * ((2 : ℝ) ^ m) * Real.exp ((m : ℝ) * lam ^ 2 / 4 - lam * t)) := by
      calc Real.exp (lam * t) * (Bad.card : ℝ)
          ≤ (2 : ℝ) * ((2 : ℝ) ^ m) * Real.exp ((m : ℝ) * lam ^ 2 / 4) := hbound1
        _ = Real.exp (lam * t) * ((2 : ℝ) * ((2 : ℝ) ^ m) * Real.exp ((m : ℝ) * lam ^ 2 / 4 - lam * t)) := by
          rw [Real.exp_sub]
          field_simp [ne_of_gt hpos]
    exact le_of_mul_le_mul_left hmul hpos
  rw [hexp_simp] at hfinal
  calc (Bad.card : ℝ) ≤ (2 : ℝ) * ((2 : ℝ) ^ m) * ((1 : ℝ) / ((m : ℝ) ^ 4)) := hfinal
    _ = ((2 : ℝ) / ((m : ℝ) ^ 4)) * ((2 : ℝ) ^ m) := by ring

/-- For m ≥ 2, balanced signs ε, an odd prime p, and a slope progression u_s = t₀ + s realizing ε
with nonzero pairwise sums, the modular sum ∑_{s + t ≡ h mod m} R_{P_s, P_t}(a, b) differs from m by
at most 8 √(m log m) + 2. -/
theorem scaledParabola_modular_sum_bound :
    ∀ (m : ℕ), 2 ≤ m → ∀ (ε : Fin m → ℤ), (∀ (h : ℕ), h < 2 * m →
      abs ((signAntidiagSum m ε h : ℤ) : ℝ) ≤ (1 : ℝ) + (4 : ℝ) * Real.sqrt ((m : ℝ) * Real.log
      (m : ℝ))) → ∀ (p : ℕ), Nat.Prime p → p ≠ 2 → ∀ (t₀ : ZMod p), (∀ (s : Fin m),
      t₀ + (Fin.val s : ZMod p) ≠ (0 : ZMod p) ∧ jacobiSym (ZMod.val (t₀ +
      (Fin.val s : ZMod p)) : ℤ) p = ε s) → (∀ (s : Fin m),
      ∀ (t : Fin m), (t₀ + (Fin.val s : ZMod p)) + (t₀ + (Fin.val t : ZMod p)) ≠ (0 : ZMod p)) →
      ∀ (a : ZMod p), ∀ (b : ZMod p), ∀ (h : ZMod m), abs (((Finset.sum (Finset.filter (fun (st : Prod
      (Fin m) (Fin m)) => ((Fin.val (Prod.fst st) + Fin.val (Prod.snd st) : ℕ) : ZMod m) =
      h) (Finset.univ : Finset (Prod (Fin m) (Fin m)))) (fun (st : Prod (Fin m) (Fin m)) =>
      Set.ncard (Set.ofPred (fun (r : Prod (Prod (ZMod p) (ZMod p)) (Prod (ZMod p) (ZMod p))) =>
      Membership.mem (scaledParabola p (t₀ + (Fin.val (Prod.fst st) : ZMod p))) (Prod.fst r) ∧
      Membership.mem (scaledParabola p (t₀ + (Fin.val (Prod.snd st) : ZMod p))) (Prod.snd r) ∧
      Prod.fst r + Prod.snd r = Prod.mk a b))) : ℕ) : ℝ) - (m : ℝ)) ≤
      (8 : ℝ) * Real.sqrt ((m : ℝ) * Real.log (m : ℝ)) + (2 : ℝ) := by
  intro m hm ε hε_bal p hp hp2 t₀ hu_prop hu_sum_nz a b h
  have hpFact : Fact (Nat.Prime p) := Fact.mk hp
  have hm_ne0 : NeZero m := ⟨by omega⟩
  set u : Fin m → ZMod p := fun (s : Fin m) => t₀ + (s.val : ZMod p)
  set S : Finset (Prod (Fin m) (Fin m)) :=
    Finset.filter (fun (st : Prod (Fin m) (Fin m)) => ((st.1.val + st.2.val : ℕ) : ZMod m) = h)
      (Finset.univ : Finset (Prod (Fin m) (Fin m)))
  set h₀ : ℕ := ZMod.val h
  have hh₀_lt : h₀ < m := ZMod.val_lt h
  set S1 : Finset (Prod (Fin m) (Fin m)) :=
    Finset.filter (fun (st : Prod (Fin m) (Fin m)) => st.1.val + st.2.val = h₀)
      (Finset.univ : Finset (Prod (Fin m) (Fin m)))
  set S2 : Finset (Prod (Fin m) (Fin m)) :=
    Finset.filter (fun (st : Prod (Fin m) (Fin m)) => st.1.val + st.2.val = h₀ + m)
      (Finset.univ : Finset (Prod (Fin m) (Fin m)))
  -- S has cardinality m and partitions disjointly into integer-sum slices S1 and S2.
  have hS_card : S.card = m := by
    have hbij : (Finset.univ : Finset (Fin m)).card = S.card := by
      apply Finset.card_bij (fun (s : Fin m) (hs : s ∈ (Finset.univ : Finset (Fin m))) =>
        Prod.mk s (Fin.mk (ZMod.val (h - (s.val : ZMod m))) (ZMod.val_lt (h - (s.val : ZMod m)))))
      · intro s hs
        have hmod : ((s.val + ZMod.val (h - (s.val : ZMod m)) : ℕ) : ZMod m) = h := by
          simp only [Nat.cast_add, ZMod.natCast_zmod_val]; ring
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ (Prod.mk s (Fin.mk (ZMod.val (h - (s.val : ZMod m))) (ZMod.val_lt (h - (s.val : ZMod m))))), hmod⟩
      · intro s1 hs1 s2 hs2 heq; exact congrArg Prod.fst heq
      · intro st hst
        have hst' := (Finset.mem_filter.mp hst).2
        have ht_eq : Fin.mk (ZMod.val (h - (st.1.val : ZMod m))) (ZMod.val_lt (h - (st.1.val : ZMod m))) = st.2 := by
          have ht_cast : (st.2.val : ZMod m) = h - (st.1.val : ZMod m) := by
            have hsum : (st.1.val : ZMod m) + (st.2.val : ZMod m) = h := by simpa [Nat.cast_add] using hst'
            exact eq_sub_of_add_eq' hsum
          apply Fin.ext
          dsimp only
          rw [← ht_cast, ZMod.val_natCast_of_lt st.2.isLt]
        exact ⟨st.1, Finset.mem_univ st.1, Prod.ext rfl ht_eq⟩
    rw [← hbij, Finset.card_univ, Fintype.card_fin]
  have hS_part : S = S1 ∪ S2 := by
    ext st
    simp only [S, S1, S2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hmod
      have hval : (st.1.val + st.2.val) % m = h₀ := by
        have hv := congrArg ZMod.val hmod
        rw [ZMod.val_natCast] at hv
        exact hv
      have hlt : st.1.val + st.2.val < 2 * m := by have h1 := st.1.isLt; have h2 := st.2.isLt; omega
      have hdiv := Nat.div_add_mod (st.1.val + st.2.val) m
      have hq_lt : (st.1.val + st.2.val) / m < 2 :=
        Nat.div_lt_of_lt_mul (show st.1.val + st.2.val < m * 2 by omega)
      have hq_cases : (st.1.val + st.2.val) / m = 0 ∨ (st.1.val + st.2.val) / m = 1 := by
        generalize (st.1.val + st.2.val) / m = k at hq_lt
        omega
      rcases hq_cases with hq0 | hq1
      · left; rw [hq0, mul_zero, zero_add, hval] at hdiv; exact hdiv.symm
      · right; rw [hq1, mul_one, hval] at hdiv; omega
    · rintro (heq | heq)
      · rw [heq]; exact ZMod.natCast_zmod_val h
      · rw [heq, Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_self, add_zero]
  have hS_disj : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]
    intro st h1 h2
    have e1 := (Finset.mem_filter.mp h1).2
    have e2 := (Finset.mem_filter.mp h2).2
    omega
  -- Evaluate each summand in ℤ via Part 1 and factor out the constant slope sum on S1 and S2.
  set R : Prod (Fin m) (Fin m) → ℕ := fun (st : Prod (Fin m) (Fin m)) =>
    Set.ncard (Set.ofPred (fun (r : Prod (Prod (ZMod p) (ZMod p)) (Prod (ZMod p) (ZMod p))) =>
      Membership.mem (scaledParabola p (u st.1)) (Prod.fst r) ∧
      Membership.mem (scaledParabola p (u st.2)) (Prod.snd r) ∧
      Prod.fst r + Prod.snd r = Prod.mk a b))
  have hR_int : ∀ (st : Prod (Fin m) (Fin m)),
      (R st : ℤ) = (1 : ℤ) + ε st.1 * ε st.2 * jacobiSym (ZMod.val ((u st.1 + u st.2) * b - a ^ 2) : ℤ) p := by
    intro st
    have h1 := scaledParabola_rep_legendre_and_pair p hp hp2 (u st.1) (u st.2)
      (hu_prop st.1).1 (hu_prop st.2).1 (hu_sum_nz st.1 st.2) a b
    have hR_eq : R st = Set.ncard (Set.ofPred (fun (t : ZMod p) =>
        t ^ 2 = (u st.2 * ZMod.inv p (u st.1)) * ((u st.1 + u st.2) * b - a ^ 2))) := h1.1
    rw [hR_eq, h1.2.2.1, (hu_prop st.1).2, (hu_prop st.2).2]
  set H1 : ZMod p := 2 * t₀ + (h₀ : ZMod p)
  set H2 : ZMod p := 2 * t₀ + ((h₀ + m : ℕ) : ZMod p)
  have hsum_int :
      ((Finset.sum S R : ℕ) : ℤ) - (m : ℤ) =
        signAntidiagSum m ε h₀ * jacobiSym (ZMod.val (H1 * b - a ^ 2) : ℤ) p +
        signAntidiagSum m ε (h₀ + m) * jacobiSym (ZMod.val (H2 * b - a ^ 2) : ℤ) p := by
    have hcast : ((Finset.sum S R : ℕ) : ℤ) = Finset.sum S (fun (st : Prod (Fin m) (Fin m)) => (R st : ℤ)) := by
      push_cast; rfl
    rw [hcast]
    have hsub : Finset.sum S (fun (st : Prod (Fin m) (Fin m)) => (R st : ℤ)) - (m : ℤ) =
        Finset.sum S (fun (st : Prod (Fin m) (Fin m)) =>
          ε st.1 * ε st.2 * jacobiSym (ZMod.val ((u st.1 + u st.2) * b - a ^ 2) : ℤ) p) := by
      have h1 : Finset.sum S (fun (st : Prod (Fin m) (Fin m)) => (R st : ℤ)) =
          Finset.sum S (fun (st : Prod (Fin m) (Fin m)) => (1 : ℤ)) +
          Finset.sum S (fun (st : Prod (Fin m) (Fin m)) =>
            ε st.1 * ε st.2 * jacobiSym (ZMod.val ((u st.1 + u st.2) * b - a ^ 2) : ℤ) p) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro st hst; exact hR_int st
      rw [h1]
      have hones : Finset.sum S (fun (st : Prod (Fin m) (Fin m)) => (1 : ℤ)) = (m : ℤ) := by simp [hS_card]
      rw [hones]; ring
    rw [hsub, hS_part, Finset.sum_union hS_disj]
    have hS1_eq : Finset.sum S1 (fun (st : Prod (Fin m) (Fin m)) =>
          ε st.1 * ε st.2 * jacobiSym (ZMod.val ((u st.1 + u st.2) * b - a ^ 2) : ℤ) p) =
        signAntidiagSum m ε h₀ * jacobiSym (ZMod.val (H1 * b - a ^ 2) : ℤ) p := by
      rw [signAntidiagSum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro st hst
      have hst' := (Finset.mem_filter.mp hst).2
      have hH : u st.1 + u st.2 = H1 := by dsimp only [u, H1]; rw [← hst', Nat.cast_add]; ring
      rw [hH]
    have hS2_eq : Finset.sum S2 (fun (st : Prod (Fin m) (Fin m)) =>
          ε st.1 * ε st.2 * jacobiSym (ZMod.val ((u st.1 + u st.2) * b - a ^ 2) : ℤ) p) =
        signAntidiagSum m ε (h₀ + m) * jacobiSym (ZMod.val (H2 * b - a ^ 2) : ℤ) p := by
      rw [signAntidiagSum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro st hst
      have hst' := (Finset.mem_filter.mp hst).2
      have hH : u st.1 + u st.2 = H2 := by dsimp only [u, H2]; rw [← hst', Nat.cast_add]; ring
      rw [hH]
    rw [hS1_eq, hS2_eq]
  have hjac_le1 : ∀ (k : ℤ), abs ((jacobiSym k p : ℤ) : ℝ) ≤ (1 : ℝ) := by
    intro k
    rcases jacobiSym.trichotomy k p with h0 | h1 | hm1
    · rw [h0]; norm_num
    · rw [h1]; norm_num
    · rw [hm1]; norm_num
  have hreal_eq :
      ((Finset.sum S R : ℕ) : ℝ) - (m : ℝ) =
        ((signAntidiagSum m ε h₀ : ℤ) : ℝ) * ((jacobiSym (ZMod.val (H1 * b - a ^ 2) : ℤ) p : ℤ) : ℝ) +
        ((signAntidiagSum m ε (h₀ + m) : ℤ) : ℝ) * ((jacobiSym (ZMod.val (H2 * b - a ^ 2) : ℤ) p : ℤ) : ℝ) := by
    have hc := congrArg (fun (x : ℤ) => (x : ℝ)) hsum_int
    simpa [Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_natCast] using hc
  rw [hreal_eq]
  have hb1 := hε_bal h₀ (by omega)
  have hb2 := hε_bal (h₀ + m) (by omega)
  have hj1 := hjac_le1 (ZMod.val (H1 * b - a ^ 2) : ℤ)
  have hj2 := hjac_le1 (ZMod.val (H2 * b - a ^ 2) : ℤ)
  have ht1 : abs (((signAntidiagSum m ε h₀ : ℤ) : ℝ) * ((jacobiSym (ZMod.val (H1 * b - a ^ 2) : ℤ) p : ℤ) : ℝ)) ≤
      (1 : ℝ) + (4 : ℝ) * Real.sqrt ((m : ℝ) * Real.log (m : ℝ)) := by
    rw [abs_mul]
    calc abs ((signAntidiagSum m ε h₀ : ℤ) : ℝ) * abs ((jacobiSym (ZMod.val (H1 * b - a ^ 2) : ℤ) p : ℤ) : ℝ)
        ≤ abs ((signAntidiagSum m ε h₀ : ℤ) : ℝ) * 1 := mul_le_mul_of_nonneg_left hj1 (abs_nonneg ((signAntidiagSum m ε h₀ : ℤ) : ℝ))
      _ = abs ((signAntidiagSum m ε h₀ : ℤ) : ℝ) := mul_one (abs ((signAntidiagSum m ε h₀ : ℤ) : ℝ))
      _ ≤ (1 : ℝ) + (4 : ℝ) * Real.sqrt ((m : ℝ) * Real.log (m : ℝ)) := hb1
  have ht2 : abs (((signAntidiagSum m ε (h₀ + m) : ℤ) : ℝ) * ((jacobiSym (ZMod.val (H2 * b - a ^ 2) : ℤ) p : ℤ) : ℝ)) ≤
      (1 : ℝ) + (4 : ℝ) * Real.sqrt ((m : ℝ) * Real.log (m : ℝ)) := by
    rw [abs_mul]
    calc abs ((signAntidiagSum m ε (h₀ + m) : ℤ) : ℝ) * abs ((jacobiSym (ZMod.val (H2 * b - a ^ 2) : ℤ) p : ℤ) : ℝ)
        ≤ abs ((signAntidiagSum m ε (h₀ + m) : ℤ) : ℝ) * 1 := mul_le_mul_of_nonneg_left hj2 (abs_nonneg ((signAntidiagSum m ε (h₀ + m) : ℤ) : ℝ))
      _ = abs ((signAntidiagSum m ε (h₀ + m) : ℤ) : ℝ) := mul_one (abs ((signAntidiagSum m ε (h₀ + m) : ℤ) : ℝ))
      _ ≤ (1 : ℝ) + (4 : ℝ) * Real.sqrt ((m : ℝ) * Real.log (m : ℝ)) := hb2
  have htri := abs_add_le
    (((signAntidiagSum m ε h₀ : ℤ) : ℝ) * ((jacobiSym (ZMod.val (H1 * b - a ^ 2) : ℤ) p : ℤ) : ℝ))
    (((signAntidiagSum m ε (h₀ + m) : ℤ) : ℝ) * ((jacobiSym (ZMod.val (H2 * b - a ^ 2) : ℤ) p : ℤ) : ℝ))
  linarith

/-- For every integer m ≥ 2, there exists a ±1 sign function ε on Fin m such that every antidiagonal
sum ∑_{s + t = h} ε(s) ε(t) (for h < 2 m) has absolute value at most 1 + 4 √(m log m). -/
theorem exists_balanced_signs :
    ∀ (m : ℕ), 2 ≤ m → ∃ (ε : Fin m → ℤ), (∀ (s : Fin m), ε s = (1 : ℤ) ∨ ε s = -(1 : ℤ)) ∧
      (∀ (h : ℕ), h < 2 * m → abs (((Finset.sum (Finset.filter (fun (st : Prod (Fin m) (Fin m)) =>
      Fin.val (Prod.fst st) + Fin.val (Prod.snd st) = h) (Finset.univ : Finset (Prod (Fin m) (Fin m))))
      (fun (st : Prod (Fin m) (Fin m)) => ε (Prod.fst st) * ε (Prod.snd st)) : ℤ) : ℝ)) ≤
      (1 : ℝ) + (4 : ℝ) * Real.sqrt ((m : ℝ) * Real.log (m : ℝ))) := by
  intro m hm
  set Bad : ℕ → Finset (Fin m → Bool) := fun (h : ℕ) =>
    Finset.filter (fun (σ : Fin m → Bool) =>
      (1 : ℝ) + (4 : ℝ) * Real.sqrt ((m : ℝ) * Real.log (m : ℝ)) <
        abs ((signAntidiagSum m (fun (s : Fin m) => boolSign (σ s)) h : ℤ) : ℝ))
      (Finset.univ : Finset (Fin m → Bool))
  set AllBad : Finset (Fin m → Bool) := (Finset.range (2 * m)).biUnion Bad
  -- Union bound over all 2m values of h shows |AllBad| < 2^m.
  have hcard_lt : (AllBad.card : ℝ) < (2 : ℝ) ^ m := by
    have hbi : (AllBad.card : ℝ) ≤ Finset.sum (Finset.range (2 * m)) (fun (h : ℕ) => ((Bad h).card : ℝ)) := by
      exact_mod_cast Finset.card_biUnion_le
    have hsum_le :
        Finset.sum (Finset.range (2 * m)) (fun (h : ℕ) => ((Bad h).card : ℝ)) ≤
          ((2 * m : ℕ) : ℝ) * (((2 : ℝ) / ((m : ℝ) ^ 4)) * ((2 : ℝ) ^ m)) := by
      calc Finset.sum (Finset.range (2 * m)) (fun (h : ℕ) => ((Bad h).card : ℝ))
          ≤ Finset.sum (Finset.range (2 * m)) (fun (h : ℕ) => ((2 : ℝ) / ((m : ℝ) ^ 4)) * ((2 : ℝ) ^ m)) := by
            apply Finset.sum_le_sum
            intro h hh
            exact signAntidiag_bad_card_le m hm h
        _ = ((2 * m : ℕ) : ℝ) * (((2 : ℝ) / ((m : ℝ) ^ 4)) * ((2 : ℝ) ^ m)) := by simp
    have hm_ge2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
    have hfrac_lt : ((2 * m : ℕ) : ℝ) * ((2 : ℝ) / ((m : ℝ) ^ 4)) < (1 : ℝ) := by
      have hm3 : (8 : ℝ) ≤ (m : ℝ) ^ 3 := by
        have h1 : (2 : ℝ) ^ 3 ≤ (m : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) hm_ge2 3
        linarith [show (2 : ℝ) ^ 3 = 8 by norm_num]
      have hsimp : ((2 * m : ℕ) : ℝ) * ((2 : ℝ) / ((m : ℝ) ^ 4)) = (4 : ℝ) / ((m : ℝ) ^ 3) := by
        push_cast
        have hm_ne : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
        field_simp [hm_ne]
        ring
      rw [hsimp, div_lt_one (by positivity)]
      linarith
    have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    calc (AllBad.card : ℝ)
        ≤ ((2 * m : ℕ) : ℝ) * (((2 : ℝ) / ((m : ℝ) ^ 4)) * ((2 : ℝ) ^ m)) := le_trans hbi hsum_le
      _ = (((2 * m : ℕ) : ℝ) * ((2 : ℝ) / ((m : ℝ) ^ 4))) * ((2 : ℝ) ^ m) := by ring
      _ < (1 : ℝ) * ((2 : ℝ) ^ m) := mul_lt_mul_of_pos_right hfrac_lt h2m_pos
      _ = (2 : ℝ) ^ m := one_mul ((2 : ℝ) ^ m)
  have huniv_card : ((Finset.univ : Finset (Fin m → Bool)).card : ℝ) = (2 : ℝ) ^ m := by
    have hc : (Finset.univ : Finset (Fin m → Bool)).card = 2 ^ m := by simp
    exact_mod_cast hc
  have hlt_nat : AllBad.card < (Finset.univ : Finset (Fin m → Bool)).card := by
    exact_mod_cast (huniv_card.symm ▸ hcard_lt)
  have hne : ((Finset.univ : Finset (Fin m → Bool)) \ AllBad).Nonempty := by
    rw [← Finset.ne_empty_iff_nonempty]
    intro hemp
    have hsub : (Finset.univ : Finset (Fin m → Bool)) ⊆ AllBad := Finset.sdiff_eq_empty_iff_subset.mp hemp
    have hle := Finset.card_le_card hsub
    omega
  rcases hne with ⟨σ, hσ⟩
  have hnot_bad : σ ∉ AllBad := (Finset.mem_sdiff.mp hσ).2
  have hvals : ∀ (s : Fin m), boolSign (σ s) = (1 : ℤ) ∨ boolSign (σ s) = -(1 : ℤ) := by
    intro s; cases σ s <;> simp [boolSign]
  have hbound : ∀ (h : ℕ), h < 2 * m →
      abs ((signAntidiagSum m (fun (s : Fin m) => boolSign (σ s)) h : ℤ) : ℝ) ≤
        (1 : ℝ) + (4 : ℝ) * Real.sqrt ((m : ℝ) * Real.log (m : ℝ)) := by
    intro h hh
    have hnot_h : σ ∉ Bad h := by
      intro hmem
      exact hnot_bad (Finset.mem_biUnion.mpr ⟨h, Finset.mem_range.mpr hh, hmem⟩)
    have hnot_lt : ¬ ((1 : ℝ) + (4 : ℝ) * Real.sqrt ((m : ℝ) * Real.log (m : ℝ)) <
        abs ((signAntidiagSum m (fun (s : Fin m) => boolSign (σ s)) h : ℤ) : ℝ)) := by
      intro hlt
      exact hnot_h (Finset.mem_filter.mpr ⟨Finset.mem_univ σ, hlt⟩)
    exact not_lt.mp hnot_lt
  exact ⟨fun (s : Fin m) => boolSign (σ s), hvals, hbound⟩

end Erdos66

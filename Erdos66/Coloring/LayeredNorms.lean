module

public import Erdos66.Coloring.Basic

/-! # Separating symmetric pairs by the layered norms of Shi and Dong -/

@[expose] public section

namespace Erdos66

/-- For every block index j < k and offset r < 2j + 1, the combined coordinate index j² + r is
strictly less than k². -/
theorem blockIndex_lt_sq :
    ∀ (k : ℕ), ∀ (j : Fin k), ∀ (r : Fin (2 * Fin.val j + 1)), (Fin.val j) ^ 2 + Fin.val r < k ^ 2 := by
  intro k j r
  have hj_le : Fin.val j + 1 ≤ k := j.isLt
  have hsq_le : (Fin.val j + 1) ^ 2 ≤ k ^ 2 := Nat.pow_le_pow_left hj_le 2
  have hlt_block : (Fin.val j) ^ 2 + Fin.val r < (Fin.val j + 1) ^ 2 := by
    have hr : Fin.val r < 2 * Fin.val j + 1 := r.isLt
    nlinarith
  exact lt_of_lt_of_le hlt_block hsq_le

/-- For every index i < k², its integer square root j = ⌊√i⌋ is strictly less than k and satisfies
j² ≤ i < (j + 1)². -/
theorem blockIndex_sqrt_bounds :
    ∀ (k : ℕ), ∀ (i : Fin (k ^ 2)), Nat.sqrt (Fin.val i) < k ∧ (Nat.sqrt (Fin.val i)) ^ 2 ≤ Fin.val i ∧
      Fin.val i < (Nat.sqrt (Fin.val i) + 1) ^ 2 := by
  intro k i
  have hlo : (Nat.sqrt (Fin.val i)) ^ 2 ≤ Fin.val i := by
    simpa [sq] using Nat.sqrt_le (Fin.val i)
  have hhi : Fin.val i < (Nat.sqrt (Fin.val i) + 1) ^ 2 := by
    simpa [sq] using Nat.lt_succ_sqrt (Fin.val i)
  have hlt : Nat.sqrt (Fin.val i) < k := by
    by_contra hge
    have hk_le : k ≤ Nat.sqrt (Fin.val i) := Nat.le_of_not_lt hge
    have hsq_le : k ^ 2 ≤ (Nat.sqrt (Fin.val i)) ^ 2 := Nat.pow_le_pow_left hk_le 2
    exact Nat.not_lt_of_ge (le_trans hsq_le hlo) i.isLt
  exact ⟨hlt, hlo, hhi⟩

/-- For any prime ℓ, d × d matrix A over ZMod ℓ, and scalar c in ZMod ℓ, the scaled characteristic
polynomial c · charpoly(A) evaluates at s to c · det(sI - A), has zero coefficients above degree d,
and has degree-d coefficient equal to c. -/
theorem zmod_scaled_charpoly_props :
    ∀ (ℓ : ℕ), Nat.Prime ℓ → ∀ (d : ℕ), ∀ (A : Matrix (Fin d) (Fin d) (ZMod ℓ)),
      ∀ (c : ZMod ℓ), (∀ (s : ZMod ℓ), Polynomial.eval s (Polynomial.C c * Matrix.charpoly A) =
      c * Matrix.det (Matrix.scalar (Fin d) s - A)) ∧ (∀ (m : ℕ), d < m →
      AddMonoidAlgebra.coeff (Polynomial.C c * Matrix.charpoly A) m = (0 : ZMod ℓ)) ∧
      AddMonoidAlgebra.coeff (Polynomial.C c * Matrix.charpoly A) d = c := by
  intro ℓ hℓ d A c
  have hℓFact : Fact (Nat.Prime ℓ) := Fact.mk hℓ
  have hdeg : (Matrix.charpoly A).natDegree = d := by
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hmonic : (Matrix.charpoly A).Monic := Matrix.charpoly_monic A
  have heval : ∀ (s : ZMod ℓ),
      Polynomial.eval s (Polynomial.C c * Matrix.charpoly A) =
        c * Matrix.det (Matrix.scalar (Fin d) s - A) := by
    intro s
    rw [Polynomial.eval_mul, Polynomial.eval_C, Matrix.eval_charpoly]
  have hhi : ∀ (m : ℕ), d < m →
      AddMonoidAlgebra.coeff (Polynomial.C c * Matrix.charpoly A) m = (0 : ZMod ℓ) := by
    intro m hm
    rw [Polynomial.coeff_C_mul]
    have hzero : AddMonoidAlgebra.coeff (Matrix.charpoly A) m = (0 : ZMod ℓ) :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    rw [hzero, mul_zero]
  have htop : AddMonoidAlgebra.coeff (Polynomial.C c * Matrix.charpoly A) d = c := by
    rw [Polynomial.coeff_C_mul]
    have hlead : AddMonoidAlgebra.coeff (Matrix.charpoly A) d = (1 : ZMod ℓ) := by
      have heq : AddMonoidAlgebra.coeff (Matrix.charpoly A) d =
          AddMonoidAlgebra.coeff (Matrix.charpoly A) (Matrix.charpoly A).natDegree :=
        congrArg (AddMonoidAlgebra.coeff (Matrix.charpoly A)) hdeg.symm
      rw [heq]
      exact hmonic.leadingCoeff
    rw [hlead, mul_one]
  exact ⟨heval, hhi, htop⟩

/-- The odd difference polynomial Q(X) - Q(-X) associated with a polynomial Q over ZMod ℓ. -/
noncomputable def zmodOddDiffPoly : ∀ (ℓ : ℕ), Polynomial (ZMod ℓ) → Polynomial (ZMod ℓ) :=
  fun (ℓ : ℕ) (Q : Polynomial (ZMod ℓ)) => Q - Polynomial.comp Q (-(Polynomial.X : Polynomial (ZMod ℓ)))

/-- If a polynomial P over ZMod ℓ has a nonzero d-th coefficient and all coefficients above degree d
vanish, then P is nonzero, has degree d, and has leading coefficient equal to its d-th coefficient.
-/
theorem zmod_poly_natDegree_and_leadingCoeff_of_top_coeff :
    ∀ (ℓ : ℕ), ∀ (P : Polynomial (ZMod ℓ)), ∀ (d : ℕ), AddMonoidAlgebra.coeff P d ≠ (0 : ZMod ℓ) →
      (∀ (m : ℕ), d < m → AddMonoidAlgebra.coeff P m = (0 : ZMod ℓ)) → P ≠ (0 : Polynomial (ZMod ℓ)) ∧
      Polynomial.natDegree P = d ∧ Polynomial.leadingCoeff P = AddMonoidAlgebra.coeff P d := by
  intro ℓ P d hne hzero
  have hPne : P ≠ 0 := by
    intro h0
    rw [h0, Polynomial.coeff_zero] at hne
    exact hne rfl
  have hle : Polynomial.natDegree P ≤ d := by
    by_contra hgt
    have hlt : d < Polynomial.natDegree P := Nat.lt_of_not_ge hgt
    have hlc_zero : Polynomial.leadingCoeff P = 0 := hzero (Polynomial.natDegree P) hlt
    exact (Polynomial.leadingCoeff_ne_zero.mpr hPne) hlc_zero
  have hge : d ≤ Polynomial.natDegree P := Polynomial.le_natDegree_of_ne_zero hne
  have hdeg : Polynomial.natDegree P = d := le_antisymm hle hge
  have hlc : Polynomial.leadingCoeff P = AddMonoidAlgebra.coeff P d := by
    rw [Polynomial.leadingCoeff, hdeg]
  exact ⟨hPne, hdeg, hlc⟩

/-- For every natural number k, the sum of the first k odd natural numbers 2j + 1 equals k². -/
theorem sum_odd_eq_sq :
    ∀ (k : ℕ), Finset.sum (Finset.range k) (fun (j : ℕ) => 2 * j + 1) = k ^ 2 := by
  intro k
  induction k with
  | zero =>
    simp
  | succ m ih =>
    -- Peel off the top odd summand 2m + 1 and apply the induction hypothesis.
    rw [Finset.sum_range_succ, ih]
    ring

/-- Substituting -X into a polynomial Q over ZMod ℓ multiplies its m-th coefficient by (-1)^m for
every natural number m. -/
theorem zmod_poly_coeff_comp_neg_X :
    ∀ (ℓ : ℕ), ∀ (Q : Polynomial (ZMod ℓ)), ∀ (m : ℕ), AddMonoidAlgebra.coeff (Polynomial.comp Q
      (-(Polynomial.X : Polynomial (ZMod ℓ)))) m = (-1 : ZMod ℓ) ^ m * AddMonoidAlgebra.coeff Q m := by
  intro ℓ Q
  -- Verify preservation under addition and on single monomials, then apply polynomial induction.
  have hadd :
      ∀ (p : Polynomial (ZMod ℓ)), ∀ (q : Polynomial (ZMod ℓ)),
        (∀ (m : ℕ),
          AddMonoidAlgebra.coeff (Polynomial.comp p (-(Polynomial.X : Polynomial (ZMod ℓ)))) m =
            (-1 : ZMod ℓ) ^ m * AddMonoidAlgebra.coeff p m) →
        (∀ (m : ℕ),
          AddMonoidAlgebra.coeff (Polynomial.comp q (-(Polynomial.X : Polynomial (ZMod ℓ)))) m =
            (-1 : ZMod ℓ) ^ m * AddMonoidAlgebra.coeff q m) →
        ∀ (m : ℕ),
          AddMonoidAlgebra.coeff (Polynomial.comp (p + q) (-(Polynomial.X : Polynomial (ZMod ℓ)))) m =
            (-1 : ZMod ℓ) ^ m * AddMonoidAlgebra.coeff (p + q) m := by
    intro p q hp hq m
    rw [Polynomial.add_comp, Polynomial.coeff_add, Polynomial.coeff_add, hp m, hq m, mul_add]
  have hmon_step :
      ∀ (n : ℕ), ∀ (a : ZMod ℓ), ∀ (m : ℕ),
        AddMonoidAlgebra.coeff
          (Polynomial.comp (Polynomial.monomial n a) (-(Polynomial.X : Polynomial (ZMod ℓ)))) m =
          (-1 : ZMod ℓ) ^ m * AddMonoidAlgebra.coeff (Polynomial.monomial n a) m := by
    intro n a m
    have hmon :
        Polynomial.comp (Polynomial.monomial n a) (-(Polynomial.X : Polynomial (ZMod ℓ))) =
          Polynomial.monomial n (a * (-1 : ZMod ℓ) ^ n) := by
      rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
        Polynomial.pow_comp, Polynomial.X_comp]
      have hneg1 : (-1 : Polynomial (ZMod ℓ)) = Polynomial.C (-1 : ZMod ℓ) := by
        rw [map_neg, map_one]
      have hneg : (-(Polynomial.X : Polynomial (ZMod ℓ))) ^ n =
          Polynomial.C ((-1 : ZMod ℓ) ^ n) * (Polynomial.X : Polynomial (ZMod ℓ)) ^ n := by
        rw [neg_eq_neg_one_mul, mul_pow, hneg1, ← map_pow]
      rw [hneg, ← mul_assoc, ← map_mul, Polynomial.C_mul_X_pow_eq_monomial]
    rw [hmon, Polynomial.coeff_monomial, Polynomial.coeff_monomial]
    simp only [Finsupp.single_apply]
    by_cases hnm : n = m
    · subst hnm
      simp [mul_comm]
    · simp [Ne.symm hnm]
  exact Polynomial.induction_on' Q hadd hmon_step

/-- For any function f : ℕ → ZMod ℓ and natural number n, summing f over 0 ≤ m < 2n equals summing
the consecutive pairs f(2r) + f(2r + 1) over 0 ≤ r < n. -/
theorem zmod_sum_range_two_mul :
    ∀ (ℓ : ℕ), ∀ (n : ℕ), ∀ (f : ℕ → ZMod ℓ), Finset.sum (Finset.range (2 * n)) f =
      Finset.sum (Finset.range n) (fun (r : ℕ) => f (2 * r) + f (2 * r + 1)) := by
  intro ℓ n f
  induction n with
  | zero =>
    simp
  | succ m ih =>
    have hmul : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
    rw [hmul, Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ]
    ring

/-- Extracts the j-th block slice of length 2j + 1 from a vector in (ZMod ℓ)^{k²} by reading
coordinates at positions j² + r for 0 ≤ r < 2j + 1. -/
noncomputable def blockSlice :
    ∀ (k : ℕ), ∀ (ℓ : ℕ), ∀ (j : Fin k), (Fin (k ^ 2) → ZMod ℓ) → Fin (2 * Fin.val j + 1) → ZMod ℓ :=
  fun (k : ℕ) (ℓ : ℕ) (j : Fin k) (x : Fin (k ^ 2) → ZMod ℓ) (r : Fin (2 * Fin.val j + 1)) =>
    x (Fin.mk ((Fin.val j) ^ 2 + Fin.val r) (blockIndex_lt_sq k j r))

/-- For every prime ℓ and positive integer d, there exists an anisotropic degree-d homogeneous map N
: (Fin d → ZMod ℓ) → ZMod ℓ such that every affine line s ↦ N(y + s·h) is evaluated by a polynomial
Q of degree at most d with degree-d coefficient N(h) and constant value N(y) when h = 0. -/
theorem exists_zmod_anisotropic_norm_with_linePoly :
    ∀ (ℓ : ℕ), Nat.Prime ℓ → ∀ (d : ℕ), 1 ≤ d → ∃ (N : (Fin d → ZMod ℓ) → ZMod ℓ), (∀ (x : Fin d →
      ZMod ℓ), N x ≠ (0 : ZMod ℓ) ↔ (∃ (r : Fin d), x r ≠ (0 : ZMod ℓ))) ∧ (∀ (c : ZMod ℓ),
      ∀ (x : Fin d → ZMod ℓ), N (fun (r : Fin d) => c * x r) = c ^ d * N x) ∧ (∀ (y : Fin d → ZMod ℓ),
      ∀ (h : Fin d → ZMod ℓ), ∃ (Q : Polynomial (ZMod ℓ)), (∀ (s : ZMod ℓ), Polynomial.eval s Q =
      N (fun (r : Fin d) => y r + s * h r)) ∧ (∀ (m : ℕ), d < m →
      AddMonoidAlgebra.coeff Q m = (0 : ZMod ℓ)) ∧ AddMonoidAlgebra.coeff Q d = N h ∧
      ((∀ (r : Fin d), h r = (0 : ZMod ℓ)) → Q = Polynomial.C (N y))) := by
  intro ℓ hℓ d hd
  have hℓFact : Fact (Nat.Prime ℓ) := Fact.mk hℓ
  have hd0 : d ≠ 0 := Nat.pos_iff_ne_zero.mp hd
  -- Realize E = GaloisField ℓ d as a d-dimensional vector space over ZMod ℓ.
  let E : Type := GaloisField ℓ d
  have hfin : Module.finrank (ZMod ℓ) E = d := GaloisField.finrank ℓ hd0
  let B : Module.Basis (Fin d) (ZMod ℓ) E := Module.finBasisOfFinrankEq (ZMod ℓ) E hfin
  let φ : (Fin d → ZMod ℓ) ≃ₗ[ZMod ℓ] E := B.equivFun.symm
  let N : (Fin d → ZMod ℓ) → ZMod ℓ := fun (x : Fin d → ZMod ℓ) => Algebra.norm (ZMod ℓ) (φ x)
  -- Anisotropy follows from Algebra.norm_eq_zero_iff and injectivity of φ.
  have hAniso : ∀ (x : Fin d → ZMod ℓ),
      N x ≠ (0 : ZMod ℓ) ↔ (∃ (r : Fin d), x r ≠ (0 : ZMod ℓ)) := by
    intro x
    have hnorm : Algebra.norm (ZMod ℓ) (φ x) ≠ 0 ↔ φ x ≠ 0 :=
      not_congr Algebra.norm_eq_zero_iff
    have hphi : φ x ≠ 0 ↔ x ≠ 0 := map_ne_zero_iff φ φ.injective
    have hvec : x ≠ 0 ↔ ∃ (r : Fin d), x r ≠ (0 : ZMod ℓ) := Function.ne_iff
    exact hnorm.trans (hphi.trans hvec)
  -- Degree-d homogeneity follows from Algebra.norm_algebraMap.
  have hHom : ∀ (c : ZMod ℓ), ∀ (x : Fin d → ZMod ℓ),
      N (fun (r : Fin d) => c * x r) = c ^ d * N x := by
    intro c x
    have hvec : (fun (r : Fin d) => c * x r) = c • x := rfl
    change Algebra.norm (ZMod ℓ) (φ (fun (r : Fin d) => c * x r)) =
      c ^ d * Algebra.norm (ZMod ℓ) (φ x)
    rw [hvec, map_smul, Algebra.smul_def, map_mul, Algebra.norm_algebraMap, hfin]
  -- Construct the line-norm polynomial Q for every y, h : Fin d → ZMod ℓ.
  have hLine : ∀ (y : Fin d → ZMod ℓ), ∀ (h : Fin d → ZMod ℓ),
      ∃ (Q : Polynomial (ZMod ℓ)),
        (∀ (s : ZMod ℓ), Polynomial.eval s Q = N (fun (r : Fin d) => y r + s * h r)) ∧
        (∀ (m : ℕ), d < m → AddMonoidAlgebra.coeff Q m = (0 : ZMod ℓ)) ∧
        AddMonoidAlgebra.coeff Q d = N h ∧
        ((∀ (r : Fin d), h r = (0 : ZMod ℓ)) → Q = Polynomial.C (N y)) := by
    intro y h
    by_cases hh : ∀ (r : Fin d), h r = (0 : ZMod ℓ)
    · -- Degenerate case h = 0: Q is the constant polynomial C (N y).
      have hQeval : ∀ (s : ZMod ℓ),
          Polynomial.eval s (Polynomial.C (N y)) = N (fun (r : Fin d) => y r + s * h r) := by
        intro s
        have heq : (fun (r : Fin d) => y r + s * h r) = y := by
          funext r
          rw [hh r, mul_zero, add_zero]
        rw [Polynomial.eval_C, heq]
      have hQhi : ∀ (m : ℕ), d < m →
          AddMonoidAlgebra.coeff (Polynomial.C (N y)) m = (0 : ZMod ℓ) := by
        intro m hm
        have hm0 : m ≠ 0 := by omega
        simp [Polynomial.coeff_C, hm0]
      have hQtop : AddMonoidAlgebra.coeff (Polynomial.C (N y)) d = N h := by
        have hh0 : h = 0 := funext hh
        have hNh : N h = 0 := by
          change Algebra.norm (ZMod ℓ) (φ h) = 0
          rw [hh0, map_zero]
          exact Algebra.norm_eq_zero_iff.mpr rfl
        simp [Polynomial.coeff_C, hd0, hNh]
      exact ⟨Polynomial.C (N y), hQeval, hQhi, hQtop, fun h0 => rfl⟩
    · -- Nondegenerate case h ≠ 0: scale the characteristic polynomial of lmul(-h⁻¹ y).
      have hh_ne : h ≠ 0 := fun h0 => hh (fun r => congrFun h0 r)
      have hphi_h_ne : φ h ≠ 0 := (map_ne_zero_iff φ φ.injective).mpr hh_ne
      let z : E := -((φ h)⁻¹ * φ y)
      let A : Matrix (Fin d) (Fin d) (ZMod ℓ) :=
        LinearMap.toMatrix B B (Algebra.lmul (ZMod ℓ) E z)
      let Q : Polynomial (ZMod ℓ) := Polynomial.C (N h) * Matrix.charpoly A
      have hprops := zmod_scaled_charpoly_props ℓ hℓ d A (N h)
      have hQeval : ∀ (s : ZMod ℓ),
          Polynomial.eval s Q = N (fun (r : Fin d) => y r + s * h r) := by
        intro s
        rw [hprops.1 s]
        -- Identify s·I - A with the matrix of left multiplication by algebraMap(s) - z.
        have hmat :
            Matrix.scalar (Fin d) s - A =
              LinearMap.toMatrix B B (Algebra.lmul (ZMod ℓ) E (algebraMap (ZMod ℓ) E s - z)) := by
          have hsc :
              Matrix.scalar (Fin d) s =
                LinearMap.toMatrix B B (Algebra.lmul (ZMod ℓ) E (algebraMap (ZMod ℓ) E s)) := by
            rw [AlgHom.commutes (Algebra.lmul (ZMod ℓ) E) s, LinearMap.toMatrix_algebraMap]
          rw [hsc, ← map_sub, ← map_sub]
        have hdet :
            Matrix.det (Matrix.scalar (Fin d) s - A) =
              Algebra.norm (ZMod ℓ) (algebraMap (ZMod ℓ) E s - z) := by
          rw [hmat, LinearMap.det_toMatrix, ← Algebra.norm_apply]
        -- Multiply by N h = norm(φ h) and simplify φ h * (algebraMap s - z) = φ(y + s·h).
        have hprod :
            φ h * (algebraMap (ZMod ℓ) E s - z) = φ (fun (r : Fin d) => y r + s * h r) := by
          have hlin : φ (fun (r : Fin d) => y r + s * h r) = φ y + s • φ h := by
            have hvec : (fun (r : Fin d) => y r + s * h r) = y + s • h := rfl
            rw [hvec, map_add, map_smul]
          rw [hlin]
          change φ h * (algebraMap (ZMod ℓ) E s - -((φ h)⁻¹ * φ y)) = φ y + s • φ h
          rw [sub_neg_eq_add, mul_add, mul_inv_cancel_left₀ hphi_h_ne, Algebra.smul_def,
            mul_comm (φ h) (algebraMap (ZMod ℓ) E s), add_comm]
        change Algebra.norm (ZMod ℓ) (φ h) * Matrix.det (Matrix.scalar (Fin d) s - A) =
          Algebra.norm (ZMod ℓ) (φ (fun (r : Fin d) => y r + s * h r))
        rw [hdet, ← map_mul, hprod]
      exact ⟨Q, hQeval, hprops.2.1, hprops.2.2, fun h0 => False.elim (hh h0)⟩
  exact ⟨N, hAniso, hHom, hLine⟩

/-- For every polynomial Q over ZMod ℓ, the odd difference polynomial P(X) = Q(X) - Q(-X) evaluates
at s to Q(s) - Q(-s) and satisfies the odd symmetry P(-X) = -P(X). -/
theorem zmodOddDiffPoly_eval_and_odd :
    ∀ (ℓ : ℕ), ∀ (Q : Polynomial (ZMod ℓ)), (∀ (s : ZMod ℓ), Polynomial.eval s (zmodOddDiffPoly ℓ Q) =
      Polynomial.eval s Q - Polynomial.eval (-s) Q) ∧ Polynomial.comp (zmodOddDiffPoly ℓ Q)
      (-(Polynomial.X : Polynomial (ZMod ℓ))) = -(zmodOddDiffPoly ℓ Q) := by
  intro ℓ Q
  constructor
  · intro s
    unfold zmodOddDiffPoly
    rw [Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_neg, Polynomial.eval_X]
  · unfold zmodOddDiffPoly
    rw [Polynomial.sub_comp, Polynomial.comp_assoc, Polynomial.neg_comp, Polynomial.X_comp,
      neg_neg, Polynomial.comp_X, neg_sub]

/-- For any polynomial Q over ZMod ℓ, the odd difference polynomial Q(X) - Q(-X) has zero even
coefficients, doubles every odd coefficient of Q, preserves vanishing of coefficients above any
degree bound d, and vanishes on constant polynomials. -/
theorem zmodOddDiffPoly_coeffs :
    ∀ (ℓ : ℕ), ∀ (Q : Polynomial (ZMod ℓ)), (∀ (r : ℕ), AddMonoidAlgebra.coeff (zmodOddDiffPoly ℓ Q)
      (2 * r) = (0 : ZMod ℓ)) ∧ (∀ (r : ℕ), AddMonoidAlgebra.coeff (zmodOddDiffPoly ℓ Q) (2 * r + 1) =
      (2 : ZMod ℓ) * AddMonoidAlgebra.coeff Q (2 * r + 1)) ∧ (∀ (d : ℕ), (∀ (m : ℕ), d < m →
      AddMonoidAlgebra.coeff Q m = (0 : ZMod ℓ)) → ∀ (m : ℕ), d < m →
      AddMonoidAlgebra.coeff (zmodOddDiffPoly ℓ Q) m = (0 : ZMod ℓ)) ∧
      (∀ (a : ZMod ℓ), zmodOddDiffPoly ℓ (Polynomial.C a) = (0 : Polynomial (ZMod ℓ))) := by
  intro ℓ Q
  have hcoeff : ∀ (m : ℕ),
      AddMonoidAlgebra.coeff (zmodOddDiffPoly ℓ Q) m =
        (1 - (-1 : ZMod ℓ) ^ m) * AddMonoidAlgebra.coeff Q m := by
    intro m
    unfold zmodOddDiffPoly
    rw [Polynomial.coeff_sub, zmod_poly_coeff_comp_neg_X]
    ring
  have heven : ∀ (r : ℕ), AddMonoidAlgebra.coeff (zmodOddDiffPoly ℓ Q) (2 * r) = (0 : ZMod ℓ) := by
    intro r
    rw [hcoeff (2 * r)]
    have hpow : (-1 : ZMod ℓ) ^ (2 * r) = 1 := by
      rw [pow_mul]
      norm_num
    rw [hpow, sub_self, zero_mul]
  have hodd : ∀ (r : ℕ),
      AddMonoidAlgebra.coeff (zmodOddDiffPoly ℓ Q) (2 * r + 1) =
        (2 : ZMod ℓ) * AddMonoidAlgebra.coeff Q (2 * r + 1) := by
    intro r
    rw [hcoeff (2 * r + 1)]
    have hpow : (-1 : ZMod ℓ) ^ (2 * r + 1) = -1 := by
      rw [pow_succ, pow_mul]
      norm_num
    rw [hpow]
    ring
  have hdeg : ∀ (d : ℕ), (∀ (m : ℕ), d < m → AddMonoidAlgebra.coeff Q m = (0 : ZMod ℓ)) →
      ∀ (m : ℕ), d < m → AddMonoidAlgebra.coeff (zmodOddDiffPoly ℓ Q) m = (0 : ZMod ℓ) := by
    intro d hQ m hm
    rw [hcoeff m, hQ m hm, mul_zero]
  have hconst : ∀ (a : ZMod ℓ), zmodOddDiffPoly ℓ (Polynomial.C a) = (0 : Polynomial (ZMod ℓ)) := by
    intro a
    unfold zmodOddDiffPoly
    rw [Polynomial.C_comp, sub_self]
  exact ⟨heven, hodd, hdeg, hconst⟩

/-- Every nonzero polynomial P over ZMod ℓ of odd degree 2·jstar + 1 with vanishing even
coefficients factors in evaluation as P(s) = s · R(s²) for a nonzero polynomial R of degree jstar.
-/
theorem zmod_oddPoly_factor_sq :
    ∀ (ℓ : ℕ), ∀ (jstar : ℕ), ∀ (P : Polynomial (ZMod ℓ)), P ≠ (0 : Polynomial (ZMod ℓ)) →
      Polynomial.natDegree P = 2 * jstar + 1 → (∀ (r : ℕ), AddMonoidAlgebra.coeff P (2 * r) =
      (0 : ZMod ℓ)) → ∃ (R : Polynomial (ZMod ℓ)), R ≠ (0 : Polynomial (ZMod ℓ)) ∧
      Polynomial.natDegree R = jstar ∧ (∀ (s : ZMod ℓ), Polynomial.eval s P =
      s * Polynomial.eval (s ^ 2) R) := by
  intro ℓ jstar P hPne hPdeg hPeven
  -- Build R(T) as the sum of coeff P (2r + 1) · T^r over 0 ≤ r ≤ jstar.
  let R : Polynomial (ZMod ℓ) :=
    Finset.sum (Finset.range (jstar + 1))
      (fun (r : ℕ) => Polynomial.monomial r (AddMonoidAlgebra.coeff P (2 * r + 1)))
  have hRcoeff : ∀ (m : ℕ),
      AddMonoidAlgebra.coeff R m =
        if m ≤ jstar then AddMonoidAlgebra.coeff P (2 * m + 1) else (0 : ZMod ℓ) := by
    intro m
    have hsum : AddMonoidAlgebra.coeff R m =
        Finset.sum (Finset.range (jstar + 1))
          (fun (r : ℕ) =>
            AddMonoidAlgebra.coeff (Polynomial.monomial r (AddMonoidAlgebra.coeff P (2 * r + 1))) m) :=
      map_sum (Polynomial.lcoeff (ZMod ℓ) m)
        (fun (r : ℕ) => Polynomial.monomial r (AddMonoidAlgebra.coeff P (2 * r + 1)))
        (Finset.range (jstar + 1))
    rw [hsum]
    simp only [Polynomial.coeff_monomial, Finsupp.single_apply]
    by_cases hm : m ≤ jstar
    · have hmem : m ∈ Finset.range (jstar + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hm)
      simp only [hm, ite_true]
      rw [Finset.sum_eq_single m]
      · simp
      · intro r hr hrm
        simp [Ne.symm hrm]
      · intro hnot
        exact False.elim (hnot hmem)
    · simp only [hm, ite_false]
      apply Finset.sum_eq_zero
      intro r hr
      have hrle : r ≤ jstar := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      have hne : m ≠ r := fun h => hm (h ▸ hrle)
      simp [hne]
  -- Deduce that R is nonzero of degree jstar.
  have hRtop : AddMonoidAlgebra.coeff R jstar ≠ 0 := by
    rw [hRcoeff jstar]
    simp only [le_refl, ite_true]
    rw [← hPdeg]
    exact Polynomial.leadingCoeff_ne_zero.mpr hPne
  have hRzero : ∀ (m : ℕ), jstar < m → AddMonoidAlgebra.coeff R m = 0 := by
    intro m hm
    rw [hRcoeff m]
    simp [Nat.not_le_of_gt hm]
  have hRdeg_info := zmod_poly_natDegree_and_leadingCoeff_of_top_coeff ℓ R jstar hRtop hRzero
  -- Verify P(s) = s · R(s²) by pairing even and odd terms in the coefficient expansion.
  have heval : ∀ (s : ZMod ℓ), Polynomial.eval s P = s * Polynomial.eval (s ^ 2) R := by
    intro s
    rw [Polynomial.eval_eq_sum_range, hPdeg]
    have hrange : 2 * jstar + 1 + 1 = 2 * (jstar + 1) := by omega
    rw [hrange, zmod_sum_range_two_mul ℓ (jstar + 1)]
    have hReval :
        Polynomial.eval (s ^ 2) R =
          Finset.sum (Finset.range (jstar + 1))
            (fun (r : ℕ) => AddMonoidAlgebra.coeff P (2 * r + 1) * (s ^ 2) ^ r) := by
      have hsum :
          Polynomial.eval (s ^ 2) R =
            Finset.sum (Finset.range (jstar + 1))
              (fun (r : ℕ) =>
                Polynomial.eval (s ^ 2)
                  (Polynomial.monomial r (AddMonoidAlgebra.coeff P (2 * r + 1)))) :=
        map_sum (Polynomial.evalRingHom (s ^ 2))
          (fun (r : ℕ) => Polynomial.monomial r (AddMonoidAlgebra.coeff P (2 * r + 1)))
          (Finset.range (jstar + 1))
      rw [hsum]
      apply Finset.sum_congr rfl
      intro r hr
      exact Polynomial.eval_monomial
    rw [hReval, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r hr
    rw [hPeven r, zero_mul, zero_add, pow_succ, pow_mul]
    ring
  exact ⟨R, hRdeg_info.1, hRdeg_info.2.1, heval⟩

/-- If two vectors in (ZMod ℓ)^{k²} agree on every coordinate i in the interval [j², (j + 1)²), then
their j-th block slices are equal. -/
theorem blockSlice_congr :
    ∀ (k : ℕ), ∀ (ℓ : ℕ), ∀ (j : Fin k), ∀ (x : Fin (k ^ 2) → ZMod ℓ), ∀ (z : Fin (k ^ 2) →
      ZMod ℓ), (∀ (i : Fin (k ^ 2)), (Fin.val j) ^ 2 ≤ Fin.val i → Fin.val i < (Fin.val j + 1) ^ 2 →
      x i = z i) → blockSlice k ℓ j x = blockSlice k ℓ j z := by
  intro k ℓ j x z hxz
  funext r
  unfold blockSlice
  have hlo : (Fin.val j) ^ 2 ≤ (Fin.val j) ^ 2 + Fin.val r :=
    Nat.le_add_right ((Fin.val j) ^ 2) (Fin.val r)
  have hhi : (Fin.val j) ^ 2 + Fin.val r < (Fin.val j + 1) ^ 2 := by
    have hr : Fin.val r < 2 * Fin.val j + 1 := r.isLt
    nlinarith
  exact hxz (Fin.mk ((Fin.val j) ^ 2 + Fin.val r) (blockIndex_lt_sq k j r)) hlo hhi

/-- The j-th block slice of a vector x in (ZMod ℓ)^{k²} has a nonzero entry if and only if x has a
nonzero coordinate in the interval [j², (j + 1)²). -/
theorem blockSlice_ne_zero_iff :
    ∀ (k : ℕ), ∀ (ℓ : ℕ), ∀ (j : Fin k), ∀ (x : Fin (k ^ 2) →
      ZMod ℓ), (∃ (r : Fin (2 * Fin.val j + 1)), blockSlice k ℓ j x r ≠ (0 : ZMod ℓ)) ↔
      (∃ (i : Fin (k ^ 2)), (Fin.val j) ^ 2 ≤ Fin.val i ∧ Fin.val i < (Fin.val j + 1) ^ 2 ∧
      x i ≠ (0 : ZMod ℓ)) := by
  intro k ℓ j x
  constructor
  · rintro ⟨r, hr⟩
    have hlo : (Fin.val j) ^ 2 ≤ (Fin.val j) ^ 2 + Fin.val r :=
      Nat.le_add_right ((Fin.val j) ^ 2) (Fin.val r)
    have hhi : (Fin.val j) ^ 2 + Fin.val r < (Fin.val j + 1) ^ 2 := by
      have hrlt : Fin.val r < 2 * Fin.val j + 1 := r.isLt
      nlinarith
    exact ⟨Fin.mk ((Fin.val j) ^ 2 + Fin.val r) (blockIndex_lt_sq k j r), hlo, hhi, hr⟩
  · rintro ⟨i, hlo, hhi, hne⟩
    have hrlt : Fin.val i - (Fin.val j) ^ 2 < 2 * Fin.val j + 1 := by
      have hsq : (Fin.val j + 1) ^ 2 = (Fin.val j) ^ 2 + (2 * Fin.val j + 1) := by ring
      omega
    let r : Fin (2 * Fin.val j + 1) := Fin.mk (Fin.val i - (Fin.val j) ^ 2) hrlt
    have hidx : Fin.mk ((Fin.val j) ^ 2 + Fin.val r) (blockIndex_lt_sq k j r) = i := by
      apply Fin.ext
      change (Fin.val j) ^ 2 + (Fin.val i - (Fin.val j) ^ 2) = Fin.val i
      omega
    have hslice_ne : blockSlice k ℓ j x r ≠ (0 : ZMod ℓ) := by
      unfold blockSlice
      rw [hidx]
      exact hne
    exact ⟨r, hslice_ne⟩

/-- Over ZMod ℓ for a prime ℓ, any finite set S of roots of a nonzero odd polynomial P of degree
2·jstar + 1 whose squares are pairwise distinct and nonzero has cardinality at most jstar. -/
theorem zmod_oddPoly_card_distinct_nonzero_sq_roots_le :
    ∀ (ℓ : ℕ), Nat.Prime ℓ → ∀ (jstar : ℕ), ∀ (P : Polynomial (ZMod ℓ)), P ≠ (0 : Polynomial (ZMod ℓ)) →
      Polynomial.natDegree P = 2 * jstar + 1 → (∀ (r : ℕ), AddMonoidAlgebra.coeff P (2 * r) =
      (0 : ZMod ℓ)) → ∀ (S : Finset (ZMod ℓ)), (∀ (s : ZMod ℓ), s ∈ S → s ^ 2 ≠ (0 : ZMod ℓ) ∧
      Polynomial.eval s P = (0 : ZMod ℓ)) → (∀ (s₁ : ZMod ℓ), s₁ ∈ S → ∀ (s₂ : ZMod ℓ), s₂ ∈ S →
      s₁ ^ 2 = s₂ ^ 2 → s₁ = s₂) → Finset.card S ≤ jstar := by
  classical
  intro ℓ hℓ jstar P hPne hPdeg hPeven S hS hSqInj
  have hℓFact : Fact (Nat.Prime ℓ) := Fact.mk hℓ
  rcases zmod_oddPoly_factor_sq ℓ jstar P hPne hPdeg hPeven with ⟨R, hRne, hRdeg, hReval⟩
  -- Map S injectively via s ↦ s² into the finite set of roots of R.
  let T : Finset (ZMod ℓ) := Finset.image (fun (s : ZMod ℓ) => s ^ 2) S
  have hcard_eq : Finset.card S = Finset.card T := by
    symm
    exact Finset.card_image_of_injOn (fun s₁ hs₁ s₂ hs₂ hsq => hSqInj s₁ hs₁ s₂ hs₂ hsq)
  have hsub : T ⊆ R.roots.toFinset := by
    intro t ht
    rcases Finset.mem_image.mp ht with ⟨s, hs, rfl⟩
    rcases hS s hs with ⟨hsq_ne, hrootP⟩
    have hs_ne : s ≠ 0 := by
      intro hs0
      rw [hs0] at hsq_ne
      exact hsq_ne (by norm_num)
    have hmul0 : s * Polynomial.eval (s ^ 2) R = 0 := by
      rw [← hReval s]
      exact hrootP
    have hrootR : Polynomial.IsRoot R (s ^ 2) := (mul_eq_zero.mp hmul0).resolve_left hs_ne
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hRne).mpr hrootR)
  have hT_le : Finset.card T ≤ Finset.card R.roots.toFinset := Finset.card_le_card hsub
  have hfin_le : Finset.card R.roots.toFinset ≤ Multiset.card R.roots :=
    Multiset.toFinset_card_le R.roots
  have hroots_le : Multiset.card R.roots ≤ jstar := by
    rw [← hRdeg]
    exact Polynomial.card_roots' R
  omega

/-- Every nonzero vector h in (ZMod ℓ)^{k²} has a highest block index jstar < k containing a nonzero
coordinate of h, such that every higher block slice and every coordinate at least (jstar + 1)²
vanishes. -/
theorem exists_highest_nonzero_block :
    ∀ (k : ℕ), ∀ (ℓ : ℕ), ∀ (h : Fin (k ^ 2) → ZMod ℓ), (∃ (i : Fin (k ^ 2)), h i ≠ (0 : ZMod ℓ)) →
      ∃ (jstar : Fin k), (∃ (i : Fin (k ^ 2)), (Fin.val jstar) ^ 2 ≤ Fin.val i ∧
      Fin.val i < (Fin.val jstar + 1) ^ 2 ∧ h i ≠ (0 : ZMod ℓ)) ∧
      (∀ (j : Fin k), Fin.val jstar < Fin.val j → ∀ (r : Fin (2 * Fin.val j + 1)),
      blockSlice k ℓ j h r = (0 : ZMod ℓ)) ∧ (∀ (i : Fin (k ^ 2)), (Fin.val jstar + 1) ^ 2 ≤ Fin.val i →
      h i = (0 : ZMod ℓ)) := by
  classical
  intro k ℓ h hex
  -- Collect all blocks j < k that contain a nonzero coordinate of h.
  let active : Finset (Fin k) :=
    Finset.filter (fun (j : Fin k) =>
      ∃ (i : Fin (k ^ 2)), (Fin.val j) ^ 2 ≤ Fin.val i ∧
        Fin.val i < (Fin.val j + 1) ^ 2 ∧ h i ≠ (0 : ZMod ℓ))
      (Finset.univ : Finset (Fin k))
  -- Any nonzero coordinate i lies in block ⌊√i⌋ < k, so active is nonempty.
  have hactive_ne : active.Nonempty := by
    rcases hex with ⟨i, hi⟩
    rcases blockIndex_sqrt_bounds k i with ⟨hjlt, hlo, hhi⟩
    let j0 : Fin k := Fin.mk (Nat.sqrt (Fin.val i)) hjlt
    have hmem : j0 ∈ active :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ j0, ⟨i, hlo, hhi, hi⟩⟩
    exact ⟨j0, hmem⟩
  -- Choose the largest active block jstar.
  let jstar : Fin k := active.max' hactive_ne
  have hjstar_mem : jstar ∈ active := Finset.max'_mem active hactive_ne
  have hjstar_nz :
      ∃ (i : Fin (k ^ 2)), (Fin.val jstar) ^ 2 ≤ Fin.val i ∧
        Fin.val i < (Fin.val jstar + 1) ^ 2 ∧ h i ≠ (0 : ZMod ℓ) :=
    (Finset.mem_filter.mp hjstar_mem).2
  -- Every block strictly above jstar has zero slice.
  have hhigher_slice :
      ∀ (j : Fin k), Fin.val jstar < Fin.val j →
        ∀ (r : Fin (2 * Fin.val j + 1)), blockSlice k ℓ j h r = (0 : ZMod ℓ) := by
    intro j hjgt r
    by_contra hne
    have hj_active : j ∈ active :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ j, (blockSlice_ne_zero_iff k ℓ j h).mp ⟨r, hne⟩⟩
    have hj_le : j ≤ jstar := Finset.le_max' active j hj_active
    exact Nat.not_lt_of_ge hj_le hjgt
  -- Every coordinate at or above (jstar + 1)² lies in a block strictly above jstar, hence vanishes.
  have hhigher_coord :
      ∀ (i : Fin (k ^ 2)), (Fin.val jstar + 1) ^ 2 ≤ Fin.val i → h i = (0 : ZMod ℓ) := by
    intro i hi
    by_contra hne
    rcases blockIndex_sqrt_bounds k i with ⟨hjlt, hlo, hhi⟩
    let j : Fin k := Fin.mk (Nat.sqrt (Fin.val i)) hjlt
    have hjgt : Fin.val jstar < Fin.val j := by
      have hsq_lt : (Fin.val jstar + 1) ^ 2 < (Fin.val j + 1) ^ 2 := lt_of_le_of_lt hi hhi
      nlinarith
    rcases (blockSlice_ne_zero_iff k ℓ j h).mpr ⟨i, hlo, hhi, hne⟩ with ⟨r, hr⟩
    exact hr (hhigher_slice j hjgt r)
  exact ⟨jstar, hjstar_nz, hhigher_slice, hhigher_coord⟩

/-- For any odd prime ℓ, positive integer k, and sum F = ∑_{j < k} N_j of anisotropic odd-degree
block maps admitting line-norm polynomials on (ZMod ℓ)^{k²}, every nonzero direction h with highest
active block jstar yields a nonzero odd polynomial P of exact degree 2·jstar + 1 ≤ 2k - 1 and
leading coefficient 2·N_{jstar}(h) ≠ 0 evaluating to F(y + s·h) - F(y - s·h) and vanishing on at
most jstar < k elements with pairwise distinct nonzero squares. -/
theorem layeredNorm_exists_odd_diffPoly :
    ∀ (ℓ : ℕ), Nat.Prime ℓ → ℓ ≠ 2 → ∀ (k : ℕ), 1 ≤ k → ∀ (N : Fin k → (Fin (k ^ 2) → ZMod ℓ) → ZMod ℓ),
      ∀ (F : (Fin (k ^ 2) → ZMod ℓ) → ZMod ℓ), (∀ (x : Fin (k ^ 2) →
      ZMod ℓ), F x = Finset.sum (Finset.univ : Finset (Fin k)) (fun (j : Fin k) => N j x)) →
      (∀ (j : Fin k), ∀ (x : Fin (k ^ 2) → ZMod ℓ), N j x ≠ (0 : ZMod ℓ) ↔
      (∃ (i : Fin (k ^ 2)), (Fin.val j) ^ 2 ≤ Fin.val i ∧ Fin.val i < (Fin.val j + 1) ^ 2 ∧
      x i ≠ (0 : ZMod ℓ))) → (∀ (j : Fin k), ∀ (y : Fin (k ^ 2) → ZMod ℓ), ∀ (h : Fin (k ^ 2) → ZMod ℓ),
      ∃ (Q : Polynomial (ZMod ℓ)), (∀ (s : ZMod ℓ), Polynomial.eval s Q = N j (fun (i : Fin (k ^ 2)) =>
      y i + s * h i)) ∧ (∀ (m : ℕ), 2 * Fin.val j + 1 < m → AddMonoidAlgebra.coeff Q m = (0 : ZMod ℓ)) ∧
      AddMonoidAlgebra.coeff Q (2 * Fin.val j + 1) = N j h ∧
      ((∀ (r : Fin (2 * Fin.val j + 1)), blockSlice k ℓ j h r = (0 : ZMod ℓ)) →
      Q = Polynomial.C (N j y))) → ∀ (y : Fin (k ^ 2) → ZMod ℓ), ∀ (h : Fin (k ^ 2) →
      ZMod ℓ), (∃ (i : Fin (k ^ 2)), h i ≠ (0 : ZMod ℓ)) → ∃ (jstar : Fin k),
      ∃ (P : Polynomial (ZMod ℓ)), (∃ (i : Fin (k ^ 2)), (Fin.val jstar) ^ 2 ≤ Fin.val i ∧
      Fin.val i < (Fin.val jstar + 1) ^ 2 ∧ h i ≠ (0 : ZMod ℓ)) ∧
      (∀ (i : Fin (k ^ 2)), (Fin.val jstar + 1) ^ 2 ≤ Fin.val i → h i = (0 : ZMod ℓ)) ∧
      P ≠ (0 : Polynomial (ZMod ℓ)) ∧ Polynomial.natDegree P = 2 * Fin.val jstar + 1 ∧
      Polynomial.natDegree P ≤ 2 * k - 1 ∧ Polynomial.leadingCoeff P = (2 : ZMod ℓ) * N jstar h ∧
      Polynomial.leadingCoeff P ≠ (0 : ZMod ℓ) ∧ Polynomial.comp P (-(Polynomial.X : Polynomial
      (ZMod ℓ))) = -P ∧ (∀ (r : ℕ), AddMonoidAlgebra.coeff P (2 * r) = (0 : ZMod ℓ)) ∧
      (∀ (s : ZMod ℓ), Polynomial.eval s P = F (fun (i : Fin (k ^ 2)) =>
      y i + s * h i) - F (fun (i : Fin (k ^ 2)) => y i - s * h i)) ∧
      (∀ (S : Finset (ZMod ℓ)), (∀ (s : ZMod ℓ), s ∈ S → s ^ 2 ≠ (0 : ZMod ℓ) ∧
      F (fun (i : Fin (k ^ 2)) => y i + s * h i) = F (fun (i : Fin (k ^ 2)) => y i - s * h i)) →
      (∀ (s₁ : ZMod ℓ), s₁ ∈ S → ∀ (s₂ : ZMod ℓ), s₂ ∈ S → s₁ ^ 2 = s₂ ^ 2 → s₁ = s₂) →
      Finset.card S ≤ Fin.val jstar ∧ Finset.card S < k) := by
  classical
  intro ℓ hℓ hℓ2 k hk N F hF hAniso hLine y h hne
  have hℓFact : Fact (Nat.Prime ℓ) := Fact.mk hℓ
  -- Identify the highest block jstar on which h is nonzero.
  rcases exists_highest_nonzero_block k ℓ h hne with ⟨jstar, hjstar_nz, hhigher_slice, hhigher_coord⟩
  -- Pick a line-norm polynomial Q j for each block j and sum their odd differences.
  choose Q hQeval hQhi hQtop hQzero using fun (j : Fin k) => hLine j y h
  let Pblock : Fin k → Polynomial (ZMod ℓ) := fun (j : Fin k) => zmodOddDiffPoly ℓ (Q j)
  let P : Polynomial (ZMod ℓ) := Finset.sum (Finset.univ : Finset (Fin k)) Pblock
  -- Compute coefficients of P at and above degree 2 * jstar + 1.
  have hPcoeff_sum : ∀ (m : ℕ),
      AddMonoidAlgebra.coeff P m =
        Finset.sum (Finset.univ : Finset (Fin k))
          (fun (j : Fin k) => AddMonoidAlgebra.coeff (Pblock j) m) :=
    fun m => map_sum (Polynomial.lcoeff (ZMod ℓ) m) Pblock (Finset.univ : Finset (Fin k))
  have hPblock_zero_gt : ∀ (j : Fin k), Fin.val jstar < Fin.val j → Pblock j = 0 := by
    intro j hjgt
    have hQj : Q j = Polynomial.C (N j y) := hQzero j (hhigher_slice j hjgt)
    show zmodOddDiffPoly ℓ (Q j) = 0
    rw [hQj]
    exact (zmodOddDiffPoly_coeffs ℓ (Q j)).2.2.2 (N j y)
  have hPcoeff_gt : ∀ (m : ℕ), 2 * Fin.val jstar + 1 < m → AddMonoidAlgebra.coeff P m = 0 := by
    intro m hm
    rw [hPcoeff_sum m]
    apply Finset.sum_eq_zero
    intro j hj
    by_cases hgt : Fin.val jstar < Fin.val j
    · rw [hPblock_zero_gt j hgt, Polynomial.coeff_zero]
    · have hle : Fin.val j ≤ Fin.val jstar := Nat.le_of_not_lt hgt
      have hdm : 2 * Fin.val j + 1 < m := by omega
      exact (zmodOddDiffPoly_coeffs ℓ (Q j)).2.2.1 (2 * Fin.val j + 1) (hQhi j) m hdm
  have hPcoeff_top : AddMonoidAlgebra.coeff P (2 * Fin.val jstar + 1) = (2 : ZMod ℓ) * N jstar h := by
    rw [hPcoeff_sum (2 * Fin.val jstar + 1), Finset.sum_eq_single jstar]
    · have hodd := (zmodOddDiffPoly_coeffs ℓ (Q jstar)).2.1 (Fin.val jstar)
      rw [hQtop jstar] at hodd
      exact hodd
    · intro j hj hjne
      by_cases hgt : Fin.val jstar < Fin.val j
      · rw [hPblock_zero_gt j hgt, Polynomial.coeff_zero]
      · have hlt : Fin.val j < Fin.val jstar :=
          lt_of_le_of_ne (Nat.le_of_not_lt hgt) (fun heq => hjne (Fin.ext heq))
        have hdm : 2 * Fin.val j + 1 < 2 * Fin.val jstar + 1 := by omega
        exact (zmodOddDiffPoly_coeffs ℓ (Q j)).2.2.1 (2 * Fin.val j + 1) (hQhi j)
          (2 * Fin.val jstar + 1) hdm
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ jstar))
  -- Establish nonvanishing of the top coefficient using zmod_two_ne_zero_of_odd_prime.
  have htwo_ne : (2 : ZMod ℓ) ≠ 0 := zmod_two_ne_zero_of_odd_prime ℓ hℓ hℓ2
  have hNjstar_ne : N jstar h ≠ 0 := (hAniso jstar h).mpr hjstar_nz
  have htop_ne : AddMonoidAlgebra.coeff P (2 * Fin.val jstar + 1) ≠ 0 := by
    rw [hPcoeff_top]
    exact mul_ne_zero htwo_ne hNjstar_ne
  have hdeg_info :=
    zmod_poly_natDegree_and_leadingCoeff_of_top_coeff ℓ P (2 * Fin.val jstar + 1) htop_ne hPcoeff_gt
  have hPne : P ≠ 0 := hdeg_info.1
  have hPdeg : Polynomial.natDegree P = 2 * Fin.val jstar + 1 := hdeg_info.2.1
  have hPlc : Polynomial.leadingCoeff P = (2 : ZMod ℓ) * N jstar h := by
    rw [hdeg_info.2.2, hPcoeff_top]
  have hPlc_ne : Polynomial.leadingCoeff P ≠ 0 := by
    rw [hdeg_info.2.2]
    exact htop_ne
  have hPdeg_le : Polynomial.natDegree P ≤ 2 * k - 1 := by
    have hjlt : Fin.val jstar < k := jstar.isLt
    omega
  -- Verify odd symmetry, vanishing even coefficients, and the evaluation formula.
  have hPodd : Polynomial.comp P (-(Polynomial.X : Polynomial (ZMod ℓ))) = -P := by
    have hcomp_sum :
        Polynomial.comp P (-(Polynomial.X : Polynomial (ZMod ℓ))) =
          Finset.sum (Finset.univ : Finset (Fin k))
            (fun (j : Fin k) =>
              Polynomial.comp (Pblock j) (-(Polynomial.X : Polynomial (ZMod ℓ)))) :=
      Polynomial.sum_comp (Finset.univ : Finset (Fin k)) Pblock (-(Polynomial.X : Polynomial (ZMod ℓ)))
    rw [hcomp_sum, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    exact (zmodOddDiffPoly_eval_and_odd ℓ (Q j)).2
  have hPeven : ∀ (r : ℕ), AddMonoidAlgebra.coeff P (2 * r) = 0 := by
    intro r
    rw [hPcoeff_sum (2 * r)]
    apply Finset.sum_eq_zero
    intro j hj
    exact (zmodOddDiffPoly_coeffs ℓ (Q j)).1 r
  have hPeval : ∀ (s : ZMod ℓ),
      Polynomial.eval s P =
        F (fun (i : Fin (k ^ 2)) => y i + s * h i) -
          F (fun (i : Fin (k ^ 2)) => y i - s * h i) := by
    intro s
    have heval_sum :
        Polynomial.eval s P =
          Finset.sum (Finset.univ : Finset (Fin k))
            (fun (j : Fin k) => Polynomial.eval s (Pblock j)) :=
      map_sum (Polynomial.evalRingHom s) Pblock (Finset.univ : Finset (Fin k))
    rw [heval_sum, hF, hF, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    rw [(zmodOddDiffPoly_eval_and_odd ℓ (Q j)).1 s, hQeval j s, hQeval j (-s)]
    have hneg_vec : (fun (i : Fin (k ^ 2)) => y i + (-s) * h i) =
        (fun (i : Fin (k ^ 2)) => y i - s * h i) := by
      funext i
      ring
    rw [hneg_vec]
  -- Deduce the sharp symmetric-pair separation bound |S| ≤ jstar < k.
  have hSep : ∀ (S : Finset (ZMod ℓ)),
      (∀ (s : ZMod ℓ), s ∈ S →
        s ^ 2 ≠ (0 : ZMod ℓ) ∧
          F (fun (i : Fin (k ^ 2)) => y i + s * h i) =
            F (fun (i : Fin (k ^ 2)) => y i - s * h i)) →
      (∀ (s₁ : ZMod ℓ), s₁ ∈ S → ∀ (s₂ : ZMod ℓ), s₂ ∈ S → s₁ ^ 2 = s₂ ^ 2 → s₁ = s₂) →
      Finset.card S ≤ Fin.val jstar ∧ Finset.card S < k := by
    intro S hS hSqInj
    have hSroots : ∀ (s : ZMod ℓ), s ∈ S → s ^ 2 ≠ (0 : ZMod ℓ) ∧ Polynomial.eval s P = 0 := by
      intro s hs
      rcases hS s hs with ⟨hsq, heq⟩
      have hval : Polynomial.eval s P = 0 := by
        rw [hPeval s, heq, sub_self]
      exact ⟨hsq, hval⟩
    have hcard_le : Finset.card S ≤ Fin.val jstar :=
      zmod_oddPoly_card_distinct_nonzero_sq_roots_le ℓ hℓ (Fin.val jstar) P
        hPne hPdeg hPeven S hSroots hSqInj
    exact ⟨hcard_le, lt_of_le_of_lt hcard_le jstar.isLt⟩
  exact ⟨jstar, P, hjstar_nz, hhigher_coord, hPne, hPdeg, hPdeg_le, hPlc, hPlc_ne,
    hPodd, hPeven, hPeval, hSep⟩

/-- Establishes the odd-sum identity ∑_{j < k} (2j + 1) = k² and constructs, for every odd prime ℓ
and positive integer k, a layered norm map F = ∑_{j < k} N_j on (ZMod ℓ)^{k²} whose odd-degree
anisotropic block norms yield, for every nonzero direction h with highest active block jstar, a
nonzero odd difference polynomial P(s) = F(y + s·h) - F(y - s·h) of exact degree 2·jstar + 1 ≤ 2k -
1 and leading coefficient 2·N_{jstar}(h) ≠ 0, separating all but at most jstar < k symmetric pairs
with pairwise distinct nonzero squares. -/
theorem shiDong_layeredNorm_separation :
    (∀ (k : ℕ), Finset.sum (Finset.range k) (fun (j : ℕ) => 2 * j + 1) = k ^ 2) ∧
      (∀ (ℓ : ℕ), Nat.Prime ℓ → ℓ ≠ 2 → ∀ (k : ℕ), 1 ≤ k → ∃ (N : Fin k → (Fin (k ^ 2) → ZMod ℓ) →
      ZMod ℓ), ∃ (F : (Fin (k ^ 2) → ZMod ℓ) → ZMod ℓ), (∀ (x : Fin (k ^ 2) →
      ZMod ℓ), F x = Finset.sum (Finset.univ : Finset (Fin k)) (fun (j : Fin k) => N j x)) ∧
      (∀ (j : Fin k), ∀ (x : Fin (k ^ 2) → ZMod ℓ), ∀ (z : Fin (k ^ 2) →
      ZMod ℓ), (∀ (i : Fin (k ^ 2)), (Fin.val j) ^ 2 ≤ Fin.val i → Fin.val i < (Fin.val j + 1) ^ 2 →
      x i = z i) → N j x = N j z) ∧ (∀ (j : Fin k), ∀ (x : Fin (k ^ 2) → ZMod ℓ), N j x ≠ (0 : ZMod ℓ) ↔
      (∃ (i : Fin (k ^ 2)), (Fin.val j) ^ 2 ≤ Fin.val i ∧ Fin.val i < (Fin.val j + 1) ^ 2 ∧
      x i ≠ (0 : ZMod ℓ))) ∧ (∀ (j : Fin k), ∀ (c : ZMod ℓ), ∀ (x : Fin (k ^ 2) →
      ZMod ℓ), N j (fun (i : Fin (k ^ 2)) => c * x i) = c ^ (2 * Fin.val j + 1) * N j x) ∧
      (∀ (y : Fin (k ^ 2) → ZMod ℓ), ∀ (h : Fin (k ^ 2) →
      ZMod ℓ), (∃ (i : Fin (k ^ 2)), h i ≠ (0 : ZMod ℓ)) → ∃ (jstar : Fin k),
      ∃ (P : Polynomial (ZMod ℓ)), (∃ (i : Fin (k ^ 2)), (Fin.val jstar) ^ 2 ≤ Fin.val i ∧
      Fin.val i < (Fin.val jstar + 1) ^ 2 ∧ h i ≠ (0 : ZMod ℓ)) ∧
      (∀ (i : Fin (k ^ 2)), (Fin.val jstar + 1) ^ 2 ≤ Fin.val i → h i = (0 : ZMod ℓ)) ∧
      P ≠ (0 : Polynomial (ZMod ℓ)) ∧ Polynomial.natDegree P = 2 * Fin.val jstar + 1 ∧
      Polynomial.natDegree P ≤ 2 * k - 1 ∧ Polynomial.leadingCoeff P = (2 : ZMod ℓ) * N jstar h ∧
      Polynomial.leadingCoeff P ≠ (0 : ZMod ℓ) ∧ Polynomial.comp P (-(Polynomial.X : Polynomial
      (ZMod ℓ))) = -P ∧ (∀ (r : ℕ), AddMonoidAlgebra.coeff P (2 * r) = (0 : ZMod ℓ)) ∧
      (∀ (s : ZMod ℓ), Polynomial.eval s P = F (fun (i : Fin (k ^ 2)) =>
      y i + s * h i) - F (fun (i : Fin (k ^ 2)) => y i - s * h i)) ∧
      (∀ (S : Finset (ZMod ℓ)), (∀ (s : ZMod ℓ), s ∈ S → s ^ 2 ≠ (0 : ZMod ℓ) ∧
      F (fun (i : Fin (k ^ 2)) => y i + s * h i) = F (fun (i : Fin (k ^ 2)) => y i - s * h i)) →
      (∀ (s₁ : ZMod ℓ), s₁ ∈ S → ∀ (s₂ : ZMod ℓ), s₂ ∈ S → s₁ ^ 2 = s₂ ^ 2 → s₁ = s₂) →
      Finset.card S ≤ Fin.val jstar ∧ Finset.card S < k))) := by
  constructor
  · exact sum_odd_eq_sq
  · intro ℓ hℓ hℓ2 k hk
    -- Choose an anisotropic odd-degree field norm M j on each block of length 2j + 1.
    choose M hManiso hMhom hMline using
      fun (j : Fin k) =>
        exists_zmod_anisotropic_norm_with_linePoly ℓ hℓ (2 * Fin.val j + 1)
          (Nat.succ_le_succ (Nat.zero_le (2 * Fin.val j)))
    -- Lift block norms M j to Fin (k ^ 2) → ZMod ℓ via blockSlice and sum over blocks.
    let N : Fin k → (Fin (k ^ 2) → ZMod ℓ) → ZMod ℓ :=
      fun (j : Fin k) (x : Fin (k ^ 2) → ZMod ℓ) => M j (blockSlice k ℓ j x)
    let F : (Fin (k ^ 2) → ZMod ℓ) → ZMod ℓ :=
      fun (x : Fin (k ^ 2) → ZMod ℓ) =>
        Finset.sum (Finset.univ : Finset (Fin k)) (fun (j : Fin k) => N j x)
    have hFsum : ∀ (x : Fin (k ^ 2) → ZMod ℓ),
        F x = Finset.sum (Finset.univ : Finset (Fin k)) (fun (j : Fin k) => N j x) :=
      fun x => rfl
    have hLocal : ∀ (j : Fin k), ∀ (x : Fin (k ^ 2) → ZMod ℓ), ∀ (z : Fin (k ^ 2) → ZMod ℓ),
        (∀ (i : Fin (k ^ 2)), (Fin.val j) ^ 2 ≤ Fin.val i →
          Fin.val i < (Fin.val j + 1) ^ 2 → x i = z i) → N j x = N j z := by
      intro j x z hxz
      exact congrArg (M j) (blockSlice_congr k ℓ j x z hxz)
    have hAniso : ∀ (j : Fin k), ∀ (x : Fin (k ^ 2) → ZMod ℓ),
        N j x ≠ (0 : ZMod ℓ) ↔ (∃ (i : Fin (k ^ 2)), (Fin.val j) ^ 2 ≤ Fin.val i ∧
          Fin.val i < (Fin.val j + 1) ^ 2 ∧ x i ≠ (0 : ZMod ℓ)) := by
      intro j x
      exact (hManiso j (blockSlice k ℓ j x)).trans (blockSlice_ne_zero_iff k ℓ j x)
    have hHom : ∀ (j : Fin k), ∀ (c : ZMod ℓ), ∀ (x : Fin (k ^ 2) → ZMod ℓ),
        N j (fun (i : Fin (k ^ 2)) => c * x i) = c ^ (2 * Fin.val j + 1) * N j x := by
      intro j c x
      exact hMhom j c (blockSlice k ℓ j x)
    have hLine : ∀ (j : Fin k), ∀ (y : Fin (k ^ 2) → ZMod ℓ), ∀ (h : Fin (k ^ 2) → ZMod ℓ),
        ∃ (Q : Polynomial (ZMod ℓ)),
          (∀ (s : ZMod ℓ), Polynomial.eval s Q = N j (fun (i : Fin (k ^ 2)) => y i + s * h i)) ∧
          (∀ (m : ℕ), 2 * Fin.val j + 1 < m → AddMonoidAlgebra.coeff Q m = (0 : ZMod ℓ)) ∧
          AddMonoidAlgebra.coeff Q (2 * Fin.val j + 1) = N j h ∧
          ((∀ (r : Fin (2 * Fin.val j + 1)), blockSlice k ℓ j h r = (0 : ZMod ℓ)) →
            Q = Polynomial.C (N j y)) := by
      intro j y h
      exact hMline j (blockSlice k ℓ j y) (blockSlice k ℓ j h)
    have hSep := layeredNorm_exists_odd_diffPoly ℓ hℓ hℓ2 k hk N F hFsum hAniso hLine
    exact ⟨N, F, hFsum, hLocal, hAniso, hHom, hSep⟩

end Erdos66

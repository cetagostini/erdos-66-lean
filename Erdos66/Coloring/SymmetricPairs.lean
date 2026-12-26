module

public import Erdos66.Arithmetic.Progressions
public import Erdos66.Coloring.LayeredNorms
public import Erdos66.Coloring.Lifts

/-! # Coloring symmetric pairs at several ratios -/

@[expose] public section

namespace Erdos66

/-- For an odd base ℓ ≥ 3 and digit length K, establishes exact base-ℓ expansion, digitwise parity
invariance, zero-carry midpoint digit symmetry A + B = 2 Y ⇒ d_j(A) + d_j(B) = 2 d_j(Y), and
uniqueness of small signed base-ℓ representations. -/
theorem oddRadix_digit_symmetry_and_parity :
    ∀ (ℓ : ℕ), (3 : ℕ) ≤ ℓ → ℓ % (2 : ℕ) = (1 : ℕ) → ∀ (K : ℕ), (∀ (A : ℕ), A < ℓ ^ K →
      Finset.sum (Finset.range K) (fun (j : ℕ) => ((A / ℓ ^ j) % ℓ) * ℓ ^ j) = A) ∧ (∀ (A : ℕ),
      ∀ (B : ℕ), A < ℓ ^ K → B < ℓ ^ K → (∀ (j : ℕ), j < K →
      (A / ℓ ^ j) % ℓ % (2 : ℕ) = (B / ℓ ^ j) % ℓ % (2 : ℕ)) → A % (2 : ℕ) = B % (2 : ℕ)) ∧ (∀ (A : ℕ),
      ∀ (B : ℕ), ∀ (Y : ℕ), A < ℓ ^ K → B < ℓ ^ K → Y < ℓ ^ K → A + B = (2 : ℕ) * Y →
      (∀ (j : ℕ), j < K → (A / ℓ ^ j) % ℓ % (2 : ℕ) = (B / ℓ ^ j) % ℓ % (2 : ℕ)) → ∀ (j : ℕ), j < K →
      (A / ℓ ^ j) % ℓ + (B / ℓ ^ j) % ℓ = (2 : ℕ) * ((Y / ℓ ^ j) % ℓ)) ∧ (∀ (c : ℕ →
      ℤ), (∀ (j : ℕ), j < K → abs (c j) < (ℓ : ℤ)) → Finset.sum (Finset.range K) (fun (j : ℕ) =>
      c j * ((ℓ : ℤ) ^ j)) = (0 : ℤ) → ∀ (j : ℕ), j < K → c j = (0 : ℤ)) := by
  intro ℓ hℓ3 hℓodd K
  have hℓpos : 0 < ℓ := by omega
  induction K with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro A hA; simp at hA ⊢; omega
    · intro A B hA hB _; simp at hA hB; omega
    · intro A B Y _ _ _ _ _ j hj; omega
    · intro c _ _ j hj; omega
  | succ K ih =>
    rcases ih with ⟨ih_exp, ih_par, ih_sym, ih_uniq⟩
    have hdiv_lt : ∀ (X : ℕ), X < ℓ ^ (K + 1) → X / ℓ < ℓ ^ K := by
      intro X hX
      rw [pow_succ'] at hX
      exact Nat.div_lt_of_lt_mul hX
    have hdiv_shift : ∀ (X : ℕ) (j : ℕ), X / ℓ ^ (j + 1) = (X / ℓ) / ℓ ^ j := by
      intro X j
      rw [pow_succ', Nat.div_div_eq_div_mul]
    have hexp : ∀ (A : ℕ), A < ℓ ^ (K + 1) →
        Finset.sum (Finset.range (K + 1)) (fun j => ((A / ℓ ^ j) % ℓ) * ℓ ^ j) = A := by
      intro A hA
      rw [Finset.sum_range_succ']
      simp only [pow_zero, Nat.div_one, mul_one]
      have htail :
          Finset.sum (Finset.range K) (fun j => ((A / ℓ ^ (j + 1)) % ℓ) * ℓ ^ (j + 1)) =
            (A / ℓ) * ℓ := by
        have h1 :
            Finset.sum (Finset.range K) (fun j => ((A / ℓ ^ (j + 1)) % ℓ) * ℓ ^ (j + 1)) =
              Finset.sum (Finset.range K) (fun j => (((A / ℓ) / ℓ ^ j) % ℓ) * ℓ ^ j) * ℓ := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl (fun j _ => ?_)
          rw [hdiv_shift, pow_succ]
          ring
        rw [h1, ih_exp (A / ℓ) (hdiv_lt A hA)]
      rw [htail]
      have hdm := Nat.div_add_mod A ℓ
      linarith
    have hpar : ∀ (A B : ℕ), A < ℓ ^ (K + 1) → B < ℓ ^ (K + 1) →
        (∀ (j : ℕ), j < K + 1 → (A / ℓ ^ j) % ℓ % 2 = (B / ℓ ^ j) % ℓ % 2) →
        A % 2 = B % 2 := by
      intro A B hA hB hdig
      have h0 : A % ℓ % 2 = B % ℓ % 2 := by
        have := hdig 0 (Nat.succ_pos K)
        simpa using this
      have hhigh : (A / ℓ) % 2 = (B / ℓ) % 2 := by
        apply ih_par (A / ℓ) (B / ℓ) (hdiv_lt A hA) (hdiv_lt B hB)
        intro j hj
        have := hdig (j + 1) (by omega)
        rwa [hdiv_shift, hdiv_shift] at this
      have hAeq : A = ℓ * (A / ℓ) + A % ℓ := (Nat.div_add_mod A ℓ).symm
      have hBeq : B = ℓ * (B / ℓ) + B % ℓ := (Nat.div_add_mod B ℓ).symm
      have hAmod : A % 2 = ((A / ℓ) % 2 + (A % ℓ) % 2) % 2 := by
        conv_lhs => rw [hAeq]
        rw [Nat.add_mod, Nat.mul_mod, hℓodd, one_mul, Nat.mod_mod]
      have hBmod : B % 2 = ((B / ℓ) % 2 + (B % ℓ) % 2) % 2 := by
        conv_lhs => rw [hBeq]
        rw [Nat.add_mod, Nat.mul_mod, hℓodd, one_mul, Nat.mod_mod]
      rw [hAmod, hBmod, h0, hhigh]
    have hsym : ∀ (A B Y : ℕ), A < ℓ ^ (K + 1) → B < ℓ ^ (K + 1) → Y < ℓ ^ (K + 1) →
        A + B = 2 * Y →
        (∀ (j : ℕ), j < K + 1 → (A / ℓ ^ j) % ℓ % 2 = (B / ℓ ^ j) % ℓ % 2) →
        ∀ (j : ℕ), j < K + 1 →
          (A / ℓ ^ j) % ℓ + (B / ℓ ^ j) % ℓ = 2 * ((Y / ℓ ^ j) % ℓ) := by
      intro A B Y hA hB hY hsum hdig
      set a₀ := A % ℓ
      set b₀ := B % ℓ
      set y₀ := Y % ℓ
      set A' := A / ℓ
      set B' := B / ℓ
      set Y' := Y / ℓ
      have ha₀ : a₀ < ℓ := Nat.mod_lt A hℓpos
      have hb₀ : b₀ < ℓ := Nat.mod_lt B hℓpos
      have hy₀ : y₀ < ℓ := Nat.mod_lt Y hℓpos
      have hAeq : A = ℓ * A' + a₀ := (Nat.div_add_mod A ℓ).symm
      have hBeq : B = ℓ * B' + b₀ := (Nat.div_add_mod B ℓ).symm
      have hYeq : Y = ℓ * Y' + y₀ := (Nat.div_add_mod Y ℓ).symm
      have h0par : a₀ % 2 = b₀ % 2 := by
        have := hdig 0 (Nat.succ_pos K)
        simpa [a₀, b₀] using this
      set qc : ℤ := 2 * (Y' : ℤ) - (A' : ℤ) - (B' : ℤ)
      have hcarry : (a₀ : ℤ) + (b₀ : ℤ) - 2 * (y₀ : ℤ) = (ℓ : ℤ) * qc := by
        have hsumZ : (A : ℤ) + (B : ℤ) = 2 * (Y : ℤ) := by exact_mod_cast hsum
        have hAZ : (A : ℤ) = (ℓ : ℤ) * (A' : ℤ) + (a₀ : ℤ) := by exact_mod_cast hAeq
        have hBZ : (B : ℤ) = (ℓ : ℤ) * (B' : ℤ) + (b₀ : ℤ) := by exact_mod_cast hBeq
        have hYZ : (Y : ℤ) = (ℓ : ℤ) * (Y' : ℤ) + (y₀ : ℤ) := by exact_mod_cast hYeq
        simp only [qc]
        linarith
      have hqc_bound : -(1 : ℤ) ≤ qc ∧ qc ≤ (1 : ℤ) := by
        have hlo : -(2 : ℤ) * (ℓ : ℤ) < (a₀ : ℤ) + (b₀ : ℤ) - 2 * (y₀ : ℤ) := by omega
        have hhi : (a₀ : ℤ) + (b₀ : ℤ) - 2 * (y₀ : ℤ) < 2 * (ℓ : ℤ) := by omega
        rw [hcarry] at hlo hhi
        constructor <;> nlinarith
      have hqc_zero : qc = 0 := by
        have hcases : qc = -1 ∨ qc = 0 ∨ qc = 1 := by omega
        rcases hcases with h1 | h0 | h1
        · rw [h1] at hcarry; omega
        · exact h0
        · rw [h1] at hcarry; omega
      have hdig0 : a₀ + b₀ = 2 * y₀ := by
        rw [hqc_zero, mul_zero] at hcarry; omega
      have hsum' : A' + B' = 2 * Y' := by
        have : 2 * (Y' : ℤ) - (A' : ℤ) - (B' : ℤ) = 0 := hqc_zero
        omega
      intro j hj
      cases j with
      | zero => simpa [a₀, b₀, y₀] using hdig0
      | succ j =>
        rw [hdiv_shift, hdiv_shift, hdiv_shift]
        apply ih_sym A' B' Y' (hdiv_lt A hA) (hdiv_lt B hB) (hdiv_lt Y hY) hsum' _ j (by omega)
        intro j' hj'
        have := hdig (j' + 1) (by omega)
        rwa [hdiv_shift, hdiv_shift] at this
    have huniq : ∀ (c : ℕ → ℤ), (∀ (j : ℕ), j < K + 1 → abs (c j) < (ℓ : ℤ)) →
        Finset.sum (Finset.range (K + 1)) (fun j => c j * ((ℓ : ℤ) ^ j)) = 0 →
        ∀ (j : ℕ), j < K + 1 → c j = 0 := by
      intro c hc hsum
      rw [Finset.sum_range_succ'] at hsum
      simp only [pow_zero, mul_one] at hsum
      have htail :
          Finset.sum (Finset.range K) (fun j => c (j + 1) * (ℓ : ℤ) ^ (j + 1)) =
            (ℓ : ℤ) * Finset.sum (Finset.range K) (fun j => c (j + 1) * (ℓ : ℤ) ^ j) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [pow_succ]; ring
      rw [htail] at hsum
      set S : ℤ := Finset.sum (Finset.range K) (fun j => c (j + 1) * (ℓ : ℤ) ^ j)
      have hc0_lt : abs (c 0) < (ℓ : ℤ) := hc 0 (Nat.succ_pos K)
      have hc0_eq : c 0 = -((ℓ : ℤ) * S) := by linarith
      have hS0 : S = 0 := by
        rw [hc0_eq, abs_neg, abs_mul, abs_of_nonneg (by omega : (0 : ℤ) ≤ (ℓ : ℤ))] at hc0_lt
        have hSabs : abs S = 0 := by nlinarith [abs_nonneg S]
        exact abs_eq_zero.mp hSabs
      have hc0 : c 0 = 0 := by rw [hc0_eq, hS0, mul_zero, neg_zero]
      have hhigh := ih_uniq (fun j => c (j + 1)) (fun j hj => hc (j + 1) (by omega)) hS0
      intro j hj
      cases j with
      | zero => exact hc0
      | succ j => exact hhigh j (by omega)
    exact ⟨hexp, hpar, hsym, huniq⟩

/-- Given a prime p, splitting prime ℓ ≡ 1 (mod 8 ∏ n_i) with ℓ^(k^2) > 2 S₀ + 1, and valid bucket
parameters, constructs the 4-component coloring C : ZMod p → Fin M of exact size B_top^D 2^(D k^2)
B_dig^(D k^2) ℓ^D separating all but fewer than k simultaneous symmetric pairs. -/
theorem mqColor_separation_given_prime :
    ∀ (b : ℕ), ∀ (n : Fin b → ℕ), (∀ (i : Fin b), (1 : ℕ) ≤ n i) → (∀ (I : Fin b →
      Bool), (∃ (i : Fin b), I i = Bool.true) → ¬(∃ (m : ℕ), m ^ (2 : ℕ) = mqSubprod b n I)) →
      ∀ (k : ℕ), (1 : ℕ) ≤ k → ∀ (s : ℕ), ∀ (α : Fin s → (Fin b → Bool) → ℤ),
      ∀ (M_den : ℕ), (1 : ℕ) ≤ M_den → ∀ (q : Fin s → ℕ), (∀ (i : Fin s), (1 : ℕ) ≤ q i) →
      Function.Injective q → (∀ (i : Fin s), mqMul b n (α i) (α i) (mqEmpty b) = (q i : ℤ) ∧
      (∀ (K : Fin b → Bool), K ≠ mqEmpty b → mqMul b n (α i) (α i) K = (0 : ℤ))) →
      ∀ (p : ℕ), Nat.Prime p → p ≠ (2 : ℕ) → M_den < p → (∀ (i : Fin s), q i < p) → ∀ (r : Fin b →
      ZMod p), (∀ (i : Fin b), r i ^ (2 : ℕ) = (n i : ZMod p)) → ∀ (A_op : ℕ), (1 : ℕ) ≤ A_op →
      (∀ (i : Fin s), Finset.sum (Finset.univ : Finset (Fin b → Bool)) (fun (I : Fin b →
      Bool) => Int.natAbs (α i I)) * Finset.prod (Finset.univ : Finset (Fin b)) n ≤ A_op) →
      ∀ (B_top : ℕ), (1 : ℕ) ≤ B_top → ∀ (B_dig : ℕ), A_op < B_dig → ∀ (S₀ : ℕ),
      ∀ (R₀ : ℝ), ((3 : ℝ) * Real.sqrt (((2 : ℕ) ^ b : ℕ) : ℝ) * (mqRealConst b n) ^ ((2 : ℕ) ^ b -
      (1 : ℕ))) * Real.rpow (p : ℝ) ((1 : ℝ) / (((2 : ℕ) ^ b : ℕ) : ℝ)) = R₀ → R₀ ≤ (S₀ : ℝ) →
      ((2 * S₀ + (1 : ℕ) : ℕ) : ℝ) < (3 : ℝ) * R₀ → (3 : ℝ) * (A_op : ℝ) * ((3 : ℝ) * Real.sqrt
      (((2 : ℕ) ^ b : ℕ) : ℝ) * (mqRealConst b n) ^ ((2 : ℕ) ^ b - (1 : ℕ))) * mqRealConst b n <
      (B_top : ℝ) → ∀ (ℓ : ℕ), Nat.Prime ℓ → Nat.ModEq ((8 : ℕ) * Finset.prod (Finset.univ : Finset
      (Fin b)) n) ℓ (1 : ℕ) → (∀ (i : Fin s), q i < ℓ) → 2 * S₀ + (1 : ℕ) < ℓ ^ (k ^ (2 : ℕ)) →
      ∃ (M : ℕ), ∃ (C : ZMod p → Fin M), M = B_top ^ ((2 : ℕ) ^ b) * (2 : ℕ) ^ ((2 : ℕ) ^ b * k ^
      (2 : ℕ)) * B_dig ^ ((2 : ℕ) ^ b * k ^ (2 : ℕ)) * ℓ ^ ((2 : ℕ) ^ b) ∧ (∀ (t : ZMod p),
      ∀ (z : ZMod p), z ≠ (0 : ZMod p) → Finset.card (Finset.filter (fun (i : Fin s) =>
      C (t + mqReduce b p r (α i) * ZMod.inv p (M_den : ZMod p) * z) =
      C (t - mqReduce b p r (α i) * ZMod.inv p (M_den : ZMod p) * z)) (Finset.univ : Finset
      (Fin s))) < k) := by
  intro b n hn_pos hn_indep k hk s α M_den hM_den q hq_pos hq_inj hα_sq
    p hp hp2 hp_gt_Mden hp_gt_q r hr
    A_op hAop_ge1 hAop_bound B_top hBtop_ge1 B_dig hBdig_gt S₀ R₀ hR0_eq hR0_le_S0 h2S0_lt_3R0
    hBtop_gt ℓ hℓ_prime hℓ_mod hℓ_gt_q h2S0_lt_ℓK
  have : Fact (Nat.Prime p) := ⟨hp⟩
  have : Fact (Nat.Prime ℓ) := ⟨hℓ_prime⟩
  have hreal := mqRealEmbed_props b n
  have hring := mqMul_ring_laws b n
  have htau := mqTau_props b n
  have hred := mqReduce_hom_and_norm_dvd b n p hp r hr
  set D : ℕ := 2 ^ b
  set K : ℕ := k ^ 2
  set C₀ : ℝ := mqRealConst b n
  have hC0_ge1 : (1 : ℝ) ≤ C₀ := hreal.2.2.2.2.2.1
  have hC0_pos : (0 : ℝ) < C₀ := by linarith
  set C_lift : ℝ := (3 : ℝ) * Real.sqrt (D : ℝ) * C₀ ^ (D - 1)
  set pRootD : ℝ := Real.rpow (p : ℝ) ((1 : ℝ) / (D : ℝ))
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hpRootD_pos : (0 : ℝ) < pRootD := Real.rpow_pos_of_pos hp_pos _
  have hBdig_ge1 : 1 ≤ B_dig := by omega
  -- Splitting roots and Walsh-Hadamard kernel at ℓ.
  rcases mqSplitPrime_roots_and_walshHadamard b n hn_pos ℓ hℓ_prime hℓ_mod
    with ⟨hℓ2, rℓ, hrℓ, hWH⟩
  have hℓodd : ℓ % 2 = 1 := by
    have hmod8 : Nat.ModEq 8 ℓ 1 :=
      hℓ_mod.of_dvd (dvd_mul_right 8 (Finset.prod (Finset.univ : Finset (Fin b)) n))
    have h8 : ℓ % 8 = 1 := by simpa [Nat.ModEq] using hmod8
    omega
  have hℓ3 : 3 ≤ ℓ := by
    have h2 : 2 ≤ ℓ := hℓ_prime.two_le
    omega
  have hredℓ := mqReduce_hom_and_norm_dvd b n ℓ hℓ_prime rℓ (fun i => (hrℓ i).2)
  -- Obtain minimal lift L and Shi-Dong layered norm F.
  rcases mqMinimalLift_exists_and_midpoint b n hn_pos hn_indep p hp hp2 r hr
    with ⟨L, hL_red, hL_bound, _hL_min, hL_mid⟩
  rcases (shiDong_layeredNorm_separation.2 ℓ hℓ_prime hℓ2 k hk)
    with ⟨_Nsd, F, _hFsum, _hLocal, _hAniso, _hHom, hFsep⟩
  -- Define shifted coordinates uShift and base-ℓ digits dig.
  have hL_coord_bound : ∀ (x : ZMod p) (I : Fin b → Bool), -(S₀ : ℤ) ≤ L x I ∧ L x I ≤ (S₀ : ℤ) := by
    intro x I
    have hsq_le : ((L x I : ℤ) : ℝ) ^ 2 ≤
        Finset.sum (Finset.univ : Finset (Fin b → Bool)) (fun J => ((L x J : ℤ) : ℝ) ^ 2) :=
      Finset.single_le_sum (f := fun J => ((L x J : ℤ) : ℝ) ^ 2)
        (fun J _ => sq_nonneg _) (Finset.mem_univ I)
    have habs_le : abs ((L x I : ℤ) : ℝ) ≤ R₀ := by
      rw [← Real.sqrt_sq_eq_abs, ← hR0_eq]
      exact le_trans (Real.sqrt_le_sqrt hsq_le) (hL_bound x)
    have habs_S0 : abs ((L x I : ℤ) : ℝ) ≤ (S₀ : ℝ) := le_trans habs_le hR0_le_S0
    rw [abs_le] at habs_S0
    exact ⟨by exact_mod_cast habs_S0.1, by exact_mod_cast habs_S0.2⟩
  let uShift : ZMod p → (Fin b → Bool) → ℕ := fun x I => Int.toNat (L x I + (S₀ : ℤ))
  have huShift_cast : ∀ (x : ZMod p) (I : Fin b → Bool), (uShift x I : ℤ) = L x I + (S₀ : ℤ) := by
    intro x I; have h1 := (hL_coord_bound x I).1; simp only [uShift]; omega
  have huShift_lt_top : ∀ (x : ZMod p) (I : Fin b → Bool), uShift x I < 2 * S₀ + 1 := by
    intro x I; have h1 := hL_coord_bound x I; have h2 := huShift_cast x I; omega
  have huShift_lt_ℓK : ∀ (x : ZMod p) (I : Fin b → Bool), uShift x I < ℓ ^ K := fun x I =>
    lt_trans (huShift_lt_top x I) h2S0_lt_ℓK
  let dig : ZMod p → (Fin b → Bool) → Fin K → ℕ := fun x I j => (uShift x I / ℓ ^ j.val) % ℓ
  have hdig_lt : ∀ (x : ZMod p) (I : Fin b → Bool) (j : Fin K), dig x I j < ℓ := fun x I j =>
    Nat.mod_lt _ (by omega)
  -- Build the 4-component color type ColSpace and coloring C : ZMod p → Fin M.
  let ColSpace :=
    ((Fin b → Bool) → Fin B_top) ×
    ((Fin b → Bool) → Fin K → Fin 2) ×
    ((Fin b → Bool) → Fin K → Fin B_dig) ×
    ((Fin b → Bool) → ZMod ℓ)
  let c1 : ZMod p → (Fin b → Bool) → Fin B_top := fun x I =>
    Fin.mk ((B_top * uShift x I) / (2 * S₀ + 1))
      (Nat.div_lt_of_lt_mul (by
        have hlt := huShift_lt_top x I
        have hpos : 0 < B_top := hBtop_ge1
        nlinarith))
  let c2 : ZMod p → (Fin b → Bool) → Fin K → Fin 2 := fun x I j =>
    Fin.mk (dig x I j % 2) (Nat.mod_lt _ (by decide))
  let c3 : ZMod p → (Fin b → Bool) → Fin K → Fin B_dig := fun x I j =>
    Fin.mk ((B_dig * dig x I j) / ℓ)
      (Nat.div_lt_of_lt_mul (by
        have hlt := hdig_lt x I j
        have hpos : 0 < B_dig := hBdig_ge1
        nlinarith))
  let ψ : (Fin b → Bool) → ((Fin b → Bool) → ℤ) → ZMod ℓ := fun σ u =>
    mqReduce b ℓ rℓ (mqTau b σ u)
  let c4 : ZMod p → (Fin b → Bool) → ZMod ℓ := fun x σ =>
    F (fun (j : Fin K) => ψ σ (fun I => (dig x I j : ℤ)))
  let rawC : ZMod p → ColSpace := fun x => (c1 x, c2 x, c3 x, c4 x)
  let M : ℕ := Fintype.card ColSpace
  let eFin : ColSpace ≃ Fin M := Fintype.equivFin ColSpace
  let C : ZMod p → Fin M := fun x => eFin (rawC x)
  have hM_eq : M = B_top ^ D * 2 ^ (D * K) * B_dig ^ (D * K) * ℓ ^ D := by
    simp only [M, ColSpace, Fintype.card_prod, Fintype.card_pi, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, Fintype.card_bool, ZMod.card ℓ]
    change B_top ^ D * ((2 ^ K) ^ D * ((B_dig ^ K) ^ D * ℓ ^ D)) =
      B_top ^ D * 2 ^ (D * K) * B_dig ^ (D * K) * ℓ ^ D
    have hpow1 : (2 ^ K) ^ D = 2 ^ (D * K) := by rw [← pow_mul, mul_comm]
    have hpow2 : (B_dig ^ K) ^ D = B_dig ^ (D * K) := by rw [← pow_mul, mul_comm]
    rw [hpow1, hpow2]
    ring
  refine ⟨M, C, hM_eq, ?_⟩
  -- Separation proof: for any t, z ∈ ZMod p with z ≠ 0, fewer than k indices i collide.
  intro t z hz
  let xPlus : Fin s → ZMod p := fun i =>
    t + mqReduce b p r (α i) * ZMod.inv p (M_den : ZMod p) * z
  let xMinus : Fin s → ZMod p := fun i =>
    t - mqReduce b p r (α i) * ZMod.inv p (M_den : ZMod p) * z
  set S : Finset (Fin s) :=
    Finset.filter (fun i => C (xPlus i) = C (xMinus i)) (Finset.univ : Finset (Fin s))
  by_cases hSempty : S = ∅
  · rw [hSempty, Finset.card_empty]; omega
  · have hSne : S.Nonempty := Finset.ne_empty_iff_nonempty.mp hSempty
    rcases hSne with ⟨i₀, hi₀S⟩
    have hodd_lem := oddRadix_digit_symmetry_and_parity ℓ hℓ3 hℓodd K
    have h2p_ne : (2 : ZMod p) ≠ 0 := zmod_two_ne_zero_of_odd_prime p hp hp2
    have hMden_ne : (M_den : ZMod p) ≠ 0 := by
      intro h0
      have hdvd : p ∣ M_den := (ZMod.natCast_eq_zero_iff M_den p).mp h0
      have hle : p ≤ M_den := Nat.le_of_dvd hM_den hdvd
      omega
    have hMden_inv_ne : ZMod.inv p (M_den : ZMod p) ≠ 0 := by
      change (M_den : ZMod p)⁻¹ ≠ 0
      exact inv_ne_zero hMden_ne
    have hbucket_diff : ∀ (B d a b' : ℕ), 0 < d → (B * a) / d = (B * b') / d →
        (B : ℤ) * abs ((a : ℤ) - (b' : ℤ)) < (d : ℤ) := by
      intro B d a b' hd heq
      have h1 : B * a = d * ((B * a) / d) + (B * a) % d := (Nat.div_add_mod (B * a) d).symm
      have h2 : B * b' = d * ((B * b') / d) + (B * b') % d := (Nat.div_add_mod (B * b') d).symm
      have hr1 : (B * a) % d < d := Nat.mod_lt _ hd
      have hr2 : (B * b') % d < d := Nat.mod_lt _ hd
      have hdiff : (B : ℤ) * ((a : ℤ) - (b' : ℤ)) = ((B * a) % d : ℤ) - ((B * b') % d : ℤ) := by
        have h1z : (B : ℤ) * (a : ℤ) = (d : ℤ) * (((B * a) / d : ℕ) : ℤ) + ((B * a) % d : ℤ) := by
          exact_mod_cast h1
        have h2z : (B : ℤ) * (b' : ℤ) = (d : ℤ) * (((B * b') / d : ℕ) : ℤ) + ((B * b') % d : ℤ) := by
          exact_mod_cast h2
        rw [heq] at h1z
        linarith
      have habs : abs ((B : ℤ) * ((a : ℤ) - (b' : ℤ))) < (d : ℤ) := by
        have hr1z : (0 : ℤ) ≤ ((B * a) % d : ℤ) ∧ ((B * a) % d : ℤ) < (d : ℤ) :=
          ⟨Nat.cast_nonneg _, by exact_mod_cast hr1⟩
        have hr2z : (0 : ℤ) ≤ ((B * b') % d : ℤ) ∧ ((B * b') % d : ℤ) < (d : ℤ) :=
          ⟨Nat.cast_nonneg _, by exact_mod_cast hr2⟩
        rw [hdiff, abs_lt]
        constructor <;> linarith
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg B)] at habs
      exact habs
    let h : Fin s → (Fin b → Bool) → ℤ := fun i I => (L (xPlus i) I - L (xMinus i) I) / 2
    let δ : Fin s → Fin K → (Fin b → Bool) → ℤ := fun i j I =>
      ((dig (xPlus i) I j : ℤ) - (dig (xMinus i) I j : ℤ)) / 2
    have hS_props : ∀ (i : Fin s), i ∈ S →
        (∀ (I : Fin b → Bool), 2 * h i I = L (xPlus i) I - L (xMinus i) I ∧
          L (xPlus i) I = L t I + h i I ∧ L (xMinus i) I = L t I - h i I) ∧
        mqReduce b p r (h i) = mqReduce b p r (α i) * ZMod.inv p (M_den : ZMod p) * z ∧
        (∃ (I : Fin b → Bool), h i I ≠ 0) ∧
        (∀ (I : Fin b → Bool), abs ((h i I : ℤ) : ℝ) < (3 : ℝ) * R₀ / ((2 : ℝ) * (B_top : ℝ))) ∧
        (∀ (I : Fin b → Bool) (j : Fin K),
          2 * δ i j I = (dig (xPlus i) I j : ℤ) - (dig (xMinus i) I j : ℤ) ∧
          (dig (xPlus i) I j : ℤ) = (dig t I j : ℤ) + δ i j I ∧
          (dig (xMinus i) I j : ℤ) = (dig t I j : ℤ) - δ i j I ∧
          abs ((δ i j I : ℤ) : ℝ) < (ℓ : ℝ) / ((2 : ℝ) * (B_dig : ℝ))) ∧
        (∀ (I : Fin b → Bool),
          h i I = Finset.sum (Finset.univ : Finset (Fin K)) (fun j => δ i j I * ((ℓ : ℤ) ^ j.val))) ∧
        (∀ (σ : Fin b → Bool), c4 (xPlus i) σ = c4 (xMinus i) σ) := by
      intro i hiS
      have hCeq : C (xPlus i) = C (xMinus i) := (Finset.mem_filter.mp hiS).2
      have hraw : rawC (xPlus i) = rawC (xMinus i) := eFin.injective hCeq
      have hc1 : c1 (xPlus i) = c1 (xMinus i) := congrArg Prod.fst hraw
      have hc2 : c2 (xPlus i) = c2 (xMinus i) := congrArg (fun x => x.2.1) hraw
      have hc3 : c3 (xPlus i) = c3 (xMinus i) := congrArg (fun x => x.2.2.1) hraw
      have hc4 : c4 (xPlus i) = c4 (xMinus i) := congrArg (fun x => x.2.2.2) hraw
      have hdig_par : ∀ (I : Fin b → Bool) (j : ℕ), j < K →
          (uShift (xPlus i) I / ℓ ^ j) % ℓ % 2 = (uShift (xMinus i) I / ℓ ^ j) % ℓ % 2 := by
        intro I j hj
        have h1 := congrArg Fin.val (congrFun (congrFun hc2 I) (Fin.mk j hj))
        simpa [c2, dig] using h1
      have hu_par : ∀ (I : Fin b → Bool), uShift (xPlus i) I % 2 = uShift (xMinus i) I % 2 := fun I =>
        hodd_lem.2.1 (uShift (xPlus i) I) (uShift (xMinus i) I)
          (huShift_lt_ℓK _ I) (huShift_lt_ℓK _ I) (hdig_par I)
      have hL_even : ∀ (I : Fin b → Bool), ∃ (q' : ℤ), L (xPlus i) I - L (xMinus i) I = 2 * q' := by
        intro I
        have hp' := hu_par I
        have hcP := huShift_cast (xPlus i) I
        have hcM := huShift_cast (xMinus i) I
        refine ⟨(L (xPlus i) I - L (xMinus i) I) / 2, ?_⟩
        omega
      have hmid_pt : (xPlus i + xMinus i) * ZMod.inv p (2 : ZMod p) = t := by
        have hsum_t : xPlus i + xMinus i = (2 : ZMod p) * t := by simp only [xPlus, xMinus]; ring
        have hinv : ZMod.inv p (2 : ZMod p) = (2 : ZMod p)⁻¹ := rfl
        rw [hsum_t, hinv, mul_comm (2 : ZMod p) t, mul_assoc, mul_inv_cancel₀ h2p_ne, mul_one]
      have hLmid_i : ∀ (I : Fin b → Bool), 2 * L t I = L (xPlus i) I + L (xMinus i) I := by
        intro I
        have hm := hL_mid (xPlus i) (xMinus i) hL_even I
        rwa [hmid_pt] at hm
      have hh_rel : ∀ (I : Fin b → Bool),
          2 * h i I = L (xPlus i) I - L (xMinus i) I ∧
          L (xPlus i) I = L t I + h i I ∧ L (xMinus i) I = L t I - h i I := by
        intro I; rcases hL_even I with ⟨q', hq'⟩; have hm := hLmid_i I; simp only [h]; omega
      have hφh : mqReduce b p r (h i) = mqReduce b p r (α i) * ZMod.inv p (M_den : ZMod p) * z := by
        have h2h : (2 : ZMod p) * mqReduce b p r (h i) =
            (2 : ZMod p) * (mqReduce b p r (α i) * ZMod.inv p (M_den : ZMod p) * z) := by
          have hfun : (fun I => (2 : ℤ) * h i I) = fun I => L (xPlus i) I + (-1 : ℤ) * L (xMinus i) I := by
            funext I; have := (hh_rel I).1; omega
          have h1 := congrArg (mqReduce b p r) hfun
          rw [hred.2.2.1, hred.2.1, hred.2.2.1, hL_red, hL_red] at h1
          simp only [Int.cast_ofNat, Int.cast_neg, Int.cast_one, neg_one_mul] at h1
          rw [h1]; simp only [xPlus, xMinus]; ring
        exact mul_left_cancel₀ h2p_ne h2h
      have hα_red_ne : mqReduce b p r (α i) ≠ 0 := by
        intro h0
        have hsq : mqReduce b p r (mqMul b n (α i) (α i)) = (q i : ZMod p) := by
          have hfun : mqMul b n (α i) (α i) = fun K => (q i : ℤ) * mqOne b K := by
            funext K
            by_cases hK : K = mqEmpty b
            · subst hK; rw [(hα_sq i).1, hring.1.1, mul_one]
            · rw [(hα_sq i).2 K hK, hring.1.2 K hK, mul_zero]
          rw [hfun, hred.2.2.1, hred.1, mul_one]; simp
        rw [hred.2.2.2.1, h0, zero_mul] at hsq
        have hdvd : p ∣ q i := (ZMod.natCast_eq_zero_iff (q i) p).mp hsq.symm
        have hle : p ≤ q i := Nat.le_of_dvd (hq_pos i) hdvd
        have hlt := hp_gt_q i
        omega
      have hh_nz : ∃ (I : Fin b → Bool), h i I ≠ 0 := by
        by_contra hall
        push Not at hall
        have hh0 : h i = fun _ => 0 := funext hall
        have hred0 : mqReduce b p r (h i) = 0 := by rw [hh0]; simp [mqReduce]
        rw [hφh] at hred0
        rcases mul_eq_zero.mp hred0 with h1 | hz0
        · rcases mul_eq_zero.mp h1 with hα0 | hm0
          · exact hα_red_ne hα0
          · exact hMden_inv_ne hm0
        · exact hz hz0
      have hh_bound : ∀ (I : Fin b → Bool), abs ((h i I : ℤ) : ℝ) < (3 : ℝ) * R₀ / ((2 : ℝ) * (B_top : ℝ)) := by
        intro I
        have hdiv_eq : (B_top * uShift (xPlus i) I) / (2 * S₀ + 1) =
            (B_top * uShift (xMinus i) I) / (2 * S₀ + 1) := by
          have h1 := congrArg Fin.val (congrFun hc1 I); simpa [c1] using h1
        have hbd := hbucket_diff B_top (2 * S₀ + 1) (uShift (xPlus i) I) (uShift (xMinus i) I)
          (Nat.succ_pos _) hdiv_eq
        have hdiff_eq : (uShift (xPlus i) I : ℤ) - (uShift (xMinus i) I : ℤ) = 2 * h i I := by
          rw [huShift_cast, huShift_cast]; have := (hh_rel I).1; omega
        rw [hdiff_eq, abs_mul, abs_of_nonneg (by norm_num : (0 : ℤ) ≤ 2)] at hbd
        have hbd_r : (B_top : ℝ) * ((2 : ℝ) * abs ((h i I : ℤ) : ℝ)) < ((2 * S₀ + 1 : ℕ) : ℝ) := by
          exact_mod_cast hbd
        have hlt3 : (B_top : ℝ) * ((2 : ℝ) * abs ((h i I : ℤ) : ℝ)) < (3 : ℝ) * R₀ :=
          lt_trans hbd_r h2S0_lt_3R0
        have h2Bpos : (0 : ℝ) < (2 : ℝ) * (B_top : ℝ) := by
          have : (0 : ℝ) < (B_top : ℝ) := by exact_mod_cast hBtop_ge1
          positivity
        rw [lt_div_iff₀ h2Bpos]; linarith
      have hu_sum : ∀ (I : Fin b → Bool), uShift (xPlus i) I + uShift (xMinus i) I = 2 * uShift t I := by
        intro I
        have hcP := huShift_cast (xPlus i) I
        have hcM := huShift_cast (xMinus i) I
        have hcT := huShift_cast t I
        have hm := hLmid_i I
        omega
      have hdig_sym : ∀ (I : Fin b → Bool) (j : Fin K),
          dig (xPlus i) I j + dig (xMinus i) I j = 2 * dig t I j := fun I j =>
        hodd_lem.2.2.1 (uShift (xPlus i) I) (uShift (xMinus i) I) (uShift t I)
          (huShift_lt_ℓK _ I) (huShift_lt_ℓK _ I) (huShift_lt_ℓK _ I) (hu_sum I)
          (hdig_par I) j.val j.isLt
      have hδ_rel : ∀ (I : Fin b → Bool) (j : Fin K),
          2 * δ i j I = (dig (xPlus i) I j : ℤ) - (dig (xMinus i) I j : ℤ) ∧
          (dig (xPlus i) I j : ℤ) = (dig t I j : ℤ) + δ i j I ∧
          (dig (xMinus i) I j : ℤ) = (dig t I j : ℤ) - δ i j I ∧
          abs ((δ i j I : ℤ) : ℝ) < (ℓ : ℝ) / ((2 : ℝ) * (B_dig : ℝ)) := by
        intro I j
        have hpj : dig (xPlus i) I j % 2 = dig (xMinus i) I j % 2 := hdig_par I j.val j.isLt
        have hsj := hdig_sym I j
        have h2δ : 2 * δ i j I = (dig (xPlus i) I j : ℤ) - (dig (xMinus i) I j : ℤ) := by
          simp only [δ]; omega
        have hdiv_eq : (B_dig * dig (xPlus i) I j) / ℓ = (B_dig * dig (xMinus i) I j) / ℓ := by
          have h1 := congrArg Fin.val (congrFun (congrFun hc3 I) j); simpa [c3] using h1
        have hbd := hbucket_diff B_dig ℓ (dig (xPlus i) I j) (dig (xMinus i) I j) (by omega) hdiv_eq
        rw [← h2δ, abs_mul, abs_of_nonneg (by norm_num : (0 : ℤ) ≤ 2)] at hbd
        have hbd_r : (B_dig : ℝ) * ((2 : ℝ) * abs ((δ i j I : ℤ) : ℝ)) < (ℓ : ℝ) := by
          exact_mod_cast hbd
        have h2Bpos : (0 : ℝ) < (2 : ℝ) * (B_dig : ℝ) := by
          have : (0 : ℝ) < (B_dig : ℝ) := by exact_mod_cast hBdig_ge1
          positivity
        refine ⟨h2δ, by omega, by omega, ?_⟩
        rw [lt_div_iff₀ h2Bpos]; linarith
      have hh_expand : ∀ (I : Fin b → Bool),
          h i I = Finset.sum (Finset.univ : Finset (Fin K)) (fun j => δ i j I * ((ℓ : ℤ) ^ j.val)) := by
        intro I
        have hP := hodd_lem.1 (uShift (xPlus i) I) (huShift_lt_ℓK _ I)
        have hM := hodd_lem.1 (uShift (xMinus i) I) (huShift_lt_ℓK _ I)
        have hPz :
            Finset.sum (Finset.univ : Finset (Fin K)) (fun j => (dig (xPlus i) I j : ℤ) * ((ℓ : ℤ) ^ j.val)) =
              (uShift (xPlus i) I : ℤ) := by
          have h1 : Finset.sum (Finset.univ : Finset (Fin K)) (fun j => dig (xPlus i) I j * ℓ ^ j.val) =
              uShift (xPlus i) I := by
            rw [Fin.sum_univ_eq_sum_range (fun j => ((uShift (xPlus i) I / ℓ ^ j) % ℓ) * ℓ ^ j) K]
            exact hP
          exact_mod_cast h1
        have hMz :
            Finset.sum (Finset.univ : Finset (Fin K)) (fun j => (dig (xMinus i) I j : ℤ) * ((ℓ : ℤ) ^ j.val)) =
              (uShift (xMinus i) I : ℤ) := by
          have h1 : Finset.sum (Finset.univ : Finset (Fin K)) (fun j => dig (xMinus i) I j * ℓ ^ j.val) =
              uShift (xMinus i) I := by
            rw [Fin.sum_univ_eq_sum_range (fun j => ((uShift (xMinus i) I / ℓ ^ j) % ℓ) * ℓ ^ j) K]
            exact hM
          exact_mod_cast h1
        have h2sum :
            2 * Finset.sum (Finset.univ : Finset (Fin K)) (fun j => δ i j I * ((ℓ : ℤ) ^ j.val)) =
              2 * h i I := by
          rw [Finset.mul_sum]
          have hcongr :
              Finset.sum (Finset.univ : Finset (Fin K)) (fun j => 2 * (δ i j I * ((ℓ : ℤ) ^ j.val))) =
              Finset.sum (Finset.univ : Finset (Fin K))
                (fun j => (dig (xPlus i) I j : ℤ) * ((ℓ : ℤ) ^ j.val) -
                  (dig (xMinus i) I j : ℤ) * ((ℓ : ℤ) ^ j.val)) := by
            refine Finset.sum_congr rfl (fun j _ => ?_)
            have h2δ := (hδ_rel I j).1
            calc 2 * (δ i j I * ((ℓ : ℤ) ^ j.val))
                = (2 * δ i j I) * ((ℓ : ℤ) ^ j.val) := by ring
              _ = ((dig (xPlus i) I j : ℤ) - (dig (xMinus i) I j : ℤ)) * ((ℓ : ℤ) ^ j.val) := by
                  rw [h2δ]
              _ = (dig (xPlus i) I j : ℤ) * ((ℓ : ℤ) ^ j.val) -
                    (dig (xMinus i) I j : ℤ) * ((ℓ : ℤ) ^ j.val) := by ring
          rw [hcongr, Finset.sum_sub_distrib, hPz, hMz, huShift_cast, huShift_cast]
          have := (hh_rel I).1
          omega
        omega
      exact ⟨hh_rel, hφh, hh_nz, hh_bound, hδ_rel, hh_expand, fun σ => congrFun hc4 σ⟩
    -- Step C: Exact proportionality mqMul b n (α i₀) (h i) = mqMul b n (α i) (h i₀).
    have hprop_h : ∀ (i : Fin s), i ∈ S →
        mqMul b n (α i₀) (h i) = mqMul b n (α i) (h i₀) := by
      intro i hiS
      have hPi := hS_props i hiS
      have hPi0 := hS_props i₀ hi₀S
      let diff : (Fin b → Bool) → ℤ := fun I => mqMul b n (α i₀) (h i) I - mqMul b n (α i) (h i₀) I
      have hdiff_ker : mqReduce b p r diff = 0 := by
        have hfun : diff = fun I => mqMul b n (α i₀) (h i) I + (-1 : ℤ) * mqMul b n (α i) (h i₀) I := by
          funext I; simp [diff]; ring
        rw [hfun, hred.2.1, hred.2.2.1, hred.2.2.2.1, hred.2.2.2.1, hPi.2.1, hPi0.2.1]
        ring
      by_contra hne
      have hdiff_nz : ∃ (I : Fin b → Bool), diff I ≠ 0 := by
        by_contra hall
        push Not at hall
        apply hne
        funext I
        have h1 := hall I
        simp only [diff] at h1
        omega
      rcases mqReduce_shortest_vector b n hn_pos hn_indep p hp r hr diff hdiff_nz hdiff_ker
        with ⟨Istar, hIstar⟩
      set B_h : ℝ := (3 : ℝ) * R₀ / ((2 : ℝ) * (B_top : ℝ))
      have hR0_nonneg : (0 : ℝ) ≤ R₀ := by
        rw [← hR0_eq]; positivity
      have hBh_nonneg : (0 : ℝ) ≤ B_h := by
        have : (0 : ℝ) < (B_top : ℝ) := by exact_mod_cast hBtop_ge1
        positivity
      have h1 := mqMul_infNorm_bound b n hn_pos (α i₀) (h i) B_h hBh_nonneg
        (fun I => le_of_lt (hPi.2.2.2.1 I)) Istar
      have h2 := mqMul_infNorm_bound b n hn_pos (α i) (h i₀) B_h hBh_nonneg
        (fun I => le_of_lt (hPi0.2.2.2.1 I)) Istar
      have hA1 : ((Finset.sum (Finset.univ : Finset (Fin b → Bool)) (fun I => Int.natAbs (α i₀ I)) *
          Finset.prod (Finset.univ : Finset (Fin b)) n : ℕ) : ℝ) ≤ (A_op : ℝ) := by
        exact_mod_cast hAop_bound i₀
      have hA2 : ((Finset.sum (Finset.univ : Finset (Fin b → Bool)) (fun I => Int.natAbs (α i I)) *
          Finset.prod (Finset.univ : Finset (Fin b)) n : ℕ) : ℝ) ≤ (A_op : ℝ) := by
        exact_mod_cast hAop_bound i
      have hdiff_abs : abs ((diff Istar : ℤ) : ℝ) ≤ (2 : ℝ) * (A_op : ℝ) * B_h := by
        have htri : abs ((diff Istar : ℤ) : ℝ) ≤
            abs ((mqMul b n (α i₀) (h i) Istar : ℤ) : ℝ) +
              abs ((mqMul b n (α i) (h i₀) Istar : ℤ) : ℝ) := by
          simp only [diff, Int.cast_sub]; exact abs_sub _ _
        have h1' : abs ((mqMul b n (α i₀) (h i) Istar : ℤ) : ℝ) ≤ (A_op : ℝ) * B_h :=
          le_trans h1 (mul_le_mul_of_nonneg_right hA1 hBh_nonneg)
        have h2' : abs ((mqMul b n (α i) (h i₀) Istar : ℤ) : ℝ) ≤ (A_op : ℝ) * B_h :=
          le_trans h2 (mul_le_mul_of_nonneg_right hA2 hBh_nonneg)
        linarith
      have hstrict : (2 : ℝ) * (A_op : ℝ) * B_h < ((1 : ℝ) / C₀) * pRootD := by
        have hBtop_pos : (0 : ℝ) < (B_top : ℝ) := by exact_mod_cast hBtop_ge1
        have hcalc : (2 : ℝ) * (A_op : ℝ) * B_h = ((3 : ℝ) * (A_op : ℝ) * C_lift / (B_top : ℝ)) * pRootD := by
          dsimp only [B_h]
          rw [← hR0_eq]
          field_simp
        rw [hcalc]
        have hcoef : (3 : ℝ) * (A_op : ℝ) * C_lift / (B_top : ℝ) < (1 : ℝ) / C₀ := by
          rw [div_lt_div_iff₀ hBtop_pos hC0_pos]
          linarith
        exact mul_lt_mul_of_pos_right hcoef hpRootD_pos
      linarith
    -- Step D: Digit-level exact proportionality mqMul b n (α i₀) (δ i j) = mqMul b n (α i) (δ i₀ j).
    have hprop_δ : ∀ (i : Fin s), i ∈ S → ∀ (j : Fin K),
        mqMul b n (α i₀) (δ i j) = mqMul b n (α i) (δ i₀ j) := by
      intro i hiS
      have hPi := hS_props i hiS
      have hPi0 := hS_props i₀ hi₀S
      have hcoord : ∀ (I_out : Fin b → Bool) (j : Fin K),
          mqMul b n (α i₀) (δ i j) I_out = mqMul b n (α i) (δ i₀ j) I_out := by
        intro I_out
        let c : ℕ → ℤ := fun j =>
          if hj : j < K then
            mqMul b n (α i₀) (δ i (Fin.mk j hj)) I_out - mqMul b n (α i) (δ i₀ (Fin.mk j hj)) I_out
          else 0
        have hc_lt : ∀ (j : ℕ), j < K → abs (c j) < (ℓ : ℤ) := by
          intro j hj
          set jf : Fin K := Fin.mk j hj
          set B_d : ℝ := (ℓ : ℝ) / ((2 : ℝ) * (B_dig : ℝ))
          have hBd_nonneg : (0 : ℝ) ≤ B_d := by
            have : (0 : ℝ) < (B_dig : ℝ) := by exact_mod_cast hBdig_ge1
            positivity
          have h1 := mqMul_infNorm_bound b n hn_pos (α i₀) (δ i jf) B_d hBd_nonneg
            (fun I => le_of_lt (hPi.2.2.2.2.1 I jf).2.2.2) I_out
          have h2 := mqMul_infNorm_bound b n hn_pos (α i) (δ i₀ jf) B_d hBd_nonneg
            (fun I => le_of_lt (hPi0.2.2.2.2.1 I jf).2.2.2) I_out
          have hA1 : ((Finset.sum (Finset.univ : Finset (Fin b → Bool)) (fun I => Int.natAbs (α i₀ I)) *
              Finset.prod (Finset.univ : Finset (Fin b)) n : ℕ) : ℝ) ≤ (A_op : ℝ) := by
            exact_mod_cast hAop_bound i₀
          have hA2 : ((Finset.sum (Finset.univ : Finset (Fin b → Bool)) (fun I => Int.natAbs (α i I)) *
              Finset.prod (Finset.univ : Finset (Fin b)) n : ℕ) : ℝ) ≤ (A_op : ℝ) := by
            exact_mod_cast hAop_bound i
          have hc_real : abs ((c j : ℤ) : ℝ) < (ℓ : ℝ) := by
            have hc_def : c j = mqMul b n (α i₀) (δ i jf) I_out - mqMul b n (α i) (δ i₀ jf) I_out := by
              simp only [c, hj, ↓reduceDIte, jf]
            have htri : abs ((c j : ℤ) : ℝ) ≤
                abs ((mqMul b n (α i₀) (δ i jf) I_out : ℤ) : ℝ) +
                  abs ((mqMul b n (α i) (δ i₀ jf) I_out : ℤ) : ℝ) := by
              rw [hc_def, Int.cast_sub]; exact abs_sub _ _
            have h1' : abs ((mqMul b n (α i₀) (δ i jf) I_out : ℤ) : ℝ) ≤ (A_op : ℝ) * B_d :=
              le_trans h1 (mul_le_mul_of_nonneg_right hA1 hBd_nonneg)
            have h2' : abs ((mqMul b n (α i) (δ i₀ jf) I_out : ℤ) : ℝ) ≤ (A_op : ℝ) * B_d :=
              le_trans h2 (mul_le_mul_of_nonneg_right hA2 hBd_nonneg)
            have hltℓ : (2 : ℝ) * (A_op : ℝ) * B_d < (ℓ : ℝ) := by
              have hBdig_pos : (0 : ℝ) < (B_dig : ℝ) := by exact_mod_cast hBdig_ge1
              have hℓpos_r : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (by omega : 0 < ℓ)
              have hA_lt_B : (A_op : ℝ) < (B_dig : ℝ) := by exact_mod_cast hBdig_gt
              have hcalc : (2 : ℝ) * (A_op : ℝ) * B_d = ((A_op : ℝ) / (B_dig : ℝ)) * (ℓ : ℝ) := by
                dsimp only [B_d]; field_simp
              rw [hcalc]
              have hfrac : (A_op : ℝ) / (B_dig : ℝ) < 1 := (div_lt_one hBdig_pos).mpr hA_lt_B
              nlinarith
            linarith
          exact_mod_cast hc_real
        have hc_sum : Finset.sum (Finset.range K) (fun j => c j * ((ℓ : ℤ) ^ j)) = 0 := by
          have hlin : ∀ (u : (Fin b → Bool) → ℤ) (v : Fin K → (Fin b → Bool) → ℤ),
              Finset.sum (Finset.univ : Finset (Fin K)) (fun j => mqMul b n u (v j) I_out * ((ℓ : ℤ) ^ j.val)) =
                mqMul b n u (fun I => Finset.sum (Finset.univ : Finset (Fin K)) (fun j => v j I * ((ℓ : ℤ) ^ j.val))) I_out := by
            intro u v
            unfold mqMul
            simp_rw [Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl (fun I _ => ?_)
            rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl (fun j _ => ?_)
            ring
          rw [← Fin.sum_univ_eq_sum_range (fun j => c j * ((ℓ : ℤ) ^ j)) K]
          have hcongr :
              Finset.sum (Finset.univ : Finset (Fin K)) (fun (j : Fin K) => c j.val * ((ℓ : ℤ) ^ j.val)) =
                Finset.sum (Finset.univ : Finset (Fin K))
                  (fun (j : Fin K) => mqMul b n (α i₀) (δ i j) I_out * ((ℓ : ℤ) ^ j.val) -
                    mqMul b n (α i) (δ i₀ j) I_out * ((ℓ : ℤ) ^ j.val)) := by
            refine Finset.sum_congr rfl (fun j _ => ?_)
            simp only [c, j.isLt, ↓reduceDIte]; ring
          rw [hcongr, Finset.sum_sub_distrib, hlin, hlin]
          have hhi_eq : (fun I => Finset.sum (Finset.univ : Finset (Fin K)) (fun j => δ i j I * ((ℓ : ℤ) ^ j.val))) = h i := by
            funext I; exact (hPi.2.2.2.2.2.1 I).symm
          have hhi0_eq : (fun I => Finset.sum (Finset.univ : Finset (Fin K)) (fun j => δ i₀ j I * ((ℓ : ℤ) ^ j.val))) = h i₀ := by
            funext I; exact (hPi0.2.2.2.2.2.1 I).symm
          rw [hhi_eq, hhi0_eq, hprop_h i hiS, sub_self]
        have hall0 := hodd_lem.2.2.2 c hc_lt hc_sum
        intro j
        have hj0 := hall0 j.val j.isLt
        simp only [c, j.isLt, ↓reduceDIte, Fin.eta] at hj0
        exact sub_eq_zero.mp hj0
      intro j; funext I_out; exact hcoord I_out j
    -- Step E: Walsh-Hadamard nonzero coordinate + Shi-Dong separation.
    have hPi0 := hS_props i₀ hi₀S
    have hex_δ0 : ∃ (j₀ : Fin K), ∃ (I₀ : Fin b → Bool), δ i₀ j₀ I₀ ≠ 0 := by
      rcases hPi0.2.2.1 with ⟨I₀, hI₀⟩
      by_contra hall
      push Not at hall
      have hzero : h i₀ I₀ = 0 := by
        rw [hPi0.2.2.2.2.2.1 I₀]
        refine Finset.sum_eq_zero (fun j _ => ?_)
        rw [hall j I₀, zero_mul]
      exact hI₀ hzero
    rcases hex_δ0 with ⟨j₀, I₀, hδ0_ne⟩
    have hδ0_not_dvd : ¬ (∀ (I : Fin b → Bool), ∃ (q' : ℤ), δ i₀ j₀ I = (ℓ : ℤ) * q') := by
      intro hall
      rcases hall I₀ with ⟨q', hq'⟩
      have hlt_r := (hPi0.2.2.2.2.1 I₀ j₀).2.2.2
      have hlt_ℓ : abs ((δ i₀ j₀ I₀ : ℤ) : ℝ) < (ℓ : ℝ) := by
        have h1 : (ℓ : ℝ) / ((2 : ℝ) * (B_dig : ℝ)) ≤ (ℓ : ℝ) := by
          have h2B : (1 : ℝ) ≤ (2 : ℝ) * (B_dig : ℝ) := by
            have : (1 : ℝ) ≤ (B_dig : ℝ) := by exact_mod_cast hBdig_ge1
            linarith
          exact div_le_self (Nat.cast_nonneg ℓ) h2B
        linarith
      have hlt_z : abs (δ i₀ j₀ I₀) < (ℓ : ℤ) := by exact_mod_cast hlt_ℓ
      have hq'_ne : q' ≠ 0 := by intro h0; rw [h0, mul_zero] at hq'; exact hδ0_ne hq'
      have hq'_abs : 1 ≤ abs q' := Int.one_le_abs hq'_ne
      rw [hq', abs_mul, abs_of_nonneg (by omega : (0 : ℤ) ≤ (ℓ : ℤ))] at hlt_z
      nlinarith
    have hex_σstar : ∃ (σstar : Fin b → Bool), ψ σstar (δ i₀ j₀) ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hδ0_not_dvd ((hWH (δ i₀ j₀)).mp hall)
    rcases hex_σstar with ⟨σstar, hσstar_ne⟩
    have hψ_add : ∀ (u v : (Fin b → Bool) → ℤ),
        ψ σstar (fun I => u I + v I) = ψ σstar u + ψ σstar v := by
      intro u v; simp only [ψ, ((htau.2.2.2.2.2.1 σstar).2.1 u v).1, hredℓ.2.1]
    have hψ_sub : ∀ (u v : (Fin b → Bool) → ℤ),
        ψ σstar (fun I => u I - v I) = ψ σstar u - ψ σstar v := by
      intro u v
      have h1 : (fun I => u I - v I) = fun I => u I + (-1 : ℤ) * v I := by funext I; ring
      have hneg : ψ σstar (fun I => (-1 : ℤ) * v I) = -(ψ σstar v) := by
        simp only [ψ]
        have ht : mqTau b σstar (fun I => (-1 : ℤ) * v I) = fun I => (-1 : ℤ) * mqTau b σstar v I := by
          funext I; simp only [mqTau]; ring
        rw [ht, hredℓ.2.2.1]; ring
      rw [h1, hψ_add, hneg]; ring
    have hψ_mul : ∀ (u v : (Fin b → Bool) → ℤ),
        ψ σstar (mqMul b n u v) = ψ σstar u * ψ σstar v := by
      intro u v; simp only [ψ, ((htau.2.2.2.2.2.1 σstar).2.1 u v).2, hredℓ.2.2.2.1]
    let sVal : Fin s → ZMod ℓ := fun i => ψ σstar (α i)
    have hsVal_sq : ∀ (i : Fin s), sVal i ^ 2 = (q i : ZMod ℓ) := by
      intro i
      rw [sq, ← hψ_mul]
      have hfun : mqMul b n (α i) (α i) = fun K => (q i : ℤ) * mqOne b K := by
        funext K
        by_cases hK : K = mqEmpty b
        · subst hK; rw [(hα_sq i).1, hring.1.1, mul_one]
        · rw [(hα_sq i).2 K hK, hring.1.2 K hK, mul_zero]
      rw [hfun]; simp only [ψ]
      have ht : mqTau b σstar (fun K => (q i : ℤ) * mqOne b K) =
          fun K => (q i : ℤ) * mqTau b σstar (mqOne b) K := by
        funext K; simp only [mqTau]; ring
      rw [ht, (htau.2.2.2.2.2.1 σstar).1, hredℓ.2.2.1, hredℓ.1, mul_one]; simp
    have hsVal_sq_ne : ∀ (i : Fin s), sVal i ^ 2 ≠ 0 := by
      intro i h0
      rw [hsVal_sq i] at h0
      have hdvd : ℓ ∣ q i := (ZMod.natCast_eq_zero_iff (q i) ℓ).mp h0
      have hle : ℓ ≤ q i := Nat.le_of_dvd (hq_pos i) hdvd
      have hlt := hℓ_gt_q i
      omega
    have hsVal_ne : ∀ (i : Fin s), sVal i ≠ 0 := fun i h0 => hsVal_sq_ne i (by rw [h0]; ring)
    have hsVal_sq_inj : ∀ (i₁ i₂ : Fin s), sVal i₁ ^ 2 = sVal i₂ ^ 2 → i₁ = i₂ := by
      intro i₁ i₂ heq
      rw [hsVal_sq i₁, hsVal_sq i₂] at heq
      have hval := congrArg ZMod.val heq
      rw [ZMod.val_natCast_of_lt (hℓ_gt_q i₁), ZMod.val_natCast_of_lt (hℓ_gt_q i₂)] at hval
      exact hq_inj hval
    have hsVal_inj : Function.Injective sVal := fun i₁ i₂ heq => hsVal_sq_inj i₁ i₂ (by rw [heq])
    let Y : Fin K → ZMod ℓ := fun j => ψ σstar (fun I => (dig t I j : ℤ))
    let H : Fin K → ZMod ℓ := fun j => ψ σstar (δ i₀ j) * (sVal i₀)⁻¹
    have hH_nz : ∃ (j : Fin K), H j ≠ 0 := ⟨j₀, mul_ne_zero hσstar_ne (inv_ne_zero (hsVal_ne i₀))⟩
    have hF_eq : ∀ (i : Fin s), i ∈ S →
        F (fun j => Y j + sVal i * H j) = F (fun j => Y j - sVal i * H j) := by
      intro i hiS
      have hPi := hS_props i hiS
      have hδ_line : ∀ (j : Fin K), ψ σstar (δ i j) = sVal i * H j := by
        intro j
        have h1 := congrArg (ψ σstar) (hprop_δ i hiS j)
        rw [hψ_mul, hψ_mul] at h1
        change sVal i₀ * ψ σstar (δ i j) = sVal i * ψ σstar (δ i₀ j) at h1
        have h2 := congrArg (fun x => (sVal i₀)⁻¹ * x) h1
        simp only [← mul_assoc, inv_mul_cancel₀ (hsVal_ne i₀), one_mul] at h2
        rw [h2]; dsimp only [H]; ring
      have hP_eq : (fun j => Y j + sVal i * H j) =
          (fun j => ψ σstar (fun I => (dig (xPlus i) I j : ℤ))) := by
        funext j
        have hfun : (fun I => (dig (xPlus i) I j : ℤ)) = fun I => (dig t I j : ℤ) + δ i j I := by
          funext I; exact (hPi.2.2.2.2.1 I j).2.1
        rw [hfun, hψ_add, hδ_line j]
      have hM_eq : (fun j => Y j - sVal i * H j) =
          (fun j => ψ σstar (fun I => (dig (xMinus i) I j : ℤ))) := by
        funext j
        have hfun : (fun I => (dig (xMinus i) I j : ℤ)) = fun I => (dig t I j : ℤ) - δ i j I := by
          funext I; exact (hPi.2.2.2.2.1 I j).2.2.1
        rw [hfun, hψ_sub, hδ_line j]
      rw [hP_eq, hM_eq]
      exact hPi.2.2.2.2.2.2 σstar
    rcases hFsep Y H hH_nz with ⟨_jstar, _P, _, _, _, _, _, _, _, _, _, _, hCardBound⟩
    let TS : Finset (ZMod ℓ) := S.image sVal
    have hTS_card : TS.card < k := by
      refine (hCardBound TS ?_ ?_).2
      · intro sv hsv
        rcases Finset.mem_image.mp hsv with ⟨i, hiS, rfl⟩
        exact ⟨hsVal_sq_ne i, hF_eq i hiS⟩
      · intro sv₁ hsv₁ sv₂ hsv₂ hsq
        rcases Finset.mem_image.mp hsv₁ with ⟨i₁, _, rfl⟩
        rcases Finset.mem_image.mp hsv₂ with ⟨i₂, _, rfl⟩
        rw [hsVal_sq_inj i₁ i₂ hsq]
    have hcard_eq : TS.card = S.card := Finset.card_image_of_injective S hsVal_inj
    omega

/-- Selects splitting primes ℓ ≡ 1 (mod 8 ∏ n_i) in bounded multiplicative intervals and assembles
an O(p^(1 / k^2))-coloring on ZMod p separating all but strictly fewer than k simultaneous symmetric
pairs t ± φ(α_i) M_den⁻¹ z. -/
theorem mqColor_exists :
    ∀ (b : ℕ), ∀ (n : Fin b → ℕ), (∀ (i : Fin b), (1 : ℕ) ≤ n i) → (∀ (I : Fin b →
      Bool), (∃ (i : Fin b), I i = Bool.true) → ¬(∃ (m : ℕ), m ^ (2 : ℕ) = mqSubprod b n I)) →
      ∀ (k : ℕ), (1 : ℕ) ≤ k → ∀ (s : ℕ), ∀ (α : Fin s → (Fin b → Bool) → ℤ),
      ∀ (M_den : ℕ), (1 : ℕ) ≤ M_den → ∀ (q : Fin s → ℕ), (∀ (i : Fin s), (1 : ℕ) ≤ q i) →
      Function.Injective q → (∀ (i : Fin s), mqMul b n (α i) (α i) (mqEmpty b) = (q i : ℤ) ∧
      (∀ (K : Fin b → Bool), K ≠ mqEmpty b → mqMul b n (α i) (α i) K = (0 : ℤ))) → ∃ (C_col : ℝ),
      ∃ (p₀ : ℕ), (0 : ℝ) < C_col ∧ ∀ (p : ℕ), Nat.Prime p → p₀ ≤ p → ∀ (r : Fin b →
      ZMod p), (∀ (i : Fin b), r i ^ (2 : ℕ) = (n i : ZMod p)) → ∃ (M : ℕ), ∃ (C : ZMod p →
      Fin M), (1 : ℕ) ≤ M ∧ (M : ℝ) ≤ C_col * Real.rpow (p : ℝ) ((1 : ℝ) / ((k ^ (2 : ℕ) : ℕ) : ℝ)) ∧
      (∀ (t : ZMod p), ∀ (z : ZMod p), z ≠ (0 : ZMod p) →
      Finset.card (Finset.filter (fun (i : Fin s) => C (t + mqReduce b p r (α i) * ZMod.inv p
      (M_den : ZMod p) * z) = C (t - mqReduce b p r (α i) * ZMod.inv p (M_den : ZMod p) * z))
      (Finset.univ : Finset (Fin s))) < k) := by
  intro b n hn_pos hn_indep k hk s α M_den hM_den q hq_pos hq_inj hα_sq
  have hreal := mqRealEmbed_props b n
  set D : ℕ := 2 ^ b
  have hD_ge1 : 1 ≤ D := Nat.one_le_two_pow
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD_ge1
  have hD_ne : (D : ℝ) ≠ 0 := ne_of_gt hD_pos
  set K : ℕ := k ^ 2
  have hK_ge1 : 1 ≤ K := by
    have : 1 ^ 2 ≤ k ^ 2 := Nat.pow_le_pow_left hk 2
    simpa using this
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK_ge1
  have hK_ne : (K : ℝ) ≠ 0 := ne_of_gt hK_pos
  set C₀ : ℝ := mqRealConst b n
  have hC0_ge1 : (1 : ℝ) ≤ C₀ := hreal.2.2.2.2.2.1
  set C_lift : ℝ := (3 : ℝ) * Real.sqrt (D : ℝ) * C₀ ^ (D - 1)
  have hClift_ge3 : (3 : ℝ) ≤ C_lift := by
    have hsqrtD : (1 : ℝ) ≤ Real.sqrt (D : ℝ) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hD_ge1)
    have hC0p : (1 : ℝ) ≤ C₀ ^ (D - 1) := one_le_pow₀ hC0_ge1
    have h1 : (1 : ℝ) ≤ Real.sqrt (D : ℝ) * C₀ ^ (D - 1) := one_le_mul_of_one_le_of_one_le hsqrtD hC0p
    dsimp only [C_lift]; linarith
  set P_n : ℕ := Finset.prod (Finset.univ : Finset (Fin b)) n
  have hPn_pos : 1 ≤ P_n := by
    have h1 : Finset.prod (Finset.univ : Finset (Fin b)) (fun (_ : Fin b) => (1 : ℕ)) ≤ P_n :=
      Finset.prod_le_prod (fun i _ => hn_pos i)
    simpa using h1
  set A_op : ℕ :=
    1 + Finset.sup (Finset.univ : Finset (Fin s))
      (fun i => Finset.sum (Finset.univ : Finset (Fin b → Bool)) (fun I => Int.natAbs (α i I)) * P_n)
  have hAop_ge1 : 1 ≤ A_op := by omega
  have hAop_bound : ∀ (i : Fin s),
      Finset.sum (Finset.univ : Finset (Fin b → Bool)) (fun I => Int.natAbs (α i I)) * P_n ≤ A_op := by
    intro i
    have hle := Finset.le_sup (f := fun j =>
      Finset.sum (Finset.univ : Finset (Fin b → Bool)) (fun I => Int.natAbs (α j I)) * P_n)
      (Finset.mem_univ i)
    omega
  set B_top : ℕ := Nat.ceil ((3 : ℝ) * (A_op : ℝ) * C_lift * C₀) + 1
  have hBtop_ge1 : 1 ≤ B_top := by omega
  have hBtop_gt : (3 : ℝ) * (A_op : ℝ) * C_lift * C₀ < (B_top : ℝ) := by
    have h1 := Nat.le_ceil ((3 : ℝ) * (A_op : ℝ) * C_lift * C₀)
    have h2 : (B_top : ℝ) = ((Nat.ceil ((3 : ℝ) * (A_op : ℝ) * C_lift * C₀) : ℕ) : ℝ) + 1 := by
      simp [B_top]
    linarith
  set B_dig : ℕ := 4 * A_op + 1
  have hBdig_gt : A_op < B_dig := by omega
  have hBdig_ge1 : 1 ≤ B_dig := by omega
  set Q_split : ℕ := 8 * P_n
  rcases existsPrimeInBoundedMultiplicativeIntervalAP Q_split (by omega) 1 (Nat.coprime_one_left Q_split)
    with ⟨C_AP, N_AP, hCAP_gt1, hAP_prime⟩
  have hCAP_pos : (0 : ℝ) < C_AP := by linarith
  set q_max : ℕ := Finset.sup (Finset.univ : Finset (Fin s)) q
  have hq_le_max : ∀ (i : Fin s), q i ≤ q_max := fun i => Finset.le_sup (f := q) (Finset.mem_univ i)
  set N_req : ℕ := max (max N_AP q_max) 2
  set p₀ : ℕ := max (max 3 (max (q_max + 1) (M_den + 1))) (N_req ^ (D * K))
  set C_col : ℝ :=
    (B_top : ℝ) ^ D * (2 : ℝ) ^ (D * K) * (B_dig : ℝ) ^ (D * K) *
      ((2 : ℝ) * C_AP * Real.rpow ((4 : ℝ) * C_lift) ((1 : ℝ) / (K : ℝ))) ^ D
  have hCcol_pos : (0 : ℝ) < C_col := by
    have h4Clift : (0 : ℝ) < (4 : ℝ) * C_lift := by linarith
    have hrpow : (0 : ℝ) < Real.rpow ((4 : ℝ) * C_lift) ((1 : ℝ) / (K : ℝ)) :=
      Real.rpow_pos_of_pos h4Clift _
    have hBtop_pos : (0 : ℝ) < (B_top : ℝ) := by exact_mod_cast hBtop_ge1
    have hBdig_pos : (0 : ℝ) < (B_dig : ℝ) := by exact_mod_cast hBdig_ge1
    positivity
  refine ⟨C_col, p₀, hCcol_pos, ?_⟩
  intro p hp hp0 r hr
  have hp3 : 3 ≤ p := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hp0
  have hp2 : p ≠ 2 := by omega
  have hp_gt_qmax : q_max < p := by
    have h1 : q_max + 1 ≤ p :=
      le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)) hp0
    omega
  have hp_gt_Mden : M_den < p := by
    have h1 : M_den + 1 ≤ p :=
      le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)) hp0
    omega
  have hp_ge_pow : N_req ^ (D * K) ≤ p := le_trans (le_max_right _ _) hp0
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  set pRootD : ℝ := Real.rpow (p : ℝ) ((1 : ℝ) / (D : ℝ))
  have hpRootD_ge1 : (1 : ℝ) ≤ pRootD :=
    Real.one_le_rpow (by exact_mod_cast hp.one_le) (by positivity)
  have hpRootD_pos : (0 : ℝ) < pRootD := by linarith
  set R₀ : ℝ := C_lift * pRootD
  have hR0_ge3 : (3 : ℝ) ≤ R₀ := by nlinarith
  have hR0_pos : (0 : ℝ) < R₀ := by linarith
  set S₀ : ℕ := Nat.ceil R₀
  have hR0_le_S0 : R₀ ≤ (S₀ : ℝ) := Nat.le_ceil R₀
  have h2S0_lt_3R0 : ((2 * S₀ + 1 : ℕ) : ℝ) < (3 : ℝ) * R₀ := by
    have hlt : (S₀ : ℝ) < R₀ + 1 := Nat.ceil_lt_add_one (le_of_lt hR0_pos)
    push_cast; linarith
  set X_rpow : ℝ := Real.rpow ((4 : ℝ) * R₀) ((1 : ℝ) / (K : ℝ))
  have hXrpow_ge1 : (1 : ℝ) ≤ X_rpow := Real.one_le_rpow (by linarith) (by positivity)
  set N : ℕ := Nat.ceil X_rpow
  have hN_ge_Nreq : N_req ≤ N := by
    have h1 : (N_req : ℝ) ^ (D * K) ≤ (p : ℝ) := by exact_mod_cast hp_ge_pow
    have h2 : (N_req : ℝ) ^ K ≤ pRootD := by
      have hpow_r : ((N_req : ℝ) ^ (D * K)) ^ ((1 : ℝ) / (D : ℝ)) ≤ pRootD :=
        Real.rpow_le_rpow (by positivity) h1 (by positivity : (0 : ℝ) ≤ (1 : ℝ) / (D : ℝ))
      have hsimp : (((N_req : ℝ) ^ (D * K)) ^ ((1 : ℝ) / (D : ℝ))) = (N_req : ℝ) ^ K := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
        have hexp : ((D * K : ℕ) : ℝ) * ((1 : ℝ) / (D : ℝ)) = (K : ℝ) := by push_cast; field_simp
        rw [hexp, Real.rpow_natCast]
      exact le_trans (le_of_eq hsimp.symm) hpow_r
    have h3 : (N_req : ℝ) ^ K ≤ (4 : ℝ) * R₀ := le_trans h2 (by nlinarith)
    have h4 : (N_req : ℝ) ≤ X_rpow := by
      have hpow_r : ((N_req : ℝ) ^ K) ^ ((1 : ℝ) / (K : ℝ)) ≤ X_rpow :=
        Real.rpow_le_rpow (by positivity) h3 (by positivity : (0 : ℝ) ≤ (1 : ℝ) / (K : ℝ))
      have hsimp : (((N_req : ℝ) ^ K) ^ ((1 : ℝ) / (K : ℝ))) = (N_req : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
        have hexp : (K : ℝ) * ((1 : ℝ) / (K : ℝ)) = 1 := mul_one_div_cancel hK_ne
        rw [hexp, Real.rpow_one]
      exact le_trans (le_of_eq hsimp.symm) hpow_r
    exact_mod_cast le_trans h4 (Nat.le_ceil X_rpow)
  have hN_ge_NAP : N_AP ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN_ge_Nreq
  have hN_ge_qmax : q_max ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN_ge_Nreq
  rcases hAP_prime N hN_ge_NAP with ⟨ℓ, hℓ_prime, hℓ_mod, hN_lt_ℓ, hℓ_le⟩
  have hℓ_gt_qmax : q_max < ℓ := lt_of_le_of_lt hN_ge_qmax hN_lt_ℓ
  have h2S0_lt_ℓK : 2 * S₀ + 1 < ℓ ^ K := by
    have h1 : X_rpow < (ℓ : ℝ) := lt_of_le_of_lt (Nat.le_ceil X_rpow) (by exact_mod_cast hN_lt_ℓ)
    have h2 : X_rpow ^ K < (ℓ : ℝ) ^ K := pow_lt_pow_left₀ h1 (by linarith) (by omega)
    have hXpow : X_rpow ^ K = (4 : ℝ) * R₀ := by
      change (((4 : ℝ) * R₀) ^ ((1 : ℝ) / (K : ℝ))) ^ K = (4 : ℝ) * R₀
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
      have hexp : ((1 : ℝ) / (K : ℝ)) * (K : ℝ) = 1 := one_div_mul_cancel hK_ne
      rw [hexp, Real.rpow_one]
    have h3 : ((2 * S₀ + 1 : ℕ) : ℝ) < ((ℓ ^ K : ℕ) : ℝ) := by
      rw [hXpow] at h2
      rw [Nat.cast_pow]
      linarith
    exact_mod_cast h3
  have hℓD_bound :
      ((ℓ ^ D : ℕ) : ℝ) ≤
        ((2 : ℝ) * C_AP * Real.rpow ((4 : ℝ) * C_lift) ((1 : ℝ) / (K : ℝ))) ^ D *
          Real.rpow (p : ℝ) ((1 : ℝ) / (K : ℝ)) := by
    have hN_le : (N : ℝ) ≤ (2 : ℝ) * X_rpow := by
      have hlt : (N : ℝ) < X_rpow + 1 := Nat.ceil_lt_add_one (by linarith)
      linarith
    have hX_split : X_rpow =
        Real.rpow ((4 : ℝ) * C_lift) ((1 : ℝ) / (K : ℝ)) *
          Real.rpow (p : ℝ) ((1 : ℝ) / ((D : ℝ) * (K : ℝ))) := by
      change ((4 : ℝ) * (C_lift * pRootD)) ^ ((1 : ℝ) / (K : ℝ)) = _
      rw [← mul_assoc, Real.mul_rpow (by linarith) (le_of_lt hpRootD_pos)]
      congr 1
      change ((p : ℝ) ^ ((1 : ℝ) / (D : ℝ))) ^ ((1 : ℝ) / (K : ℝ)) = _
      rw [← Real.rpow_mul (le_of_lt hp_pos)]
      congr 1; ring
    have hℓ_le2 :
        (ℓ : ℝ) ≤
          ((2 : ℝ) * C_AP * Real.rpow ((4 : ℝ) * C_lift) ((1 : ℝ) / (K : ℝ))) *
            Real.rpow (p : ℝ) ((1 : ℝ) / ((D : ℝ) * (K : ℝ))) := by
      calc (ℓ : ℝ) ≤ C_AP * (N : ℝ) := hℓ_le
        _ ≤ C_AP * ((2 : ℝ) * X_rpow) := mul_le_mul_of_nonneg_left hN_le (le_of_lt hCAP_pos)
        _ = ((2 : ℝ) * C_AP * Real.rpow ((4 : ℝ) * C_lift) ((1 : ℝ) / (K : ℝ))) *
              Real.rpow (p : ℝ) ((1 : ℝ) / ((D : ℝ) * (K : ℝ))) := by
            rw [hX_split]; ring
    have hpow := pow_le_pow_left₀ (Nat.cast_nonneg ℓ) hℓ_le2 D
    rw [mul_pow] at hpow
    have hp_pow :
        (Real.rpow (p : ℝ) ((1 : ℝ) / ((D : ℝ) * (K : ℝ)))) ^ D =
          Real.rpow (p : ℝ) ((1 : ℝ) / (K : ℝ)) := by
      change ((p : ℝ) ^ ((1 : ℝ) / ((D : ℝ) * (K : ℝ)))) ^ D = (p : ℝ) ^ ((1 : ℝ) / (K : ℝ))
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hp_pos)]
      congr 1; field_simp
    rw [hp_pow] at hpow
    simpa [Nat.cast_pow] using hpow
  rcases mqColor_separation_given_prime b n hn_pos hn_indep k hk s α M_den hM_den q hq_pos hq_inj hα_sq
      p hp hp2 hp_gt_Mden (fun i => lt_of_le_of_lt (hq_le_max i) hp_gt_qmax) r hr
      A_op hAop_ge1 hAop_bound B_top hBtop_ge1 B_dig hBdig_gt S₀ R₀ rfl hR0_le_S0 h2S0_lt_3R0
      hBtop_gt ℓ hℓ_prime hℓ_mod (fun i => lt_of_le_of_lt (hq_le_max i) hℓ_gt_qmax) h2S0_lt_ℓK
    with ⟨M, C, hM_eq, hC_sep⟩
  have hM_ge1 : 1 ≤ M := by
    rw [hM_eq]
    have h1 : 0 < B_top ^ D := Nat.pow_pos hBtop_ge1
    have h2 : 0 < 2 ^ (D * K) := Nat.pow_pos (by decide : 0 < 2)
    have h3 : 0 < B_dig ^ (D * K) := Nat.pow_pos hBdig_ge1
    have h4 : 0 < ℓ ^ D := Nat.pow_pos hℓ_prime.pos
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos h1 h2) h3) h4
  have hM_bound : (M : ℝ) ≤ C_col * Real.rpow (p : ℝ) ((1 : ℝ) / (K : ℝ)) := by
    rw [hM_eq]
    have hpref : (0 : ℝ) ≤ (B_top : ℝ) ^ D * (2 : ℝ) ^ (D * K) * (B_dig : ℝ) ^ (D * K) := by
      positivity
    have hmul := mul_le_mul_of_nonneg_left hℓD_bound hpref
    have hcastM : ((B_top ^ D * 2 ^ (D * K) * B_dig ^ (D * K) * ℓ ^ D : ℕ) : ℝ) =
        ((B_top : ℝ) ^ D * (2 : ℝ) ^ (D * K) * (B_dig : ℝ) ^ (D * K)) * ((ℓ ^ D : ℕ) : ℝ) := by
      push_cast; ring
    rw [hcastM]
    simpa [C_col, mul_assoc] using hmul
  exact ⟨M, C, hM_ge1, hM_bound, hC_sep⟩

end Erdos66

module

public import Mathlib

/-! # Elementary estimates for primes and weighted sums -/

@[expose] public section

namespace Erdos66

/-- Finite summation by parts: for a : ℕ → ℂ, f : ℕ → ℝ, and M + 1 ≤ N, the weighted sum ∑_{k=M+1}^N
a(k) f(k) equals A(N) f(N) - A(M) f(M + 1) + ∑_{k=M+1}^{N-1} A(k) (f(k) - f(k + 1)), where A(k) =
∑_{j=1}^k a(j). -/
theorem abelSummationIdentity :
    ∀ (a : ℕ → ℂ) (f : ℕ → ℝ) (M : ℕ) (N : ℕ), M + 1 ≤ N →
      Finset.sum (Finset.Ioc M N) (fun (k : ℕ) => a k * (f k : ℂ)) =
      Finset.sum (Finset.Icc (1 : ℕ) N) a * (f N : ℂ) - Finset.sum (Finset.Icc (1 : ℕ) M) a * (f
      (M + 1) : ℂ) + Finset.sum (Finset.Ioc M (N - 1)) (fun (k : ℕ) =>
      Finset.sum (Finset.Icc (1 : ℕ) k) a * (((f k - f (k + 1) : ℝ) : ℂ))) := by
  intro a f M N hMN
  -- Prove the summation-by-parts identity by induction on N ≥ M + 1.
  induction N, hMN using Nat.le_induction with
  | base =>
    have hsub : M + 1 - 1 = M := by omega
    rw [hsub, Finset.Ioc_self, Finset.sum_empty, add_zero]
    have hIoc1 : Finset.Ioc M (M + 1) = {M + 1} := by
      ext k
      simp only [Finset.mem_Ioc, Finset.mem_singleton]
      omega
    rw [hIoc1, Finset.sum_singleton, Finset.sum_Icc_succ_top (by omega)]
    ring
  | succ r hr ihr =>
    have hIoc_step : Finset.Ioc M (r + 1) = insert (r + 1) (Finset.Ioc M r) := by
      ext k
      simp only [Finset.mem_Ioc, Finset.mem_insert]
      omega
    have hnotmem : r + 1 ∉ Finset.Ioc M r := by
      simp only [Finset.mem_Ioc]
      omega
    rw [hIoc_step, Finset.sum_insert hnotmem, ihr]
    have hsub : r + 1 - 1 = r := by omega
    rw [hsub]
    have hIoc_prev : Finset.Ioc M r = insert r (Finset.Ioc M (r - 1)) := by
      ext k
      simp only [Finset.mem_Ioc, Finset.mem_insert]
      omega
    have hnotmem_prev : r ∉ Finset.Ioc M (r - 1) := by
      simp only [Finset.mem_Ioc]
      omega
    rw [hIoc_prev, Finset.sum_insert hnotmem_prev, Finset.sum_Icc_succ_top (by omega)]
    push_cast
    ring

/-- The Chebyshev second function ψ(X), defined as the sum of the von Mangoldt function Λ(d) over
all integers d with 1 ≤ d ≤ X. -/
noncomputable def chebyshevPsi : ℕ → ℝ :=
  fun (X : ℕ) => Finset.sum (Finset.Icc (1 : ℕ) X) (fun (d : ℕ) => ArithmeticFunction.vonMangoldt d)

/-- For every natural number n, the real natural logarithm Real.log n is nonnegative. -/
theorem natLogNonneg : ∀ (n : ℕ), (0 : ℝ) ≤ Real.log (n : ℝ) := by
  intro n
  cases n with
  | zero =>
    simp [Real.log_zero]
  | succ k =>
    apply Real.log_nonneg
    have h1 : (1 : ℕ) ≤ k + 1 := by omega
    exact_mod_cast h1

/-- For every integer k ≥ 3, log(k + 1) / (k + 1) ≤ log k / k. -/
theorem logDivNatAntitone :
    ∀ (k : ℕ), (3 : ℕ) ≤ k → Real.log ((k + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ) ≤
      Real.log (k : ℝ) / (k : ℝ) := by
  intro k hk
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hk1pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  -- From (1 + 1 / k)^k ≤ exp 1 < 3 ≤ k, deduce (k + 1)^k ≤ k^(k + 1) and take logs.
  have h1 : ((k + 1 : ℕ) : ℝ) / (k : ℝ) ≤ Real.exp ((1 : ℝ) / (k : ℝ)) := by
    have heq : ((k + 1 : ℕ) : ℝ) / (k : ℝ) = (1 : ℝ) / (k : ℝ) + (1 : ℝ) := by
      push_cast
      field_simp [ne_of_gt hkpos]
      ring
    rw [heq]
    exact Real.add_one_le_exp ((1 : ℝ) / (k : ℝ))
  have hpow : (((k + 1 : ℕ) : ℝ) / (k : ℝ)) ^ k ≤ (k : ℝ) := by
    have h2 : (((k + 1 : ℕ) : ℝ) / (k : ℝ)) ^ k ≤ (Real.exp ((1 : ℝ) / (k : ℝ))) ^ k :=
      pow_le_pow_left₀ (by positivity) h1 k
    have hexp : (Real.exp ((1 : ℝ) / (k : ℝ))) ^ k = Real.exp (1 : ℝ) := by
      rw [← Real.exp_natCast_mul]
      congr 1
      field_simp [ne_of_gt hkpos]
    have h3 : Real.exp (1 : ℝ) ≤ (3 : ℝ) := le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num))
    have h3k : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hpow_mul : ((k + 1 : ℕ) : ℝ) ^ k ≤ (k : ℝ) ^ (k + 1) := by
    rw [div_pow, div_le_iff₀ (pow_pos hkpos k)] at hpow
    rw [pow_succ']
    linarith
  have hlog : Real.log (((k + 1 : ℕ) : ℝ) ^ k) ≤ Real.log ((k : ℝ) ^ (k + 1)) :=
    Real.log_le_log (pow_pos hk1pos k) hpow_mul
  rw [Real.log_pow, Real.log_pow] at hlog
  rw [div_le_div_iff₀ hk1pos hkpos]
  push_cast at hlog ⊢
  linarith

/-- For any natural number X and any real-valued function F on pairs of natural numbers, summing
F(d, n / d) over 1 ≤ n ≤ X and divisors d of n equals summing F(d, m) over 1 ≤ d ≤ X and 1 ≤ m ≤ ⌊X
/ d⌋. -/
theorem divisorHyperbolaSumReal :
    ∀ (X : ℕ) (F : ℕ → ℕ → ℝ), Finset.sum (Finset.Icc (1 : ℕ) X) (fun (n : ℕ) =>
      Finset.sum (Nat.divisors n) (fun (d : ℕ) => F d (n / d))) =
      Finset.sum (Finset.Icc (1 : ℕ) X) (fun (d : ℕ) => Finset.sum (Finset.Icc (1 : ℕ) (X / d)) (fun
      (m : ℕ) => F d m)) := by
  intro X F
  -- Rewrite both iterated sums as sigma-type finset sums and apply the hyperbola bijection (n, d) ↔ (d, n / d).
  rw [Finset.sum_sigma', Finset.sum_sigma']
  apply Finset.sum_nbij'
    (fun (p : (n : ℕ) × ℕ) => (⟨p.2, p.1 / p.2⟩ : (d : ℕ) × ℕ))
    (fun (q : (d : ℕ) × ℕ) => (⟨q.1 * q.2, q.1⟩ : (n : ℕ) × ℕ))
  · intro p hp
    rcases Finset.mem_sigma.mp hp with ⟨hn, hd⟩
    rcases Finset.mem_Icc.mp hn with ⟨h1n, hnX⟩
    rcases Nat.mem_divisors.mp hd with ⟨hdn, hn0⟩
    have hdpos : 0 < p.2 := Nat.pos_of_dvd_of_pos hdn (by omega)
    have hdle : p.2 ≤ p.1 := Nat.le_of_dvd (by omega) hdn
    have hqpos : 1 ≤ p.1 / p.2 := (Nat.le_div_iff_mul_le hdpos).mpr (by omega)
    have hqle : p.1 / p.2 ≤ X / p.2 := Nat.div_le_div_right hnX
    exact Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hdpos, le_trans hdle hnX⟩,
      Finset.mem_Icc.mpr ⟨hqpos, hqle⟩⟩
  · intro q hq
    rcases Finset.mem_sigma.mp hq with ⟨hd, hm⟩
    rcases Finset.mem_Icc.mp hd with ⟨h1d, hdX⟩
    rcases Finset.mem_Icc.mp hm with ⟨h1m, hmXd⟩
    have hprod_pos : 1 ≤ q.1 * q.2 := Nat.mul_pos (by omega) (by omega)
    have hprod_le : q.1 * q.2 ≤ X :=
      le_trans (Nat.mul_le_mul_left q.1 hmXd) (Nat.mul_div_le X q.1)
    exact Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hprod_pos, hprod_le⟩,
      Nat.mem_divisors.mpr ⟨dvd_mul_right q.1 q.2, Nat.pos_iff_ne_zero.mp hprod_pos⟩⟩
  · intro p hp
    rcases Finset.mem_sigma.mp hp with ⟨hn, hd⟩
    rcases Nat.mem_divisors.mp hd with ⟨hdn, hn0⟩
    exact Sigma.ext (Nat.mul_div_cancel' hdn) (heq_of_eq rfl)
  · intro q hq
    rcases Finset.mem_sigma.mp hq with ⟨hd, hm⟩
    rcases Finset.mem_Icc.mp hd with ⟨h1d, hdX⟩
    exact Sigma.ext rfl (heq_of_eq (Nat.mul_div_cancel_left q.2 (by omega)))
  · intro p hp
    rfl

/-- For every integer n ≥ 2 and every natural number X, the finite geometric sums ∑_{k=1}^X n^(-k)
and ∑_{k=2}^X n^(-k) are bounded above by 1 / (n - 1) and 1 / (n (n - 1)), respectively. -/
theorem invPowGeomSumLe :
    ∀ (n : ℕ), (2 : ℕ) ≤ n → ∀ (X : ℕ), Finset.sum (Finset.Icc (1 : ℕ) X) (fun (k : ℕ) =>
      (1 : ℝ) / ((n : ℝ) ^ k)) ≤ (1 : ℝ) / ((n : ℝ) - (1 : ℝ)) ∧
      Finset.sum (Finset.Icc (2 : ℕ) X) (fun (k : ℕ) => (1 : ℝ) / ((n : ℝ) ^ k)) ≤
      (1 : ℝ) / ((n : ℝ) * ((n : ℝ) - (1 : ℝ))) := by
  intro n hn X
  have hn2r : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < (n : ℝ) := by linarith
  have hnm1pos : (0 : ℝ) < (n : ℝ) - (1 : ℝ) := by linarith
  have hnne : (n : ℝ) ≠ (0 : ℝ) := ne_of_gt hnpos
  constructor
  · -- Prove (n - 1) * ∑_{k=1}^X n^(-k) = 1 - n^(-X) ≤ 1 by induction on X.
    have htele : ∀ (M : ℕ),
        ((n : ℝ) - (1 : ℝ)) *
            Finset.sum (Finset.Icc (1 : ℕ) M) (fun (k : ℕ) => (1 : ℝ) / ((n : ℝ) ^ k)) =
          (1 : ℝ) - (1 : ℝ) / ((n : ℝ) ^ M) := by
      intro M
      induction M with
      | zero =>
        simp
      | succ m ih =>
        rw [Finset.sum_Icc_succ_top (by omega), mul_add, ih, pow_succ]
        have hpowne : (n : ℝ) ^ m ≠ (0 : ℝ) := pow_ne_zero m hnne
        field_simp [hnne, hpowne]
        ring
    have hnn : (0 : ℝ) ≤ (1 : ℝ) / ((n : ℝ) ^ X) := by positivity
    rw [le_div_iff₀' hnm1pos]
    linarith [htele X]
  · -- Prove (n - 1) * ∑_{k=2}^X n^(-k) ≤ 1 / n by case splitting X < 2 vs 2 ≤ X.
    have htele2 :
        ((n : ℝ) - (1 : ℝ)) *
            Finset.sum (Finset.Icc (2 : ℕ) X) (fun (k : ℕ) => (1 : ℝ) / ((n : ℝ) ^ k)) ≤
          (1 : ℝ) / (n : ℝ) := by
      by_cases hX2 : 2 ≤ X
      · have hexact : ∀ (M : ℕ), 2 ≤ M →
            ((n : ℝ) - (1 : ℝ)) *
                Finset.sum (Finset.Icc (2 : ℕ) M) (fun (k : ℕ) => (1 : ℝ) / ((n : ℝ) ^ k)) =
              (1 : ℝ) / (n : ℝ) - (1 : ℝ) / ((n : ℝ) ^ M) := by
          intro M hM
          induction M, hM using Nat.le_induction with
          | base =>
            simp only [Finset.Icc_self, Finset.sum_singleton]
            field_simp [hnne]
          | succ r hr ihr =>
            rw [Finset.sum_Icc_succ_top (by omega), mul_add, ihr, pow_succ]
            have hpowne : (n : ℝ) ^ r ≠ (0 : ℝ) := pow_ne_zero r hnne
            field_simp [hnne, hpowne]
            ring
        have hnn : (0 : ℝ) ≤ (1 : ℝ) / ((n : ℝ) ^ X) := by positivity
        linarith [hexact X hX2]
      · simp only [Finset.Icc_eq_empty hX2, Finset.sum_empty, mul_zero]
        positivity
    rw [le_div_iff₀ (mul_pos hnpos hnm1pos)]
    have hmul := mul_le_mul_of_nonneg_left htele2 (le_of_lt hnpos)
    have hcancel : (n : ℝ) * ((1 : ℝ) / (n : ℝ)) = (1 : ℝ) := by
      field_simp [hnne]
    nlinarith

/-- For every integer n ≥ 2, log n / (n (n - 1)) is bounded above by the telescoping term 6 (1 / √(n
- 1) - 1 / √n). -/
theorem logDivMulPredLeSqrtDiff :
    ∀ (n : ℕ), (2 : ℕ) ≤ n → Real.log (n : ℝ) / ((n : ℝ) * ((n : ℝ) - (1 : ℝ))) ≤
      (6 : ℝ) * ((1 : ℝ) / Real.sqrt (((n - 1 : ℕ) : ℝ)) - (1 : ℝ) / Real.sqrt (n : ℝ)) := by
  intro n hn
  have hn2r : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < (n : ℝ) := by linarith
  have hn1eq : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - (1 : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  rw [hn1eq]
  set sn : ℝ := Real.sqrt (n : ℝ)
  set sm : ℝ := Real.sqrt ((n : ℝ) - (1 : ℝ))
  have hsn_pos : (0 : ℝ) < sn := Real.sqrt_pos.mpr hnpos
  have hsm_pos : (0 : ℝ) < sm := Real.sqrt_pos.mpr (by linarith)
  have hsn_sq : sn ^ 2 = (n : ℝ) := Real.sq_sqrt (le_of_lt hnpos)
  have hsm_sq : sm ^ 2 = (n : ℝ) - (1 : ℝ) := Real.sq_sqrt (by linarith)
  -- Bound log n = 2 log(√n) ≤ 2 √n and compare against the rationalized difference 1 / sm - 1 / sn.
  have hlog_le : Real.log (n : ℝ) ≤ (2 : ℝ) * sn := by
    have h1 := Real.log_le_sub_one_of_pos hsn_pos
    have h2 : Real.log (n : ℝ) = (2 : ℝ) * Real.log sn := by
      conv_lhs => rw [← hsn_sq]
      rw [Real.log_pow]
      push_cast
      ring
    linarith
  have hsn_le_2sm : sn ≤ (2 : ℝ) * sm := by
    have hsq : sn ^ 2 ≤ ((2 : ℝ) * sm) ^ 2 := by nlinarith
    nlinarith
  have hdiff_id : (1 : ℝ) / sm - (1 : ℝ) / sn = (1 : ℝ) / (sm * sn * (sn + sm)) := by
    have hne1 : sm ≠ (0 : ℝ) := ne_of_gt hsm_pos
    have hne2 : sn ≠ (0 : ℝ) := ne_of_gt hsn_pos
    have hne3 : sn + sm ≠ (0 : ℝ) := by linarith
    field_simp [hne1, hne2, hne3]
    nlinarith
  rw [hdiff_id]
  have hden1 : (0 : ℝ) < (n : ℝ) * ((n : ℝ) - (1 : ℝ)) := by nlinarith
  have hden2 : (0 : ℝ) < sm * sn * (sn + sm) := by positivity
  have hstep_a :
      Real.log (n : ℝ) / ((n : ℝ) * ((n : ℝ) - (1 : ℝ))) ≤
        ((2 : ℝ) * sn) / ((n : ℝ) * ((n : ℝ) - (1 : ℝ))) :=
    div_le_div_of_nonneg_right hlog_le (le_of_lt hden1)
  have hstep_b :
      ((2 : ℝ) * sn) / ((n : ℝ) * ((n : ℝ) - (1 : ℝ))) ≤
        (6 : ℝ) * ((1 : ℝ) / (sm * sn * (sn + sm))) := by
    rw [show (6 : ℝ) * ((1 : ℝ) / (sm * sn * (sn + sm))) =
        (6 : ℝ) / (sm * sn * (sn + sm)) by ring]
    rw [div_le_div_iff₀ hden1 hden2]
    have hsum_le : sn + sm ≤ (3 : ℝ) * sm := by linarith
    have hprod1 : sm * (sn + sm) ≤ (3 : ℝ) * sm ^ 2 := by nlinarith
    have hprod2 : (2 : ℝ) * sn ^ 2 * (sm * (sn + sm)) ≤ (6 : ℝ) * sn ^ 2 * sm ^ 2 := by nlinarith
    nlinarith [hsn_sq, hsm_sq]
  exact le_trans hstep_a hstep_b

/-- For every natural number M, the sum of Real.log n over 0 ≤ n ≤ M is at most M * Real.log M. -/
theorem logRangeSumLe :
    ∀ (M : ℕ), Finset.sum (Finset.range (M + 1)) (fun (n : ℕ) => Real.log (n : ℝ)) ≤
      (M : ℝ) * Real.log (M : ℝ) := by
  intro M
  cases M with
  | zero =>
    simp [Real.log_zero]
  | succ m =>
    -- Drop the `n = 0` term (`log 0 = 0`) and bound each of the remaining `m + 1` terms by `log (m + 1)`.
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, Real.log_zero, add_zero]
    have hle :
        Finset.sum (Finset.range (m + 1)) (fun (k : ℕ) => Real.log ((k + 1 : ℕ) : ℝ)) ≤
          Finset.sum (Finset.range (m + 1)) (fun (k : ℕ) => Real.log ((m + 1 : ℕ) : ℝ)) := by
      apply Finset.sum_le_sum
      intro k hk
      have hklt : k < m + 1 := Finset.mem_range.mp hk
      have hpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have hkle : ((k + 1 : ℕ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast hklt
      exact Real.log_le_log hpos hkle
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hle
    exact hle

/-- Every prime power n has prime least factor p = minFac n, positive multiplicity k = factorization
n p ≥ 1, and satisfies p^k = n. -/
theorem primePowDecomp :
    ∀ (n : ℕ), IsPrimePow n → Nat.Prime (Nat.minFac n) ∧ (1 : ℕ) ≤ Nat.factorization n (Nat.minFac n) ∧
      (Nat.minFac n) ^ (Nat.factorization n (Nat.minFac n)) = n := by
  intro n hn
  rcases (isPrimePow_nat_iff n).mp hn with ⟨p, k, hp, hk, hpk⟩
  subst hpk
  have hmin : Nat.minFac (p ^ k) = p := hp.pow_minFac (by omega)
  have hfac : Nat.factorization (p ^ k) p = k := by
    simp [Nat.factorization_pow, hp.factorization_self]
  rw [hmin, hfac]
  exact ⟨hp, hk, rfl⟩

/-- Universal Abel summation bound: if the partial sums of a : ℕ → ℂ have norm at most Q ≥ 0 and f :
ℕ → ℝ is nonnegative and nonincreasing from M + 1 onward, then ‖∑_{k=M+1}^N a(k) f(k)‖ ≤ 2 Q f(M +
1) for every N ≥ M. -/
theorem abelSummationBound :
    ∀ (a : ℕ → ℂ) (f : ℕ → ℝ) (Q : ℝ) (M : ℕ) (N : ℕ), (0 : ℝ) ≤ Q →
      (∀ (k : ℕ), norm (Finset.sum (Finset.Icc (1 : ℕ) k) a) ≤ Q) → (0 : ℝ) ≤ f (M + 1) →
      (∀ (k : ℕ), M + 1 ≤ k → (0 : ℝ) ≤ f (k + 1) ∧ f (k + 1) ≤ f k) → M ≤ N →
      norm (Finset.sum (Finset.Ioc M N) (fun (k : ℕ) => a k * (f k : ℂ))) ≤ (2 : ℝ) * Q * f (M + 1) :=
      by
  intro a f Q M N hQ hA hfM hfmono hMN
  by_cases hEq : N = M
  · subst hEq
    simp only [Finset.Ioc_self, Finset.sum_empty, norm_zero]
    positivity
  · have hM1leN : M + 1 ≤ N := by omega
    rw [abelSummationIdentity a f M N hM1leN]
    have hfnonneg : ∀ (K : ℕ), M + 1 ≤ K → (0 : ℝ) ≤ f K := by
      intro K hK
      cases K with
      | zero => omega
      | succ r =>
        by_cases hr : M + 1 = r + 1
        · rw [← hr]; exact hfM
        · exact (hfmono r (by omega)).1
    -- Telescope the nonnegative differences f(k) - f(k + 1) over M < k ≤ N - 1.
    have htele_all : ∀ (K : ℕ), M + 1 ≤ K →
        Finset.sum (Finset.Ioc M (K - 1)) (fun (k : ℕ) => f k - f (k + 1)) =
          f (M + 1) - f K := by
      intro K hK
      induction K, hK using Nat.le_induction with
      | base =>
        have hsub : M + 1 - 1 = M := by omega
        rw [hsub, Finset.Ioc_self, Finset.sum_empty, sub_self]
      | succ r hr ihr =>
        have hsub : r + 1 - 1 = r := by omega
        rw [hsub]
        have hIoc_prev : Finset.Ioc M r = insert r (Finset.Ioc M (r - 1)) := by
          ext k
          simp only [Finset.mem_Ioc, Finset.mem_insert]
          omega
        have hnotmem_prev : r ∉ Finset.Ioc M (r - 1) := by
          simp only [Finset.mem_Ioc]
          omega
        rw [hIoc_prev, Finset.sum_insert hnotmem_prev, ihr]
        ring
    have htele := htele_all N hM1leN
    -- Apply the triangle inequality and bound each partial sum norm by Q.
    have htri1 := norm_add_le
      (Finset.sum (Finset.Icc (1 : ℕ) N) a * (f N : ℂ) -
        Finset.sum (Finset.Icc (1 : ℕ) M) a * (f (M + 1) : ℂ))
      (Finset.sum (Finset.Ioc M (N - 1))
        (fun (k : ℕ) => Finset.sum (Finset.Icc (1 : ℕ) k) a * (((f k - f (k + 1) : ℝ) : ℂ))))
    have htri2 := norm_sub_le
      (Finset.sum (Finset.Icc (1 : ℕ) N) a * (f N : ℂ))
      (Finset.sum (Finset.Icc (1 : ℕ) M) a * (f (M + 1) : ℂ))
    have htermN : norm (Finset.sum (Finset.Icc (1 : ℕ) N) a * (f N : ℂ)) ≤ Q * f N := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hfnonneg N hM1leN)]
      exact mul_le_mul_of_nonneg_right (hA N) (hfnonneg N hM1leN)
    have htermM : norm (Finset.sum (Finset.Icc (1 : ℕ) M) a * (f (M + 1) : ℂ)) ≤ Q * f (M + 1) := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hfM]
      exact mul_le_mul_of_nonneg_right (hA M) hfM
    have hsum_bd :
        norm (Finset.sum (Finset.Ioc M (N - 1))
            (fun (k : ℕ) => Finset.sum (Finset.Icc (1 : ℕ) k) a * (((f k - f (k + 1) : ℝ) : ℂ)))) ≤
          Q * (f (M + 1) - f N) := by
      have h1 := norm_sum_le (Finset.Ioc M (N - 1))
        (fun (k : ℕ) => Finset.sum (Finset.Icc (1 : ℕ) k) a * (((f k - f (k + 1) : ℝ) : ℂ)))
      have h2 :
          Finset.sum (Finset.Ioc M (N - 1))
              (fun (k : ℕ) => norm (Finset.sum (Finset.Icc (1 : ℕ) k) a * (((f k - f (k + 1) : ℝ) : ℂ)))) ≤
            Finset.sum (Finset.Ioc M (N - 1)) (fun (k : ℕ) => Q * (f k - f (k + 1))) := by
        apply Finset.sum_le_sum
        intro k hk
        have hkge : M + 1 ≤ k := by
          have hgt := (Finset.mem_Ioc.mp hk).1
          omega
        have hdiff_nn : (0 : ℝ) ≤ f k - f (k + 1) := by linarith [(hfmono k hkge).2]
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hdiff_nn]
        exact mul_le_mul_of_nonneg_right (hA k) hdiff_nn
      rw [← Finset.mul_sum, htele] at h2
      exact le_trans h1 h2
    linarith

/-- For any natural number X and any complex-valued function F on pairs of natural numbers, summing
F(d, n / d) over 1 ≤ n ≤ X and divisors d of n equals summing F(d, m) over 1 ≤ d ≤ X and 1 ≤ m ≤ ⌊X
/ d⌋. -/
theorem divisorHyperbolaSumComplex :
    ∀ (X : ℕ) (F : ℕ → ℕ → ℂ), Finset.sum (Finset.Icc (1 : ℕ) X) (fun (n : ℕ) =>
      Finset.sum (Nat.divisors n) (fun (d : ℕ) => F d (n / d))) =
      Finset.sum (Finset.Icc (1 : ℕ) X) (fun (d : ℕ) => Finset.sum (Finset.Icc (1 : ℕ) (X / d)) (fun
      (m : ℕ) => F d m)) := by
  intro X F
  -- Apply the real hyperbola reindexing identity separately to the real and imaginary parts.
  apply Complex.ext
  · simp only [Complex.re_sum]
    exact divisorHyperbolaSumReal X (fun (d : ℕ) (m : ℕ) => (F d m).re)
  · simp only [Complex.im_sum]
    exact divisorHyperbolaSumReal X (fun (d : ℕ) (m : ℕ) => (F d m).im)

/-- For every natural number X, log(X!) equals both ∑_{n=1}^X log n and the weighted von Mangoldt
sum ∑_{d=1}^X Λ(d) ⌊X / d⌋. -/
theorem logFactorialEqVonMangoldtSum :
    ∀ (X : ℕ), Real.log ((Nat.factorial X : ℕ) : ℝ) = Finset.sum (Finset.Icc (1 : ℕ) X) (fun (n : ℕ) =>
      Real.log (n : ℝ)) ∧ Finset.sum (Finset.Icc (1 : ℕ) X) (fun (n : ℕ) => Real.log (n : ℝ)) =
      Finset.sum (Finset.Icc (1 : ℕ) X) (fun (d : ℕ) => ArithmeticFunction.vonMangoldt d *
      ((X / d : ℕ) : ℝ)) := by
  intro X
  constructor
  · -- Prove log(X!) = ∑_{n=1}^X log n by induction on X.
    induction X with
    | zero =>
      simp [Nat.factorial, Real.log_one]
    | succ k ih =>
      rw [Nat.factorial_succ, Nat.cast_mul,
          Real.log_mul (by positivity) (by exact_mod_cast Nat.factorial_ne_zero k)]
      rw [Finset.sum_Icc_succ_top (by omega), ih, add_comm]
  · -- Expand log n via vonMangoldt_sum and apply divisor hyperbola reindexing.
    have hexpand :
        Finset.sum (Finset.Icc (1 : ℕ) X) (fun (n : ℕ) => Real.log (n : ℝ)) =
          Finset.sum (Finset.Icc (1 : ℕ) X) (fun (n : ℕ) =>
            Finset.sum (Nat.divisors n) (fun (d : ℕ) => ArithmeticFunction.vonMangoldt d)) := by
      apply Finset.sum_congr rfl
      intro n hn
      exact ArithmeticFunction.vonMangoldt_sum.symm
    rw [hexpand]
    have hreidx := divisorHyperbolaSumReal X (fun (d : ℕ) (m : ℕ) => ArithmeticFunction.vonMangoldt d)
    rw [hreidx]
    apply Finset.sum_congr rfl
    intro d hd
    rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_comm, Nat.add_sub_cancel (X / d) 1]

/-- For every positive integer X, the sum ∑_{n=1}^X log n lies between X log X - X and X log X. -/
theorem logIccSumBounds :
    ∀ (X : ℕ), (1 : ℕ) ≤ X → (X : ℝ) * Real.log (X : ℝ) - (X : ℝ) ≤
      Finset.sum (Finset.Icc (1 : ℕ) X) (fun (n : ℕ) => Real.log (n : ℝ)) ∧
      Finset.sum (Finset.Icc (1 : ℕ) X) (fun (n : ℕ) => Real.log (n : ℝ)) ≤
      (X : ℝ) * Real.log (X : ℝ) := by
  intro X hX
  constructor
  · -- Prove the lower bound X log X - X ≤ ∑_{n=1}^X log n by induction on X ≥ 1.
    induction X, hX using Nat.le_induction with
    | base =>
      simp [Real.log_one]
    | succ k hk ih =>
      rw [Finset.sum_Icc_succ_top (by omega)]
      have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
      have hratpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) / (k : ℝ) := by positivity
      have hlogstep : Real.log (((k + 1 : ℕ) : ℝ) / (k : ℝ)) ≤ (1 : ℝ) / (k : ℝ) := by
        have h1 := Real.log_le_sub_one_of_pos hratpos
        have hsub : ((k + 1 : ℕ) : ℝ) / (k : ℝ) - (1 : ℝ) = (1 : ℝ) / (k : ℝ) := by
          push_cast
          field_simp [ne_of_gt hkpos]
          ring
        linarith
      have hlogmul : (k : ℝ) * (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) ≤ (1 : ℝ) := by
        rw [← Real.log_div (by positivity) (ne_of_gt hkpos)]
        have hmul := mul_le_mul_of_nonneg_left hlogstep (le_of_lt hkpos)
        have hcancel : (k : ℝ) * ((1 : ℝ) / (k : ℝ)) = (1 : ℝ) := by
          field_simp [ne_of_gt hkpos]
        linarith
      push_cast at hlogmul ⊢
      linarith
  · -- Reduce the upper bound over Icc 1 X to the checked bound logRangeSumLe over range (X + 1).
    have heq :
        Finset.sum (Finset.Icc (1 : ℕ) X) (fun (n : ℕ) => Real.log (n : ℝ)) =
          Finset.sum (Finset.range (X + 1)) (fun (n : ℕ) => Real.log (n : ℝ)) := by
      rw [Finset.sum_range_succ']
      simp only [Nat.cast_zero, Real.log_zero, add_zero]
      apply Finset.sum_nbij (fun (n : ℕ) => n - 1)
      · intro n hn
        rcases Finset.mem_Icc.mp hn with ⟨h1, h2⟩
        exact Finset.mem_range.mpr (by omega)
      · intro n1 hn1 n2 hn2 heq'
        rcases Finset.mem_Icc.mp hn1 with ⟨h1, h1b⟩
        rcases Finset.mem_Icc.mp hn2 with ⟨h2, h2b⟩
        dsimp only at heq'
        omega
      · intro k hk
        have hklt : k < X := Finset.mem_range.mp hk
        use k + 1
        constructor
        · exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        · dsimp only
          omega
      · intro n hn
        rcases Finset.mem_Icc.mp hn with ⟨h1, h2⟩
        have hsub : n - 1 + 1 = n := by omega
        rw [hsub]
    rw [heq]
    exact logRangeSumLe X

/-- For every natural number X, the sum of Λ(n) / n over non-prime integers 1 ≤ n ≤ X (i.e., higher
prime powers p^k with k ≥ 2) is uniformly bounded above by 6. -/
theorem mertensHigherPrimePowersLe :
    ∀ (X : ℕ), Finset.sum (Finset.filter (fun (n : ℕ) =>
      ¬ Nat.Prime n) (Finset.Icc (1 : ℕ) X)) (fun (n : ℕ) =>
      ArithmeticFunction.vonMangoldt n / (n : ℝ)) ≤ (6 : ℝ) := by
  intro X
  -- Restrict to non-prime prime powers p^k with k ≥ 2.
  set S : Finset ℕ :=
    Finset.filter (fun (n : ℕ) => ¬ Nat.Prime n ∧ IsPrimePow n) (Finset.Icc (1 : ℕ) X)
  have hrestrict :
      Finset.sum (Finset.filter (fun (n : ℕ) => ¬ Nat.Prime n) (Finset.Icc (1 : ℕ) X))
          (fun (n : ℕ) => ArithmeticFunction.vonMangoldt n / (n : ℝ)) =
        Finset.sum S (fun (n : ℕ) => ArithmeticFunction.vonMangoldt n / (n : ℝ)) := by
    symm
    apply Finset.sum_subset
    · intro n hn
      rcases Finset.mem_filter.mp hn with ⟨hI, hnp, hpp⟩
      exact Finset.mem_filter.mpr ⟨hI, hnp⟩
    · intro n hn hnot
      rcases Finset.mem_filter.mp hn with ⟨hI, hnp⟩
      have hnpp : ¬ IsPrimePow n := by
        intro hpp
        exact hnot (Finset.mem_filter.mpr ⟨hI, hnp, hpp⟩)
      rw [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hnpp, zero_div]
  rw [hrestrict]
  -- Embed S injectively into (Icc 2 X) ×ˢ (Icc 2 X) via n ↦ (minFac n, factorization n (minFac n)).
  let f : ℕ → ℕ × ℕ := fun (n : ℕ) => (Nat.minFac n, Nat.factorization n (Nat.minFac n))
  have hmaps : ∀ (n : ℕ), n ∈ S →
      f n ∈ Finset.Icc (2 : ℕ) X ×ˢ Finset.Icc (2 : ℕ) X := by
    intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hI, hnp, hpp⟩
    rcases Finset.mem_Icc.mp hI with ⟨h1n, hnX⟩
    rcases primePowDecomp n hpp with ⟨hp, hk1, hpow⟩
    have hk2 : 2 ≤ Nat.factorization n (Nat.minFac n) := by
      by_contra hlt
      have hk_eq : Nat.factorization n (Nat.minFac n) = 1 := by omega
      rw [hk_eq, pow_one] at hpow
      rw [← hpow] at hnp
      exact hnp hp
    have hple : Nat.minFac n ≤ X := by
      have hle : Nat.minFac n ≤ (Nat.minFac n) ^ (Nat.factorization n (Nat.minFac n)) :=
        Nat.le_self_pow (by omega) (Nat.minFac n)
      omega
    have hkle : Nat.factorization n (Nat.minFac n) ≤ X := by
      have hlt : Nat.factorization n (Nat.minFac n) < 2 ^ (Nat.factorization n (Nat.minFac n)) :=
        Nat.lt_two_pow_self
      have hpowle :
          2 ^ (Nat.factorization n (Nat.minFac n)) ≤
            (Nat.minFac n) ^ (Nat.factorization n (Nat.minFac n)) :=
        Nat.pow_le_pow_left hp.two_le (Nat.factorization n (Nat.minFac n))
      omega
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hp.two_le, hple⟩,
      Finset.mem_Icc.mpr ⟨hk2, hkle⟩⟩
  have hinj : ∀ (n₁ : ℕ), n₁ ∈ S → ∀ (n₂ : ℕ), n₂ ∈ S → f n₁ = f n₂ → n₁ = n₂ := by
    intro n₁ hn₁ n₂ hn₂ heq
    have h1 := (primePowDecomp n₁ (Finset.mem_filter.mp hn₁).2.2).2.2
    have h2 := (primePowDecomp n₂ (Finset.mem_filter.mp hn₂).2.2).2.2
    have heq1 : Nat.minFac n₁ = Nat.minFac n₂ := congrArg Prod.fst heq
    have heq2 : Nat.factorization n₁ (Nat.minFac n₁) = Nat.factorization n₂ (Nat.minFac n₂) :=
      congrArg Prod.snd heq
    calc
      n₁ = (Nat.minFac n₁) ^ (Nat.factorization n₁ (Nat.minFac n₁)) := h1.symm
      _ = (Nat.minFac n₂) ^ (Nat.factorization n₂ (Nat.minFac n₂)) := by rw [heq2, heq1]
      _ = n₂ := h2
  have hsum_emb :
      Finset.sum S (fun (n : ℕ) => ArithmeticFunction.vonMangoldt n / (n : ℝ)) ≤
        Finset.sum (Finset.Icc (2 : ℕ) X ×ˢ Finset.Icc (2 : ℕ) X)
          (fun (pk : ℕ × ℕ) => Real.log (pk.1 : ℝ) / ((pk.1 : ℝ) ^ pk.2)) := by
    have hrew :
        Finset.sum S (fun (n : ℕ) => ArithmeticFunction.vonMangoldt n / (n : ℝ)) =
          Finset.sum (Finset.image f S)
            (fun (pk : ℕ × ℕ) => Real.log (pk.1 : ℝ) / ((pk.1 : ℝ) ^ pk.2)) := by
      rw [Finset.sum_image (fun (n₁ : ℕ) (hn₁ : n₁ ∈ S) (n₂ : ℕ) (hn₂ : n₂ ∈ S) (heq : f n₁ = f n₂) =>
        hinj n₁ hn₁ n₂ hn₂ heq)]
      apply Finset.sum_congr rfl
      intro n hn
      have hpp := (Finset.mem_filter.mp hn).2.2
      have hpow := (primePowDecomp n hpp).2.2
      rw [ArithmeticFunction.vonMangoldt_apply]
      simp only [hpp, ↓reduceIte, f]
      have hcast : ((Nat.minFac n : ℝ) ^ (Nat.factorization n (Nat.minFac n))) = (n : ℝ) := by
        exact_mod_cast hpow
      rw [hcast]
    rw [hrew]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro pk hpk
      rcases Finset.mem_image.mp hpk with ⟨n, hn, hfn⟩
      subst hfn
      exact hmaps n hn
    · intro pk hpk hnot
      exact div_nonneg (natLogNonneg pk.1) (by positivity)
  -- Bound the inner geometric sum and telescope against 6 * (1 / √(n - 1) - 1 / √n).
  have htele_bound :
      Finset.sum (Finset.Icc (2 : ℕ) X ×ˢ Finset.Icc (2 : ℕ) X)
          (fun (pk : ℕ × ℕ) => Real.log (pk.1 : ℝ) / ((pk.1 : ℝ) ^ pk.2)) ≤
        Finset.sum (Finset.Icc (2 : ℕ) X)
          (fun (n : ℕ) => (6 : ℝ) *
            ((1 : ℝ) / Real.sqrt (((n - 1 : ℕ) : ℝ)) - (1 : ℝ) / Real.sqrt (n : ℝ))) := by
    rw [Finset.sum_product]
    apply Finset.sum_le_sum
    intro n hn
    have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
    have hfactor :
        Finset.sum (Finset.Icc (2 : ℕ) X) (fun (k : ℕ) => Real.log (n : ℝ) / ((n : ℝ) ^ k)) =
          Real.log (n : ℝ) *
            Finset.sum (Finset.Icc (2 : ℕ) X) (fun (k : ℕ) => (1 : ℝ) / ((n : ℝ) ^ k)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      ring
    rw [hfactor]
    have hmul_step :
        Real.log (n : ℝ) *
            Finset.sum (Finset.Icc (2 : ℕ) X) (fun (k : ℕ) => (1 : ℝ) / ((n : ℝ) ^ k)) ≤
          Real.log (n : ℝ) / ((n : ℝ) * ((n : ℝ) - (1 : ℝ))) := by
      rw [div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left (invPowGeomSumLe n hn2 X).2 (natLogNonneg n)
    exact le_trans hmul_step (logDivMulPredLeSqrtDiff n hn2)
  have htele_le :
      Finset.sum (Finset.Icc (2 : ℕ) X)
        (fun (n : ℕ) => (6 : ℝ) *
          ((1 : ℝ) / Real.sqrt (((n - 1 : ℕ) : ℝ)) - (1 : ℝ) / Real.sqrt (n : ℝ))) ≤ (6 : ℝ) := by
    by_cases hX2 : 2 ≤ X
    · have htele_all : ∀ (M : ℕ), 2 ≤ M →
          Finset.sum (Finset.Icc (2 : ℕ) M)
            (fun (n : ℕ) => (6 : ℝ) *
              ((1 : ℝ) / Real.sqrt (((n - 1 : ℕ) : ℝ)) - (1 : ℝ) / Real.sqrt (n : ℝ))) =
            (6 : ℝ) * ((1 : ℝ) - (1 : ℝ) / Real.sqrt (M : ℝ)) := by
        intro M hM
        induction M, hM using Nat.le_induction with
        | base =>
          simp [Real.sqrt_one]
        | succ r hr ihr =>
          rw [Finset.sum_Icc_succ_top (by omega), ihr]
          have hsub : r + 1 - 1 = r := by omega
          rw [hsub]
          ring
      rw [htele_all X hX2]
      have hnn : (0 : ℝ) ≤ (1 : ℝ) / Real.sqrt (X : ℝ) := by positivity
      linarith
    · simp only [Finset.Icc_eq_empty hX2, Finset.sum_empty]
      norm_num
  exact le_trans hsum_emb (le_trans htele_bound htele_le)

/-- For every positive integer q and every natural number X, the sum of Λ(n) / n over 1 ≤ n ≤ X not
coprime to q is at most log q. -/
theorem vonMangoldtNonCoprimeSumLe :
    ∀ (q : ℕ), (1 : ℕ) ≤ q → ∀ (X : ℕ), Finset.sum (Finset.filter (fun (n : ℕ) =>
      ¬ Nat.Coprime n q) (Finset.Icc (1 : ℕ) X)) (fun (n : ℕ) =>
      ArithmeticFunction.vonMangoldt n / (n : ℝ)) ≤ Real.log (q : ℝ) := by
  intro q hq X
  -- Restrict to prime powers not coprime to q, since Λ vanishes elsewhere.
  set S : Finset ℕ :=
    Finset.filter (fun (n : ℕ) => ¬ Nat.Coprime n q ∧ IsPrimePow n) (Finset.Icc (1 : ℕ) X)
  have hrestrict :
      Finset.sum (Finset.filter (fun (n : ℕ) => ¬ Nat.Coprime n q) (Finset.Icc (1 : ℕ) X))
          (fun (n : ℕ) => ArithmeticFunction.vonMangoldt n / (n : ℝ)) =
        Finset.sum S (fun (n : ℕ) => ArithmeticFunction.vonMangoldt n / (n : ℝ)) := by
    symm
    apply Finset.sum_subset
    · intro n hn
      rcases Finset.mem_filter.mp hn with ⟨hI, hnc, hpp⟩
      exact Finset.mem_filter.mpr ⟨hI, hnc⟩
    · intro n hn hnot
      rcases Finset.mem_filter.mp hn with ⟨hI, hnc⟩
      have hnp : ¬ IsPrimePow n := by
        intro hp
        exact hnot (Finset.mem_filter.mpr ⟨hI, hnc, hp⟩)
      rw [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hnp, zero_div]
  rw [hrestrict]
  -- Embed S injectively into q.primeFactors ×ˢ Icc 1 X via n ↦ (minFac n, factorization n (minFac n)).
  let f : ℕ → ℕ × ℕ := fun (n : ℕ) => (Nat.minFac n, Nat.factorization n (Nat.minFac n))
  have hmaps : ∀ (n : ℕ), n ∈ S →
      f n ∈ q.primeFactors ×ˢ Finset.Icc (1 : ℕ) X := by
    intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hI, hnc, hpp⟩
    rcases Finset.mem_Icc.mp hI with ⟨h1n, hnX⟩
    rcases primePowDecomp n hpp with ⟨hp, hk1, hpow⟩
    have hpdvd : Nat.minFac n ∣ q := by
      have hnotcop : ¬ Nat.Coprime ((Nat.minFac n) ^ (Nat.factorization n (Nat.minFac n))) q := by
        rwa [hpow]
      have hnotcop_p : ¬ Nat.Coprime (Nat.minFac n) q := fun (h : Nat.Coprime (Nat.minFac n) q) =>
        hnotcop (h.pow_left (Nat.factorization n (Nat.minFac n)))
      by_contra hndvd
      exact hnotcop_p (hp.coprime_iff_not_dvd.mpr hndvd)
    have hkle : Nat.factorization n (Nat.minFac n) ≤ X := by
      have hlt : Nat.factorization n (Nat.minFac n) < 2 ^ (Nat.factorization n (Nat.minFac n)) :=
        Nat.lt_two_pow_self
      have hpowle :
          2 ^ (Nat.factorization n (Nat.minFac n)) ≤
            (Nat.minFac n) ^ (Nat.factorization n (Nat.minFac n)) :=
        Nat.pow_le_pow_left hp.two_le (Nat.factorization n (Nat.minFac n))
      omega
    exact Finset.mem_product.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp, hpdvd, by omega⟩,
      Finset.mem_Icc.mpr ⟨hk1, hkle⟩⟩
  have hinj : ∀ (n₁ : ℕ), n₁ ∈ S → ∀ (n₂ : ℕ), n₂ ∈ S → f n₁ = f n₂ → n₁ = n₂ := by
    intro n₁ hn₁ n₂ hn₂ heq
    have h1 := (primePowDecomp n₁ (Finset.mem_filter.mp hn₁).2.2).2.2
    have h2 := (primePowDecomp n₂ (Finset.mem_filter.mp hn₂).2.2).2.2
    have heq1 : Nat.minFac n₁ = Nat.minFac n₂ := congrArg Prod.fst heq
    have heq2 : Nat.factorization n₁ (Nat.minFac n₁) = Nat.factorization n₂ (Nat.minFac n₂) :=
      congrArg Prod.snd heq
    calc
      n₁ = (Nat.minFac n₁) ^ (Nat.factorization n₁ (Nat.minFac n₁)) := h1.symm
      _ = (Nat.minFac n₂) ^ (Nat.factorization n₂ (Nat.minFac n₂)) := by rw [heq2, heq1]
      _ = n₂ := h2
  have hsum_emb :
      Finset.sum S (fun (n : ℕ) => ArithmeticFunction.vonMangoldt n / (n : ℝ)) ≤
        Finset.sum (q.primeFactors ×ˢ Finset.Icc (1 : ℕ) X)
          (fun (pk : ℕ × ℕ) => Real.log (pk.1 : ℝ) / ((pk.1 : ℝ) ^ pk.2)) := by
    have hrew :
        Finset.sum S (fun (n : ℕ) => ArithmeticFunction.vonMangoldt n / (n : ℝ)) =
          Finset.sum (Finset.image f S)
            (fun (pk : ℕ × ℕ) => Real.log (pk.1 : ℝ) / ((pk.1 : ℝ) ^ pk.2)) := by
      rw [Finset.sum_image (fun (n₁ : ℕ) (hn₁ : n₁ ∈ S) (n₂ : ℕ) (hn₂ : n₂ ∈ S) (heq : f n₁ = f n₂) =>
        hinj n₁ hn₁ n₂ hn₂ heq)]
      apply Finset.sum_congr rfl
      intro n hn
      have hpp := (Finset.mem_filter.mp hn).2.2
      have hpow := (primePowDecomp n hpp).2.2
      rw [ArithmeticFunction.vonMangoldt_apply]
      simp only [hpp, ↓reduceIte, f]
      have hcast : ((Nat.minFac n : ℝ) ^ (Nat.factorization n (Nat.minFac n))) = (n : ℝ) := by
        exact_mod_cast hpow
      rw [hcast]
    rw [hrew]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro pk hpk
      rcases Finset.mem_image.mp hpk with ⟨n, hn, hfn⟩
      subst hfn
      exact hmaps n hn
    · intro pk hpk hnot
      exact div_nonneg (natLogNonneg pk.1) (by positivity)
  -- Bound the geometric sum ∑_{k=1}^X p^(-k) ≤ 1 for each prime factor p of q.
  have hgeom :
      Finset.sum (q.primeFactors ×ˢ Finset.Icc (1 : ℕ) X)
          (fun (pk : ℕ × ℕ) => Real.log (pk.1 : ℝ) / ((pk.1 : ℝ) ^ pk.2)) ≤
        Finset.sum q.primeFactors (fun (p : ℕ) => Real.log (p : ℝ)) := by
    rw [Finset.sum_product]
    apply Finset.sum_le_sum
    intro p hp
    have hp_prime : Nat.Prime p := (Nat.mem_primeFactors.mp hp).1
    have hp2r : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.two_le
    have hfactor :
        Finset.sum (Finset.Icc (1 : ℕ) X) (fun (k : ℕ) => Real.log (p : ℝ) / ((p : ℝ) ^ k)) =
          Real.log (p : ℝ) *
            Finset.sum (Finset.Icc (1 : ℕ) X) (fun (k : ℕ) => (1 : ℝ) / ((p : ℝ) ^ k)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      ring
    rw [hfactor]
    have hgeom_p : Finset.sum (Finset.Icc (1 : ℕ) X) (fun (k : ℕ) => (1 : ℝ) / ((p : ℝ) ^ k)) ≤ (1 : ℝ) := by
      have h1 := (invPowGeomSumLe p hp_prime.two_le X).1
      have h2 : (1 : ℝ) / ((p : ℝ) - (1 : ℝ)) ≤ (1 : ℝ) := by
        rw [div_le_one (by linarith)]
        linarith
      exact le_trans h1 h2
    have hlogp : (0 : ℝ) ≤ Real.log (p : ℝ) := natLogNonneg p
    nlinarith
  -- Bound ∑_{p ∈ q.primeFactors} log p ≤ log q using ∏ p ∣ q.
  have hprod_le : Finset.sum q.primeFactors (fun (p : ℕ) => Real.log (p : ℝ)) ≤ Real.log (q : ℝ) := by
    have hlogprod :
        Finset.sum q.primeFactors (fun (p : ℕ) => Real.log (p : ℝ)) =
          Real.log (Finset.prod q.primeFactors (fun (p : ℕ) => (p : ℝ))) := by
      symm
      apply Real.log_prod
      intro p hp
      exact_mod_cast (Nat.mem_primeFactors.mp hp).1.ne_zero
    rw [hlogprod]
    have hnat_le : Finset.prod q.primeFactors (fun (p : ℕ) => p) ≤ q :=
      Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd q)
    have hprod_pos : (0 : ℝ) < Finset.prod q.primeFactors (fun (p : ℕ) => (p : ℝ)) := by
      apply Finset.prod_pos
      intro p hp
      exact_mod_cast (Nat.mem_primeFactors.mp hp).1.pos
    have hle_r : Finset.prod q.primeFactors (fun (p : ℕ) => (p : ℝ)) ≤ (q : ℝ) := by
      rw [← Nat.cast_prod]
      exact_mod_cast hnat_le
    exact Real.log_le_log hprod_pos hle_r
  exact le_trans hsum_emb (le_trans hgeom hprod_le)

/-- For natural numbers a ≤ b, the Chebyshev increment ψ(a + b) - ψ(b) is at most log C(a + b, a). -/
theorem chebyshevPsiSubLeLogChoose :
    ∀ (a : ℕ) (b : ℕ), a ≤ b → chebyshevPsi (a + b) - chebyshevPsi b ≤
      Real.log ((Nat.choose (a + b) a : ℕ) : ℝ) := by
  intro a b hab
  -- Express log C(a + b, a) = log((a + b)!) - log(a!) - log(b!) as a weighted von Mangoldt sum.
  have hbinom := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right a b)
  have hsubab : a + b - a = b := by omega
  rw [hsubab] at hbinom
  have hlogbinom :
      Real.log ((Nat.choose (a + b) a : ℕ) : ℝ) =
        Real.log ((Nat.factorial (a + b) : ℕ) : ℝ) -
          Real.log ((Nat.factorial a : ℕ) : ℝ) -
          Real.log ((Nat.factorial b : ℕ) : ℝ) := by
    have hchpos : (0 : ℝ) < ((Nat.choose (a + b) a : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_pos (Nat.le_add_right a b)
    have hafpos : (0 : ℝ) < ((Nat.factorial a : ℕ) : ℝ) := by
      exact_mod_cast Nat.factorial_pos a
    have hbfpos : (0 : ℝ) < ((Nat.factorial b : ℕ) : ℝ) := by
      exact_mod_cast Nat.factorial_pos b
    have hcast :
        (((Nat.choose (a + b) a : ℕ) : ℝ) * ((Nat.factorial a : ℕ) : ℝ)) *
            ((Nat.factorial b : ℕ) : ℝ) =
          ((Nat.factorial (a + b) : ℕ) : ℝ) := by
      exact_mod_cast hbinom
    rw [← hcast, Real.log_mul (by positivity) (ne_of_gt hbfpos),
        Real.log_mul (ne_of_gt hchpos) (ne_of_gt hafpos)]
    ring
  -- Extend the sums for log(a!) and log(b!) to Finset.Icc 1 (a + b).
  have hlog_ext : ∀ (m : ℕ), m ≤ a + b →
      Real.log ((Nat.factorial m : ℕ) : ℝ) =
        Finset.sum (Finset.Icc (1 : ℕ) (a + b))
          (fun (d : ℕ) => ArithmeticFunction.vonMangoldt d * ((m / d : ℕ) : ℝ)) := by
    intro m hm
    rw [(logFactorialEqVonMangoldtSum m).1, (logFactorialEqVonMangoldtSum m).2]
    apply Finset.sum_subset
    · intro d hd
      rcases Finset.mem_Icc.mp hd with ⟨h1, h2⟩
      exact Finset.mem_Icc.mpr ⟨h1, le_trans h2 hm⟩
    · intro d hd hnot
      rcases Finset.mem_Icc.mp hd with ⟨h1, h2⟩
      have hgt : m < d := by
        by_contra hle
        exact hnot (Finset.mem_Icc.mpr ⟨h1, by omega⟩)
      rw [Nat.div_eq_of_lt hgt]
      simp
  rw [hlogbinom,
      (logFactorialEqVonMangoldtSum (a + b)).1,
      (logFactorialEqVonMangoldtSum (a + b)).2,
      hlog_ext a (Nat.le_add_right a b),
      hlog_ext b (Nat.le_add_left b a)]
  have hcombine :
      Finset.sum (Finset.Icc (1 : ℕ) (a + b))
          (fun (d : ℕ) => ArithmeticFunction.vonMangoldt d * (((a + b) / d : ℕ) : ℝ)) -
        Finset.sum (Finset.Icc (1 : ℕ) (a + b))
          (fun (d : ℕ) => ArithmeticFunction.vonMangoldt d * ((a / d : ℕ) : ℝ)) -
        Finset.sum (Finset.Icc (1 : ℕ) (a + b))
          (fun (d : ℕ) => ArithmeticFunction.vonMangoldt d * ((b / d : ℕ) : ℝ)) =
        Finset.sum (Finset.Icc (1 : ℕ) (a + b))
          (fun (d : ℕ) => ArithmeticFunction.vonMangoldt d *
            ((((a + b) / d : ℕ) : ℝ) - ((a / d : ℕ) : ℝ) - ((b / d : ℕ) : ℝ))) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro d hd
    ring
  rw [hcombine]
  -- Rewrite ψ(a + b) - ψ(b) as the sum of Λ(d) over Ioc b (a + b) and compare termwise.
  have hpsi_diff :
      chebyshevPsi (a + b) - chebyshevPsi b =
        Finset.sum (Finset.Ioc b (a + b)) (fun (d : ℕ) => ArithmeticFunction.vonMangoldt d) := by
    unfold chebyshevPsi
    have hsplit : Finset.Icc (1 : ℕ) (a + b) = Finset.Icc (1 : ℕ) b ∪ Finset.Ioc b (a + b) := by
      ext d
      simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]
      omega
    have hdisj : Disjoint (Finset.Icc (1 : ℕ) b) (Finset.Ioc b (a + b)) := by
      rw [Finset.disjoint_left]
      intro d hd1 hd2
      rcases Finset.mem_Icc.mp hd1 with ⟨h1a, hle⟩
      rcases Finset.mem_Ioc.mp hd2 with ⟨hlt, h2b⟩
      omega
    rw [hsplit, Finset.sum_union hdisj]
    ring
  rw [hpsi_diff]
  have hsub : Finset.Ioc b (a + b) ⊆ Finset.Icc (1 : ℕ) (a + b) := by
    intro d hd
    rcases Finset.mem_Ioc.mp hd with ⟨h1, h2⟩
    exact Finset.mem_Icc.mpr ⟨by omega, h2⟩
  have hstep1 :
      Finset.sum (Finset.Ioc b (a + b)) (fun (d : ℕ) => ArithmeticFunction.vonMangoldt d) ≤
        Finset.sum (Finset.Ioc b (a + b))
          (fun (d : ℕ) => ArithmeticFunction.vonMangoldt d *
            ((((a + b) / d : ℕ) : ℝ) - ((a / d : ℕ) : ℝ) - ((b / d : ℕ) : ℝ))) := by
    apply Finset.sum_le_sum
    intro d hd
    rcases Finset.mem_Ioc.mp hd with ⟨hbd, hdab⟩
    have had : a < d := by omega
    rw [Nat.div_eq_of_lt had, Nat.div_eq_of_lt hbd]
    have hqge1 : (1 : ℕ) ≤ (a + b) / d := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    have hqge1r : (1 : ℝ) ≤ (((a + b) / d : ℕ) : ℝ) := by exact_mod_cast hqge1
    have hnonneg : (0 : ℝ) ≤ ArithmeticFunction.vonMangoldt d := ArithmeticFunction.vonMangoldt_nonneg
    nlinarith
  have hstep2 :
      Finset.sum (Finset.Ioc b (a + b))
          (fun (d : ℕ) => ArithmeticFunction.vonMangoldt d *
            ((((a + b) / d : ℕ) : ℝ) - ((a / d : ℕ) : ℝ) - ((b / d : ℕ) : ℝ))) ≤
        Finset.sum (Finset.Icc (1 : ℕ) (a + b))
          (fun (d : ℕ) => ArithmeticFunction.vonMangoldt d *
            ((((a + b) / d : ℕ) : ℝ) - ((a / d : ℕ) : ℝ) - ((b / d : ℕ) : ℝ))) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg hsub
    intro d hd hnot
    rcases Finset.mem_Icc.mp hd with ⟨h1d, hdab⟩
    have hfloor : a / d + b / d ≤ (a + b) / d := by
      have hmul : d * (a / d + b / d) ≤ a + b := by
        calc
          d * (a / d + b / d) = d * (a / d) + d * (b / d) := Nat.mul_add d (a / d) (b / d)
          _ ≤ a + b := Nat.add_le_add (Nat.mul_div_le a d) (Nat.mul_div_le b d)
      exact (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; exact hmul)
    have hfloorr : ((a / d : ℕ) : ℝ) + ((b / d : ℕ) : ℝ) ≤ (((a + b) / d : ℕ) : ℝ) := by
      exact_mod_cast hfloor
    exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (by linarith)
  exact le_trans hstep1 hstep2

/-- Chebyshev's upper bound: for every natural number X, the sum ψ(X) of the von Mangoldt function
up to X is at most (2 log 2) X. -/
theorem chebyshevPsiUpperBound :
    ∀ (X : ℕ), chebyshevPsi X ≤ ((2 : ℝ) * Real.log (2 : ℝ)) * (X : ℝ) := by
  intro X
  -- Strong induction on X using central binomial bounds C(2m, m) ≤ 4^m and C(2m + 1, m) ≤ 4^m.
  induction X using Nat.strong_induction_on with
  | ind X ih =>
    have hlog2pos : (0 : ℝ) ≤ Real.log (2 : ℝ) := by simpa using natLogNonneg 2
    by_cases hX0 : X = 0
    · subst hX0
      simp [chebyshevPsi]
    · by_cases hX1 : X = 1
      · subst hX1
        simp only [chebyshevPsi, Finset.Icc_self, Finset.sum_singleton,
          ArithmeticFunction.vonMangoldt_apply_one, Nat.cast_one, mul_one]
        linarith
      · -- Split by parity into X = 2 * m or X = 2 * m + 1 with m ≥ 1.
        rcases Nat.even_or_odd X with ⟨m, hm⟩ | ⟨m, hm⟩
        · have hm2 : X = 2 * m := by omega
          have hmpos : 1 ≤ m := by omega
          have hchoose : Nat.choose (2 * m) m ≤ (4 : ℕ) ^ m := by
            have hmem : m ∈ Finset.range (2 * m + 1) := Finset.mem_range.mpr (by omega)
            have hle := Finset.single_le_sum (f := fun (k : ℕ) => Nat.choose (2 * m) k)
              (fun (k : ℕ) (hk : k ∈ Finset.range (2 * m + 1)) => Nat.zero_le (Nat.choose (2 * m) k)) hmem
            rw [Nat.sum_range_choose] at hle
            have hpow : (2 : ℕ) ^ (2 * m) = (4 : ℕ) ^ m := by
              rw [pow_mul]
              norm_num
            omega
          have hdiff := chebyshevPsiSubLeLogChoose m m (le_refl m)
          have hmadd : m + m = 2 * m := by omega
          rw [hmadd] at hdiff
          have hlogch : Real.log ((Nat.choose (2 * m) m : ℕ) : ℝ) ≤
              ((2 : ℝ) * Real.log (2 : ℝ)) * (m : ℝ) := by
            have hchpos : (0 : ℝ) < ((Nat.choose (2 * m) m : ℕ) : ℝ) := by
              exact_mod_cast Nat.choose_pos (by omega : m ≤ 2 * m)
            have hle_r : ((Nat.choose (2 * m) m : ℕ) : ℝ) ≤ ((4 : ℝ) ^ m) := by
              exact_mod_cast hchoose
            have hlog4 : Real.log ((4 : ℝ) ^ m) = ((2 : ℝ) * Real.log (2 : ℝ)) * (m : ℝ) := by
              rw [Real.log_pow]
              have h4eq : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
              rw [h4eq, Real.log_pow]
              push_cast
              ring
            exact le_trans (Real.log_le_log hchpos hle_r) (le_of_eq hlog4)
          have hih := ih m (by omega)
          rw [hm2]
          push_cast
          linarith
        · have hmpos : 1 ≤ m := by omega
          have hchoose : Nat.choose (2 * m + 1) m ≤ (4 : ℕ) ^ m := by
            have hsymm : Nat.choose (2 * m + 1) (m + 1) = Nat.choose (2 * m + 1) m := by
              have h := Nat.choose_symm (by omega : m ≤ 2 * m + 1)
              have hsub : 2 * m + 1 - m = m + 1 := by omega
              rw [hsub] at h
              exact h
            have hpair_sub : ({m, m + 1} : Finset ℕ) ⊆ Finset.range (2 * m + 2) := by
              intro k hk
              simp only [Finset.mem_insert, Finset.mem_singleton] at hk
              exact Finset.mem_range.mpr (by omega)
            have hsum_le := Finset.sum_le_sum_of_subset_of_nonneg
              (f := fun (k : ℕ) => Nat.choose (2 * m + 1) k) hpair_sub
              (fun (k : ℕ) (hk : k ∈ Finset.range (2 * m + 2)) (hnot : k ∉ ({m, m + 1} : Finset ℕ)) =>
                Nat.zero_le (Nat.choose (2 * m + 1) k))
            rw [Nat.sum_range_choose, Finset.sum_pair (by omega : m ≠ m + 1), hsymm] at hsum_le
            have hpow : (2 : ℕ) ^ (2 * m + 1) = 2 * (4 : ℕ) ^ m := by
              rw [pow_succ, pow_mul]
              norm_num
              ring
            omega
          have hdiff := chebyshevPsiSubLeLogChoose m (m + 1) (by omega)
          have hmadd : m + (m + 1) = 2 * m + 1 := by omega
          rw [hmadd] at hdiff
          have hlogch : Real.log ((Nat.choose (2 * m + 1) m : ℕ) : ℝ) ≤
              ((2 : ℝ) * Real.log (2 : ℝ)) * (m : ℝ) := by
            have hchpos : (0 : ℝ) < ((Nat.choose (2 * m + 1) m : ℕ) : ℝ) := by
              exact_mod_cast Nat.choose_pos (by omega : m ≤ 2 * m + 1)
            have hle_r : ((Nat.choose (2 * m + 1) m : ℕ) : ℝ) ≤ ((4 : ℝ) ^ m) := by
              exact_mod_cast hchoose
            have hlog4 : Real.log ((4 : ℝ) ^ m) = ((2 : ℝ) * Real.log (2 : ℝ)) * (m : ℝ) := by
              rw [Real.log_pow]
              have h4eq : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
              rw [h4eq, Real.log_pow]
              push_cast
              ring
            exact le_trans (Real.log_le_log hchpos hle_r) (le_of_eq hlog4)
          have hih := ih (m + 1) (by omega)
          rw [hm]
          push_cast at hih ⊢
          linarith

/-- Mertens' First Theorem for the von Mangoldt function: for every integer X ≥ 1, |∑_{d=1}^X Λ(d) /
d - log X| ≤ 2. -/
theorem mertensFirstUnrestricted :
    ∀ (X : ℕ), (1 : ℕ) ≤ X → abs (Finset.sum (Finset.Icc (1 : ℕ) X) (fun (d : ℕ) =>
      ArithmeticFunction.vonMangoldt d / (d : ℝ)) - Real.log (X : ℝ)) ≤ (2 : ℝ) := by
  intro X hX
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX
  -- Express X * ∑ Λ(d) / d - ∑ log n as ∑ Λ(d) * (X / d - ⌊X / d⌋) and bound it in [0, ψ(X)].
  have hdiff_eq :
      (X : ℝ) * Finset.sum (Finset.Icc (1 : ℕ) X)
          (fun (d : ℕ) => ArithmeticFunction.vonMangoldt d / (d : ℝ)) -
        Finset.sum (Finset.Icc (1 : ℕ) X) (fun (n : ℕ) => Real.log (n : ℝ)) =
        Finset.sum (Finset.Icc (1 : ℕ) X)
          (fun (d : ℕ) => ArithmeticFunction.vonMangoldt d *
            ((X : ℝ) / (d : ℝ) - ((X / d : ℕ) : ℝ))) := by
    rw [(logFactorialEqVonMangoldtSum X).2, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro d hd
    ring
  have hlow : (0 : ℝ) ≤
      Finset.sum (Finset.Icc (1 : ℕ) X)
        (fun (d : ℕ) => ArithmeticFunction.vonMangoldt d *
          ((X : ℝ) / (d : ℝ) - ((X / d : ℕ) : ℝ))) := by
    apply Finset.sum_nonneg
    intro d hd
    have h1d : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast h1d
    have hfrac : ((X / d : ℕ) : ℝ) ≤ (X : ℝ) / (d : ℝ) := by
      rw [le_div_iff₀ hdpos]
      exact_mod_cast Nat.div_mul_le_self X d
    exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (by linarith)
  have hhigh :
      Finset.sum (Finset.Icc (1 : ℕ) X)
        (fun (d : ℕ) => ArithmeticFunction.vonMangoldt d *
          ((X : ℝ) / (d : ℝ) - ((X / d : ℕ) : ℝ))) ≤ chebyshevPsi X := by
    unfold chebyshevPsi
    apply Finset.sum_le_sum
    intro d hd
    have h1d : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast h1d
    have hlt : X < d * (X / d + 1) := by
      have hdiv := Nat.div_add_mod X d
      have hmod := Nat.mod_lt X (by omega : 0 < d)
      nlinarith
    have hfrac : (X : ℝ) / (d : ℝ) - ((X / d : ℕ) : ℝ) ≤ (1 : ℝ) := by
      have hle : (X : ℝ) ≤ (d : ℝ) * (((X / d : ℕ) : ℝ) + (1 : ℝ)) := by
        exact_mod_cast le_of_lt hlt
      have hdiv_le : (X : ℝ) / (d : ℝ) ≤ ((X / d : ℕ) : ℝ) + (1 : ℝ) := by
        rw [div_le_iff₀ hdpos]
        linarith
      linarith
    have hnonneg : (0 : ℝ) ≤ ArithmeticFunction.vonMangoldt d := ArithmeticFunction.vonMangoldt_nonneg
    nlinarith
  -- Combine with logIccSumBounds and chebyshevPsiUpperBound, then divide by X.
  have hlog := logIccSumBounds X hX
  have hpsi := chebyshevPsiUpperBound X
  have hlog2le : Real.log (2 : ℝ) ≤ (1 : ℝ) := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < (2 : ℝ))
    linarith
  have hscaled_lo :
      -(2 : ℝ) * (X : ℝ) ≤
        (X : ℝ) * (Finset.sum (Finset.Icc (1 : ℕ) X)
          (fun (d : ℕ) => ArithmeticFunction.vonMangoldt d / (d : ℝ)) - Real.log (X : ℝ)) := by
    linarith
  have hscaled_hi :
      (X : ℝ) * (Finset.sum (Finset.Icc (1 : ℕ) X)
          (fun (d : ℕ) => ArithmeticFunction.vonMangoldt d / (d : ℝ)) - Real.log (X : ℝ)) ≤
        (2 : ℝ) * (X : ℝ) := by
    nlinarith
  rw [abs_le]
  constructor
  · nlinarith
  · nlinarith

end Erdos66

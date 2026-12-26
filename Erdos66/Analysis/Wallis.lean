module

public import Mathlib

/-! # Central binomial coefficients: convolution, Wallis bounds and tails -/

@[expose] public section

namespace Erdos66

/-- Twice the index-weighted self-convolution of central binomial coefficients up to n + 1 equals (n
+ 1) times the unweighted self-convolution. -/
theorem centralBinomIndexSum :
    ∀ (n : ℕ), 2 * Finset.sum (Finset.range (n + 2)) (fun (k : ℕ) =>
      k * Nat.choose (2 * k) k * Nat.choose (2 * (n + 1 - k)) (n + 1 - k)) =
      (n + 1) * Finset.sum (Finset.range (n + 2)) (fun (k : ℕ) =>
      Nat.choose (2 * k) k * Nat.choose (2 * (n + 1 - k)) (n + 1 - k)) := by
  intro n
  -- Reindex the sum via the reflection k ↦ n + 1 - k.
  have h_refl :
      Finset.sum (Finset.range (n + 2))
        (fun (k : ℕ) => k * Nat.choose (2 * k) k * Nat.choose (2 * (n + 1 - k)) (n + 1 - k)) =
      Finset.sum (Finset.range (n + 2))
        (fun (k : ℕ) =>
          (n + 1 - k) * Nat.choose (2 * k) k * Nat.choose (2 * (n + 1 - k)) (n + 1 - k)) := by
    rw [← Finset.sum_range_reflect
      (fun (k : ℕ) => k * Nat.choose (2 * k) k * Nat.choose (2 * (n + 1 - k)) (n + 1 - k))
      (n + 2)]
    apply Finset.sum_congr rfl
    intro k hk
    have hk_le : k ≤ n + 1 := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    have hsub : n + 1 - (n + 1 - k) = k := Nat.sub_sub_self hk_le
    have hsub2 : n + 2 - 1 - k = n + 1 - k := by omega
    rw [hsub2, hsub]
    ring
  -- Add the original sum and its reflection termwise.
  rw [two_mul]
  conv_rhs => rw [Finset.mul_sum]
  conv_lhs => arg 2; rw [h_refl]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k hk
  have hk_le : k ≤ n + 1 := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  have hadd : k + (n + 1 - k) = n + 1 := Nat.add_sub_of_le hk_le
  calc
    k * Nat.choose (2 * k) k * Nat.choose (2 * (n + 1 - k)) (n + 1 - k) +
        (n + 1 - k) * Nat.choose (2 * k) k * Nat.choose (2 * (n + 1 - k)) (n + 1 - k)
      = (k + (n + 1 - k)) *
          (Nat.choose (2 * k) k * Nat.choose (2 * (n + 1 - k)) (n + 1 - k)) := by ring
    _ = (n + 1) * (Nat.choose (2 * k) k * Nat.choose (2 * (n + 1 - k)) (n + 1 - k)) := by
        rw [hadd]

/-- Weighting the central-binomial self-convolution up to n by (2j + 1) yields (n + 1) times the
unweighted self-convolution. -/
theorem centralBinomOddWeightSum :
    ∀ (n : ℕ), Finset.sum (Finset.range (n + 1)) (fun (j : ℕ) =>
      (2 * j + 1) * Nat.choose (2 * j) j * Nat.choose (2 * (n - j)) (n - j)) =
      (n + 1) * Finset.sum (Finset.range (n + 1)) (fun (j : ℕ) =>
      Nat.choose (2 * j) j * Nat.choose (2 * (n - j)) (n - j)) := by
  intro n
  -- Reindex the sum via the reflection j ↦ n - j.
  have h_refl :
      Finset.sum (Finset.range (n + 1))
        (fun (j : ℕ) => (2 * j + 1) * Nat.choose (2 * j) j * Nat.choose (2 * (n - j)) (n - j)) =
      Finset.sum (Finset.range (n + 1))
        (fun (j : ℕ) =>
          (2 * (n - j) + 1) * Nat.choose (2 * j) j * Nat.choose (2 * (n - j)) (n - j)) := by
    rw [← Finset.sum_range_reflect
      (fun (j : ℕ) => (2 * j + 1) * Nat.choose (2 * j) j * Nat.choose (2 * (n - j)) (n - j))
      (n + 1)]
    apply Finset.sum_congr rfl
    intro j hj
    have hj_le : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    have hsub : n - (n - j) = j := Nat.sub_sub_self hj_le
    have hsub2 : n + 1 - 1 - j = n - j := by omega
    rw [hsub2, hsub]
    ring
  -- Add the original sum and its reflection, then cancel the factor 2.
  have h_double :
      2 * Finset.sum (Finset.range (n + 1))
        (fun (j : ℕ) => (2 * j + 1) * Nat.choose (2 * j) j * Nat.choose (2 * (n - j)) (n - j)) =
      2 * ((n + 1) * Finset.sum (Finset.range (n + 1))
        (fun (j : ℕ) => Nat.choose (2 * j) j * Nat.choose (2 * (n - j)) (n - j))) := by
    rw [two_mul, ← mul_assoc]
    conv_rhs => rw [Finset.mul_sum]
    conv_lhs => arg 2; rw [h_refl]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    have hj_le : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    have hadd : (2 * j + 1) + (2 * (n - j) + 1) = 2 * (n + 1) := by omega
    calc
      (2 * j + 1) * Nat.choose (2 * j) j * Nat.choose (2 * (n - j)) (n - j) +
          (2 * (n - j) + 1) * Nat.choose (2 * j) j * Nat.choose (2 * (n - j)) (n - j)
        = ((2 * j + 1) + (2 * (n - j) + 1)) *
            (Nat.choose (2 * j) j * Nat.choose (2 * (n - j)) (n - j)) := by ring
      _ = 2 * (n + 1) * (Nat.choose (2 * j) j * Nat.choose (2 * (n - j)) (n - j)) := by
          rw [hadd]
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) h_double

/-- The central binomial coefficients satisfy the linear recurrence (k + 1) * C(2(k + 1), k + 1) = 2
* (2k + 1) * C(2k, k) for every natural number k. -/
theorem centralBinomRec :
    ∀ (k : ℕ), (k + 1) * Nat.choose (2 * (k + 1)) (k + 1) = 2 * (2 * k + 1) * Nat.choose (2 * k) k := by
  intro k
  simpa [Nat.centralBinom_eq_two_mul_choose] using Nat.succ_mul_centralBinom_succ k

/-- The normalized central binomial coefficient, mapping a natural number k to C(2k, k) / 4^k as a
real number. -/
noncomputable def centralBinomNorm : ℕ → ℝ :=
  fun (k : ℕ) => (Nat.choose (2 * k) k : ℝ) / ((4 : ℝ) ^ k)

/-- For every natural number m, the sum of 1 / sqrt(k) over 1 <= k <= m is at most 2 * sqrt(m). -/
theorem invSqrtSumBound :
    ∀ (m : ℕ), Finset.sum (Finset.Icc (1 : ℕ) m) (fun (k : ℕ) => (1 : ℝ) / Real.sqrt (k : ℝ)) ≤
      (2 : ℝ) * Real.sqrt (m : ℝ) := by
  intro m
  -- Reindex {1, ..., m} as {0, ..., m - 1} via k ↦ k - 1.
  have hshift :
      Finset.sum (Finset.Icc (1 : ℕ) m) (fun (k : ℕ) => (1 : ℝ) / Real.sqrt (k : ℝ)) =
      Finset.sum (Finset.range m) (fun (j : ℕ) => (1 : ℝ) / Real.sqrt ((j + 1 : ℕ) : ℝ)) := by
    apply Finset.sum_bij (fun (k : ℕ) (hk : k ∈ Finset.Icc 1 m) => k - 1)
    · intro k hk
      simp only [Finset.mem_Icc] at hk
      simp only [Finset.mem_range]
      omega
    · intro k1 hk1 k2 hk2 heq
      simp only [Finset.mem_Icc] at hk1 hk2
      omega
    · intro j hj
      have hj_lt : j < m := Finset.mem_range.mp hj
      have hj_mem : j + 1 ∈ Finset.Icc 1 m := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      exact ⟨j + 1, hj_mem, by omega⟩
    · intro k hk
      simp only [Finset.mem_Icc] at hk
      have heq : k - 1 + 1 = k := by omega
      rw [heq]
  rw [hshift]
  -- Bound each term by the telescoping difference 2 * (sqrt(j + 1) - sqrt(j)).
  have hterm : ∀ (j : ℕ),
      (1 : ℝ) / Real.sqrt ((j + 1 : ℕ) : ℝ) ≤
        (2 : ℝ) * Real.sqrt ((j + 1 : ℕ) : ℝ) - (2 : ℝ) * Real.sqrt (j : ℝ) := by
    intro j
    have hpos : (0 : ℝ) < Real.sqrt ((j + 1 : ℕ) : ℝ) := by positivity
    have hle : Real.sqrt (j : ℝ) ≤ Real.sqrt ((j + 1 : ℕ) : ℝ) := by
      apply Real.sqrt_le_sqrt
      push_cast
      linarith
    have hsq1 : Real.sqrt ((j + 1 : ℕ) : ℝ) * Real.sqrt ((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 := by
      rw [Real.mul_self_sqrt (by positivity)]
      push_cast
      ring
    have hsq0 : Real.sqrt (j : ℝ) * Real.sqrt (j : ℝ) = (j : ℝ) :=
      Real.mul_self_sqrt (Nat.cast_nonneg j)
    have hdiff :
        (Real.sqrt ((j + 1 : ℕ) : ℝ) - Real.sqrt (j : ℝ)) *
          (Real.sqrt ((j + 1 : ℕ) : ℝ) + Real.sqrt (j : ℝ)) = 1 := by
      nlinarith [hsq1, hsq0]
    rw [div_le_iff₀ hpos]
    nlinarith [hdiff, hle, hpos]
  calc
    Finset.sum (Finset.range m) (fun (j : ℕ) => (1 : ℝ) / Real.sqrt ((j + 1 : ℕ) : ℝ))
      ≤ Finset.sum (Finset.range m)
          (fun (j : ℕ) => (2 : ℝ) * Real.sqrt ((j + 1 : ℕ) : ℝ) - (2 : ℝ) * Real.sqrt (j : ℝ)) :=
        Finset.sum_le_sum (fun (j : ℕ) (hj : j ∈ Finset.range m) => hterm j)
    _ = (2 : ℝ) * Real.sqrt (m : ℝ) - (2 : ℝ) * Real.sqrt ((0 : ℕ) : ℝ) :=
        Finset.sum_range_sub (fun (j : ℕ) => (2 : ℝ) * Real.sqrt (j : ℝ)) m
    _ = (2 : ℝ) * Real.sqrt (m : ℝ) := by simp

/-- The central-binomial self-convolution multiplies by 4 at each step from n to n + 1. -/
theorem centralBinomConvStep :
    ∀ (n : ℕ), Finset.sum (Finset.range (n + 2)) (fun (k : ℕ) =>
      Nat.choose (2 * k) k * Nat.choose (2 * (n + 1 - k)) (n + 1 - k)) =
      (4 : ℕ) * Finset.sum (Finset.range (n + 1)) (fun (k : ℕ) =>
      Nat.choose (2 * k) k * Nat.choose (2 * (n - k)) (n - k)) := by
  intro n
  -- Drop k = 0, shift k = j + 1, and apply the central-binomial recurrence.
  have h_shift :
      Finset.sum (Finset.range (n + 2))
        (fun (k : ℕ) => k * Nat.choose (2 * k) k * Nat.choose (2 * (n + 1 - k)) (n + 1 - k)) =
      2 * Finset.sum (Finset.range (n + 1))
        (fun (j : ℕ) => (2 * j + 1) * Nat.choose (2 * j) j * Nat.choose (2 * (n - j)) (n - j)) := by
    rw [Finset.sum_range_succ']
    simp only [zero_mul, add_zero, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have hsub : n + 1 - (j + 1) = n - j := Nat.succ_sub_succ_eq_sub n j
    rw [hsub, centralBinomRec j]
    ring
  -- Combine with the two reflection identities and cancel n + 1.
  have h_mul :
      (n + 1) * Finset.sum (Finset.range (n + 2))
        (fun (k : ℕ) => Nat.choose (2 * k) k * Nat.choose (2 * (n + 1 - k)) (n + 1 - k)) =
      (n + 1) * ((4 : ℕ) * Finset.sum (Finset.range (n + 1))
        (fun (k : ℕ) => Nat.choose (2 * k) k * Nat.choose (2 * (n - k)) (n - k))) := by
    calc
      (n + 1) * Finset.sum (Finset.range (n + 2))
          (fun (k : ℕ) => Nat.choose (2 * k) k * Nat.choose (2 * (n + 1 - k)) (n + 1 - k))
        = 2 * Finset.sum (Finset.range (n + 2))
            (fun (k : ℕ) => k * Nat.choose (2 * k) k * Nat.choose (2 * (n + 1 - k)) (n + 1 - k)) :=
          (centralBinomIndexSum n).symm
      _ = 2 * (2 * Finset.sum (Finset.range (n + 1))
            (fun (j : ℕ) =>
              (2 * j + 1) * Nat.choose (2 * j) j * Nat.choose (2 * (n - j)) (n - j))) := by
          rw [h_shift]
      _ = 2 * (2 * ((n + 1) * Finset.sum (Finset.range (n + 1))
            (fun (j : ℕ) => Nat.choose (2 * j) j * Nat.choose (2 * (n - j)) (n - j)))) := by
          rw [centralBinomOddWeightSum n]
      _ = (n + 1) * ((4 : ℕ) * Finset.sum (Finset.range (n + 1))
            (fun (k : ℕ) => Nat.choose (2 * k) k * Nat.choose (2 * (n - k)) (n - k))) := by ring
  exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos n) h_mul

/-- The normalized central binomial coefficient C(2k, k) / 4^k is strictly positive for every
natural number k. -/
theorem centralBinomNormPos : ∀ (k : ℕ), (0 : ℝ) < centralBinomNorm k := by
  intro k
  unfold centralBinomNorm
  have hchoose : (0 : ℝ) < (Nat.choose (2 * k) k : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (Nat.le_mul_of_pos_left k (by decide : 0 < 2)))
  have hpow : (0 : ℝ) < (4 : ℝ) ^ k := pow_pos (by norm_num : (0 : ℝ) < 4) k
  exact div_pos hchoose hpow

/-- The normalized central binomial coefficients satisfy the recurrence a(k + 1) = ((2k + 1) / (2k +
2)) * a(k) for every natural number k. -/
theorem centralBinomNormRec :
    ∀ (k : ℕ), centralBinomNorm (k + 1) = (((2 : ℝ) * (k : ℝ) + (1 : ℝ)) / ((2 : ℝ) * (k : ℝ) +
      (2 : ℝ))) * centralBinomNorm k := by
  intro k
  unfold centralBinomNorm
  have hrec :
      (((k : ℝ) + 1) * (Nat.choose (2 * (k + 1)) (k + 1) : ℝ)) =
        2 * (2 * (k : ℝ) + 1) * (Nat.choose (2 * k) k : ℝ) := by
    have hnat := congrArg (fun (m : ℕ) => (m : ℝ)) (centralBinomRec k)
    push_cast at hnat
    exact hnat
  have hden1 : (2 : ℝ) * (k : ℝ) + 2 ≠ 0 := by positivity
  have hden2 : (4 : ℝ) ^ k ≠ 0 := pow_ne_zero k (by norm_num : (4 : ℝ) ≠ 0)
  have hpow : (4 : ℝ) ^ (k + 1) = 4 * (4 : ℝ) ^ k := pow_succ' (4 : ℝ) k
  rw [hpow]
  field_simp [hden1, hden2]
  nlinarith

/-- For every natural number n, the self-convolution of the central binomial coefficients from k = 0
to n equals 4^n. -/
theorem centralBinomSelfConv :
    ∀ (n : ℕ), Finset.sum (Finset.range (n + 1)) (fun (k : ℕ) =>
      Nat.choose (2 * k) k * Nat.choose (2 * (n - k)) (n - k)) = (4 : ℕ) ^ n := by
  intro n
  induction n with
  | zero =>
    simp
  | succ m ih =>
    rw [centralBinomConvStep m, ih, pow_succ']

/-- The normalized central binomial coefficient C(2k, k) / 4^k equals the product over i from 0 to k
- 1 of (2i + 1) / (2i + 2). -/
theorem centralBinomNormProd :
    ∀ (k : ℕ), Finset.prod (Finset.range k) (fun (i : ℕ) =>
      ((2 : ℝ) * (i : ℝ) + (1 : ℝ)) / ((2 : ℝ) * (i : ℝ) + (2 : ℝ))) = centralBinomNorm k := by
  intro k
  induction k with
  | zero =>
    simp [centralBinomNorm]
  | succ m ih =>
    rw [Finset.prod_range_succ, ih, centralBinomNormRec m, mul_comm]

/-- For every natural number k, the product of (2k + 1), C(2k, k) / 4^k, and the odd Wallis product
over i < k of (2i + 2) / (2i + 3) equals 1. -/
theorem wallisOddProd :
    ∀ (k : ℕ), ((2 : ℝ) * (k : ℝ) + (1 : ℝ)) * centralBinomNorm k * Finset.prod (Finset.range k) (fun
      (i : ℕ) => ((2 : ℝ) * (i : ℝ) + (2 : ℝ)) / ((2 : ℝ) * (i : ℝ) + (3 : ℝ))) = (1 : ℝ) := by
  intro k
  induction k with
  | zero =>
    simp [centralBinomNorm]
  | succ m ih =>
    rw [Finset.prod_range_succ, centralBinomNormRec m]
    have h2 : (2 : ℝ) * (m : ℝ) + 2 ≠ 0 := by positivity
    have h3 : (2 : ℝ) * (m : ℝ) + 3 ≠ 0 := by positivity
    push_cast
    calc
      ((2 * ((m : ℝ) + 1) + 1) *
          (((2 * (m : ℝ) + 1) / (2 * (m : ℝ) + 2)) * centralBinomNorm m)) *
          ((Finset.prod (Finset.range m)
            (fun (i : ℕ) => ((2 : ℝ) * (i : ℝ) + 2) / ((2 : ℝ) * (i : ℝ) + 3))) *
            ((2 * (m : ℝ) + 2) / (2 * (m : ℝ) + 3)))
        = (((2 * (m : ℝ) + 1) * centralBinomNorm m) *
            Finset.prod (Finset.range m)
              (fun (i : ℕ) => ((2 : ℝ) * (i : ℝ) + 2) / ((2 : ℝ) * (i : ℝ) + 3))) *
          (((2 * (m : ℝ) + 3) / (2 * (m : ℝ) + 3)) * ((2 * (m : ℝ) + 2) / (2 * (m : ℝ) + 2))) := by
          ring
      _ = 1 * (1 * 1) := by rw [ih, div_self h3, div_self h2]
      _ = 1 := by ring

/-- For every natural number n, the self-convolution of the normalized central binomial coefficients
from k = 0 to n equals 1. -/
theorem centralBinomNormSelfConv :
    ∀ (n : ℕ), Finset.sum (Finset.range (n + 1)) (fun (k : ℕ) =>
      centralBinomNorm k * centralBinomNorm (n - k)) = (1 : ℝ) := by
  intro n
  have hpow_ne : (4 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num : (4 : ℝ) ≠ 0)
  -- Pull out the common denominator 4^k * 4^(n - k) = 4^n.
  have hterm :
      Finset.sum (Finset.range (n + 1))
        (fun (k : ℕ) => centralBinomNorm k * centralBinomNorm (n - k)) =
      (Finset.sum (Finset.range (n + 1))
        (fun (k : ℕ) =>
          (Nat.choose (2 * k) k : ℝ) * (Nat.choose (2 * (n - k)) (n - k) : ℝ))) /
        ((4 : ℝ) ^ n) := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro k hk
    have hk_le : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    have hpow_mul : (4 : ℝ) ^ k * (4 : ℝ) ^ (n - k) = (4 : ℝ) ^ n := by
      rw [← pow_add, Nat.add_sub_of_le hk_le]
    unfold centralBinomNorm
    rw [div_mul_div_comm, hpow_mul]
  rw [hterm]
  have hnat := congrArg (fun (m : ℕ) => (m : ℝ)) (centralBinomSelfConv n)
  push_cast at hnat
  rw [hnat, div_self hpow_ne]

/-- For every positive integer k, the normalized central binomial coefficient satisfies the
two-sided Wallis bounds 1 / sqrt(pi * (k + 1/2)) <= C(2k, k) / 4^k <= 1 / sqrt(pi * k). -/
theorem centralBinomNormWallisBounds :
    ∀ (k : ℕ), (1 : ℕ) ≤ k → (1 : ℝ) / Real.sqrt (Real.pi * ((k : ℝ) + (1 : ℝ) / (2 : ℝ))) ≤
      centralBinomNorm k ∧ centralBinomNorm k ≤ (1 : ℝ) / Real.sqrt (Real.pi * (k : ℝ)) := by
  intro k hk
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have ha_pos : (0 : ℝ) < centralBinomNorm (j + 1) := centralBinomNormPos (j + 1)
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  -- Evaluate the three consecutive Wallis sine-power integrals on [0, pi].
  have heven :
      (∫ (x : ℝ) in (0 : ℝ)..Real.pi, Real.sin x ^ (2 * (j + 1))) =
        Real.pi * centralBinomNorm (j + 1) := by
    rw [integral_sin_pow_even (j + 1), centralBinomNormProd (j + 1)]
  have hodd_hi :
      (∫ (x : ℝ) in (0 : ℝ)..Real.pi, Real.sin x ^ (2 * (j + 1) + 1)) =
        (2 : ℝ) / (((2 : ℝ) * ((j + 1 : ℕ) : ℝ) + 1) * centralBinomNorm (j + 1)) := by
    rw [integral_sin_pow_odd (j + 1)]
    have hprod := wallisOddProd (j + 1)
    have hden : ((2 : ℝ) * ((j + 1 : ℕ) : ℝ) + 1) * centralBinomNorm (j + 1) ≠ 0 := by
      positivity
    rw [eq_div_iff hden]
    calc
      2 * (Finset.prod (Finset.range (j + 1))
            (fun (i : ℕ) => (2 * (i : ℝ) + 2) / (2 * (i : ℝ) + 3))) *
          (((2 : ℝ) * ((j + 1 : ℕ) : ℝ) + 1) * centralBinomNorm (j + 1))
        = 2 * (((2 : ℝ) * ((j + 1 : ℕ) : ℝ) + 1) * centralBinomNorm (j + 1) *
            Finset.prod (Finset.range (j + 1))
              (fun (i : ℕ) => (2 * (i : ℝ) + 2) / (2 * (i : ℝ) + 3))) := by ring
      _ = 2 * 1 := by rw [hprod]
      _ = 2 := by ring
  have hodd_lo :
      (∫ (x : ℝ) in (0 : ℝ)..Real.pi, Real.sin x ^ (2 * j + 1)) =
        (1 : ℝ) / (((j + 1 : ℕ) : ℝ) * centralBinomNorm (j + 1)) := by
    rw [integral_sin_pow_odd j]
    have hprod := wallisOddProd j
    have hrec := centralBinomNormRec j
    have hden_j : (2 : ℝ) * (j : ℝ) + 2 ≠ 0 := by positivity
    have hrel : (2 * (j : ℝ) + 1) * centralBinomNorm j =
        2 * ((j + 1 : ℕ) : ℝ) * centralBinomNorm (j + 1) := by
      have h1 : (2 * (j : ℝ) + 2) * centralBinomNorm (j + 1) =
          (2 * (j : ℝ) + 1) * centralBinomNorm j := by
        rw [hrec]
        field_simp [hden_j]
      push_cast
      linarith
    have hden : ((j + 1 : ℕ) : ℝ) * centralBinomNorm (j + 1) ≠ 0 := by positivity
    rw [eq_div_iff hden]
    calc
      2 * (Finset.prod (Finset.range j)
            (fun (i : ℕ) => (2 * (i : ℝ) + 2) / (2 * (i : ℝ) + 3))) *
          (((j + 1 : ℕ) : ℝ) * centralBinomNorm (j + 1))
        = (2 * ((j + 1 : ℕ) : ℝ) * centralBinomNorm (j + 1)) *
            Finset.prod (Finset.range j)
              (fun (i : ℕ) => (2 * (i : ℝ) + 2) / (2 * (i : ℝ) + 3)) := by ring
      _ = (2 * (j : ℝ) + 1) * centralBinomNorm j *
            Finset.prod (Finset.range j)
              (fun (i : ℕ) => (2 * (i : ℝ) + 2) / (2 * (i : ℝ) + 3)) := by rw [← hrel]
      _ = 1 := hprod
  -- Apply monotonicity of x ↦ sin(x)^m on [0, pi].
  have hmono : ∀ (m : ℕ),
      (∫ (x : ℝ) in (0 : ℝ)..Real.pi, Real.sin x ^ (m + 1)) ≤
        (∫ (x : ℝ) in (0 : ℝ)..Real.pi, Real.sin x ^ m) := by
    intro m
    apply intervalIntegral.integral_mono_on (le_of_lt hpi_pos)
      ((Real.continuous_sin.pow (m + 1)).intervalIntegrable (0 : ℝ) Real.pi)
      ((Real.continuous_sin.pow m).intervalIntegrable (0 : ℝ) Real.pi)
    intro x hx
    have hsin0 : (0 : ℝ) ≤ Real.sin x := Real.sin_nonneg_of_nonneg_of_le_pi hx.1 hx.2
    have hsin1 : Real.sin x ≤ 1 := Real.sin_le_one x
    rw [pow_succ]
    exact mul_le_of_le_one_right (pow_nonneg hsin0 m) hsin1
  have h_le1 :
      (2 : ℝ) / (((2 : ℝ) * ((j + 1 : ℕ) : ℝ) + 1) * centralBinomNorm (j + 1)) ≤
        Real.pi * centralBinomNorm (j + 1) := by
    rw [← hodd_hi, ← heven]
    exact hmono (2 * (j + 1))
  have h_le2 :
      Real.pi * centralBinomNorm (j + 1) ≤
        (1 : ℝ) / (((j + 1 : ℕ) : ℝ) * centralBinomNorm (j + 1)) := by
    rw [← heven, ← hodd_lo]
    have hpow_eq : 2 * (j + 1) = (2 * j + 1) + 1 := by omega
    rw [hpow_eq]
    exact hmono (2 * j + 1)
  -- Convert the integral sandwich into squared bounds and take square roots.
  have hsq_lo :
      (1 : ℝ) / (Real.pi * (((j + 1 : ℕ) : ℝ) + (1 : ℝ) / (2 : ℝ))) ≤
        (centralBinomNorm (j + 1)) ^ 2 := by
    have hden1 : (0 : ℝ) < ((2 : ℝ) * ((j + 1 : ℕ) : ℝ) + 1) * centralBinomNorm (j + 1) := by
      positivity
    have hden2 : (0 : ℝ) < Real.pi * (((j + 1 : ℕ) : ℝ) + (1 : ℝ) / (2 : ℝ)) := by positivity
    rw [div_le_iff₀ hden1] at h_le1
    rw [div_le_iff₀ hden2]
    nlinarith
  have hsq_hi :
      (centralBinomNorm (j + 1)) ^ 2 ≤ (1 : ℝ) / (Real.pi * ((j + 1 : ℕ) : ℝ)) := by
    have hden1 : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) * centralBinomNorm (j + 1) := by positivity
    have hden2 : (0 : ℝ) < Real.pi * ((j + 1 : ℕ) : ℝ) := by positivity
    rw [le_div_iff₀ hden1] at h_le2
    rw [le_div_iff₀ hden2]
    nlinarith
  constructor
  · have hsqrt := Real.sqrt_le_sqrt hsq_lo
    rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1), Real.sqrt_one,
      Real.sqrt_sq (le_of_lt ha_pos)] at hsqrt
    exact hsqrt
  · have hsqrt := Real.sqrt_le_sqrt hsq_hi
    rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1), Real.sqrt_one,
      Real.sqrt_sq (le_of_lt ha_pos)] at hsqrt
    exact hsqrt

/-- For natural numbers m and n with 2m < n, the middle self-convolution sum of normalized central
binomial coefficients over m <= k <= n - m equals 1 minus twice the lower tail sum over k < m. -/
theorem centralBinomNormMiddleIdentity :
    ∀ (n : ℕ), ∀ (m : ℕ), (2 : ℕ) * m < n → Finset.sum (Finset.Icc m (n - m)) (fun (k : ℕ) =>
      centralBinomNorm k * centralBinomNorm (n - k)) = (1 : ℝ) - (2 : ℝ) * Finset.sum (Finset.range m)
      (fun (k : ℕ) => centralBinomNorm k * centralBinomNorm (n - k)) := by
  intro n m h2m
  have hunion :
      Finset.range (n + 1) =
        (Finset.range m ∪ Finset.Icc m (n - m)) ∪ Finset.Icc (n - m + 1) n := by
    ext k
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]
    omega
  have hdisj1 : Disjoint (Finset.range m) (Finset.Icc m (n - m)) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [Finset.mem_range] at hk1
    simp only [Finset.mem_Icc] at hk2
    omega
  have hdisj2 : Disjoint (Finset.range m ∪ Finset.Icc m (n - m)) (Finset.Icc (n - m + 1) n) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Icc] at hk1
    simp only [Finset.mem_Icc] at hk2
    omega
  -- Identify the upper tail with the lower tail via k ↦ n - k.
  have hsym :
      Finset.sum (Finset.Icc (n - m + 1) n)
        (fun (k : ℕ) => centralBinomNorm k * centralBinomNorm (n - k)) =
      Finset.sum (Finset.range m)
        (fun (k : ℕ) => centralBinomNorm k * centralBinomNorm (n - k)) := by
    apply Finset.sum_bij (fun (k : ℕ) (hk : k ∈ Finset.Icc (n - m + 1) n) => n - k)
    · intro k hk
      simp only [Finset.mem_Icc] at hk
      simp only [Finset.mem_range]
      omega
    · intro k1 hk1 k2 hk2 heq
      simp only [Finset.mem_Icc] at hk1 hk2
      omega
    · intro j hj
      have hj_lt : j < m := Finset.mem_range.mp hj
      have hmem : n - j ∈ Finset.Icc (n - m + 1) n := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      exact ⟨n - j, hmem, by omega⟩
    · intro k hk
      simp only [Finset.mem_Icc] at hk
      have hsub : n - (n - k) = k := Nat.sub_sub_self hk.2
      rw [hsub, mul_comm]
  have htot := centralBinomNormSelfConv n
  rw [hunion, Finset.sum_union hdisj2, Finset.sum_union hdisj1, hsym] at htot
  linarith

/-- For 0 < d < 1/2 and natural numbers m, n with 1 <= m <= d * n, the tail self-convolution sum of
normalized central binomial coefficients over k < m is at most 1 / sqrt(pi * n) + (2 / pi) * sqrt(d
/ (1 - d)). -/
theorem centralBinomNormTailBound :
    ∀ (d : ℝ), (0 : ℝ) < d → d < (1 : ℝ) / (2 : ℝ) → ∀ (n : ℕ), ∀ (m : ℕ), (1 : ℕ) ≤ m →
      (m : ℝ) ≤ d * (n : ℝ) → Finset.sum (Finset.range m) (fun (k : ℕ) =>
      centralBinomNorm k * centralBinomNorm (n - k)) ≤ (1 : ℝ) / Real.sqrt (Real.pi * (n : ℝ)) +
      ((2 : ℝ) / Real.pi) * Real.sqrt (d / ((1 : ℝ) - d)) := by
  intro d hd_pos hd_lt n m hm hm_le
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
    nlinarith
  have hn1 : 1 ≤ n := Nat.cast_pos.mp hn_pos
  have h1md_pos : (0 : ℝ) < 1 - d := by linarith
  -- Separate the k = 0 term from k ∈ {1, ..., m - 1}.
  have hsplit :
      Finset.sum (Finset.range m) (fun (k : ℕ) => centralBinomNorm k * centralBinomNorm (n - k)) =
        centralBinomNorm n +
          Finset.sum (Finset.Icc (1 : ℕ) (m - 1))
            (fun (k : ℕ) => centralBinomNorm k * centralBinomNorm (n - k)) := by
    have hset : Finset.range m = insert (0 : ℕ) (Finset.Icc (1 : ℕ) (m - 1)) := by
      ext k
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
      omega
    rw [hset, Finset.sum_insert (by simp)]
    simp [centralBinomNorm]
  rw [hsplit]
  have h0 : centralBinomNorm n ≤ (1 : ℝ) / Real.sqrt (Real.pi * (n : ℝ)) :=
    (centralBinomNormWallisBounds n hn1).2
  -- Bound the remaining terms via the Wallis upper bound and the 1 / sqrt(k) sum bound.
  have hrest :
      Finset.sum (Finset.Icc (1 : ℕ) (m - 1))
        (fun (k : ℕ) => centralBinomNorm k * centralBinomNorm (n - k)) ≤
      ((2 : ℝ) / Real.pi) * Real.sqrt (d / ((1 : ℝ) - d)) := by
    have hterm : ∀ k ∈ Finset.Icc (1 : ℕ) (m - 1),
        centralBinomNorm k * centralBinomNorm (n - k) ≤
          ((1 : ℝ) / (Real.pi * Real.sqrt (((1 : ℝ) - d) * (n : ℝ)))) *
            ((1 : ℝ) / Real.sqrt (k : ℝ)) := by
      intro k hk
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hkm : k ≤ m - 1 := (Finset.mem_Icc.mp hk).2
      have hkn : k < n := by
        have hkm_real : (k : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (by omega)
        have hk_lt_real : (k : ℝ) < (n : ℝ) := by nlinarith
        exact Nat.cast_lt.mp hk_lt_real
      have hnk1 : 1 ≤ n - k := by omega
      have hwk := (centralBinomNormWallisBounds k hk1).2
      have hwnk := (centralBinomNormWallisBounds (n - k) hnk1).2
      have hnk_ge : (1 - d) * (n : ℝ) ≤ ((n - k : ℕ) : ℝ) := by
        rw [Nat.cast_sub (le_of_lt hkn)]
        have hk_real : (k : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (by omega)
        linarith
      have hwnk2 :
          (1 : ℝ) / Real.sqrt (Real.pi * ((n - k : ℕ) : ℝ)) ≤
            (1 : ℝ) / Real.sqrt (Real.pi * ((1 - d) * (n : ℝ))) := by
        apply one_div_le_one_div_of_le (by positivity)
        exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hnk_ge (le_of_lt Real.pi_pos))
      have hpi_nonneg : (0 : ℝ) ≤ Real.pi := le_of_lt Real.pi_pos
      calc
        centralBinomNorm k * centralBinomNorm (n - k)
          ≤ ((1 : ℝ) / Real.sqrt (Real.pi * (k : ℝ))) *
              ((1 : ℝ) / Real.sqrt (Real.pi * ((1 - d) * (n : ℝ)))) :=
            mul_le_mul hwk (le_trans hwnk hwnk2)
              (le_of_lt (centralBinomNormPos (n - k))) (by positivity)
        _ = ((1 : ℝ) / (Real.pi * Real.sqrt (((1 : ℝ) - d) * (n : ℝ)))) *
              ((1 : ℝ) / Real.sqrt (k : ℝ)) := by
            rw [Real.sqrt_mul hpi_nonneg (k : ℝ),
              Real.sqrt_mul hpi_nonneg (((1 : ℝ) - d) * (n : ℝ))]
            have hsqrt_pi : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi :=
              Real.mul_self_sqrt hpi_nonneg
            have hpi_ne : Real.sqrt Real.pi ≠ 0 := by positivity
            have hk_ne : Real.sqrt (k : ℝ) ≠ 0 := by positivity
            have hd_ne : Real.sqrt (((1 : ℝ) - d) * (n : ℝ)) ≠ 0 := by positivity
            field_simp [hpi_ne, hk_ne, hd_ne]
            nlinarith [hsqrt_pi]
    calc
      Finset.sum (Finset.Icc (1 : ℕ) (m - 1))
          (fun (k : ℕ) => centralBinomNorm k * centralBinomNorm (n - k))
        ≤ Finset.sum (Finset.Icc (1 : ℕ) (m - 1))
            (fun (k : ℕ) =>
              ((1 : ℝ) / (Real.pi * Real.sqrt (((1 : ℝ) - d) * (n : ℝ)))) *
                ((1 : ℝ) / Real.sqrt (k : ℝ))) :=
          Finset.sum_le_sum hterm
      _ = ((1 : ℝ) / (Real.pi * Real.sqrt (((1 : ℝ) - d) * (n : ℝ)))) *
            Finset.sum (Finset.Icc (1 : ℕ) (m - 1))
              (fun (k : ℕ) => (1 : ℝ) / Real.sqrt (k : ℝ)) := by
          rw [← Finset.mul_sum]
      _ ≤ ((1 : ℝ) / (Real.pi * Real.sqrt (((1 : ℝ) - d) * (n : ℝ)))) *
            ((2 : ℝ) * Real.sqrt ((m - 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left (invSqrtSumBound (m - 1)) (by positivity)
      _ ≤ ((1 : ℝ) / (Real.pi * Real.sqrt (((1 : ℝ) - d) * (n : ℝ)))) *
            ((2 : ℝ) * Real.sqrt (d * (n : ℝ))) := by
          apply mul_le_mul_of_nonneg_left
          · apply mul_le_mul_of_nonneg_left
            · apply Real.sqrt_le_sqrt
              have hm_sub : ((m - 1 : ℕ) : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (Nat.sub_le m 1)
              linarith
            · norm_num
          · positivity
      _ = ((2 : ℝ) / Real.pi) * Real.sqrt (d / ((1 : ℝ) - d)) := by
          have hratio :
              Real.sqrt (d * (n : ℝ)) / Real.sqrt (((1 : ℝ) - d) * (n : ℝ)) =
                Real.sqrt (d / ((1 : ℝ) - d)) := by
            rw [← Real.sqrt_div (by positivity),
              mul_div_mul_right d ((1 : ℝ) - d) (ne_of_gt hn_pos)]
          rw [← hratio]
          ring
  exact add_le_add h0 hrest

end Erdos66

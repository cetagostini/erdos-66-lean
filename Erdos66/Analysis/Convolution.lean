module

public import Erdos66.Analysis.Wallis

/-! # The model weight has convolution asymptotic to c log n -/

@[expose] public section

namespace Erdos66

/-- For any natural numbers a and b, the product (1 / sqrt(pi * a)) * (1 / sqrt(pi * b)) equals 1 /
(pi * sqrt(a * b)). -/
theorem invPiSqrtProd :
    ∀ (a : ℕ), ∀ (b : ℕ), ((1 : ℝ) / Real.sqrt (Real.pi * (a : ℝ))) * ((1 : ℝ) / Real.sqrt (Real.pi *
      (b : ℝ))) = (1 : ℝ) / (Real.pi * Real.sqrt ((a : ℝ) * (b : ℝ))) := by
  intro a b
  have hpi : (0 : ℝ) ≤ Real.pi := le_of_lt Real.pi_pos
  rw [div_mul_div_comm, one_mul, ← Real.sqrt_mul (mul_nonneg hpi (Nat.cast_nonneg a))]
  have hmul : (Real.pi * (a : ℝ)) * (Real.pi * (b : ℝ)) =
      (Real.pi * Real.pi) * ((a : ℝ) * (b : ℝ)) := by ring
  rw [hmul, Real.sqrt_mul (mul_nonneg hpi hpi), Real.sqrt_mul_self hpi]

/-- For positive integers K and n > 2K, the tail sum of 1 / (pi * sqrt(k * (n - k))) over 1 <= k <=
K - 1 is at most K / (pi * sqrt(n - 1)). -/
theorem invPiSqrtTailBound :
    ∀ (K : ℕ), (1 : ℕ) ≤ K → ∀ (n : ℕ), (2 : ℕ) * K < n →
      Finset.sum (Finset.Icc (1 : ℕ) (K - 1)) (fun (k : ℕ) =>
      (1 : ℝ) / (Real.pi * Real.sqrt ((k : ℝ) * ((n - k : ℕ) : ℝ)))) ≤
      (K : ℝ) / (Real.pi * Real.sqrt ((n : ℝ) - (1 : ℝ))) := by
  intro K hK n hn
  have hterm_le : ∀ k ∈ Finset.Icc (1 : ℕ) (K - 1),
      (1 : ℝ) / (Real.pi * Real.sqrt ((k : ℝ) * ((n - k : ℕ) : ℝ))) ≤
        (1 : ℝ) / (Real.pi * Real.sqrt ((n : ℝ) - (1 : ℝ))) := by
    intro k hk
    have hk_icc := Finset.mem_Icc.mp hk
    have hkn : k ≤ n := by omega
    have hprod_ge : (n : ℝ) - 1 ≤ (k : ℝ) * ((n - k : ℕ) : ℝ) := by
      have hcast : ((n - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := Nat.cast_sub hkn
      rw [hcast]
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk_icc.1
      have hk2 : (k : ℝ) ≤ (n : ℝ) - 1 := by
        have hsub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
          rw [Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one]
        rw [← hsub]
        exact Nat.cast_le.mpr (by omega)
      nlinarith
    have hpos : (0 : ℝ) < Real.pi * Real.sqrt ((n : ℝ) - 1) := by
      have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
        have hn_gt1 : (1 : ℝ) < (n : ℝ) := Nat.one_lt_cast.mpr (by omega)
        linarith
      exact mul_pos Real.pi_pos (Real.sqrt_pos.mpr hn1)
    apply one_div_le_one_div_of_le hpos
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hprod_ge) (le_of_lt Real.pi_pos)
  have hcard : (Finset.Icc (1 : ℕ) (K - 1)).card ≤ K := by
    simp only [Nat.card_Icc]
    omega
  calc
    Finset.sum (Finset.Icc (1 : ℕ) (K - 1))
        (fun (k : ℕ) => (1 : ℝ) / (Real.pi * Real.sqrt ((k : ℝ) * ((n - k : ℕ) : ℝ))))
      ≤ Finset.sum (Finset.Icc (1 : ℕ) (K - 1))
          (fun (k : ℕ) => (1 : ℝ) / (Real.pi * Real.sqrt ((n : ℝ) - (1 : ℝ)))) :=
        Finset.sum_le_sum hterm_le
    _ = ((Finset.Icc (1 : ℕ) (K - 1)).card : ℝ) *
          ((1 : ℝ) / (Real.pi * Real.sqrt ((n : ℝ) - (1 : ℝ)))) := by simp
    _ ≤ (K : ℝ) * ((1 : ℝ) / (Real.pi * Real.sqrt ((n : ℝ) - (1 : ℝ)))) :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (by positivity)
    _ = (K : ℝ) / (Real.pi * Real.sqrt ((n : ℝ) - (1 : ℝ))) := by ring

/-- For any positive real number d, the ratio log(d * n) / log(n) converges to 1 as n tends to
infinity. -/
theorem logScaleRatioTendstoOne :
    ∀ (d : ℝ), (0 : ℝ) < d → Filter.Tendsto (fun (n : ℕ) =>
      Real.log (d * (n : ℝ)) / Real.log (n : ℝ)) Filter.atTop (nhds (1 : ℝ)) := by
  intro d hd_pos
  have hinv_log :
      Filter.Tendsto (fun (n : ℕ) => (Real.log (n : ℝ))⁻¹) Filter.atTop (nhds (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hlim : Filter.Tendsto (fun (n : ℕ) => (1 : ℝ) + Real.log d * (Real.log (n : ℝ))⁻¹)
      Filter.atTop (nhds (1 : ℝ)) := by
    simpa using (hinv_log.const_mul (Real.log d)).const_add (1 : ℝ)
  apply hlim.congr'
  filter_upwards [Filter.eventually_ge_atTop (2 : ℕ)] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlogn_ne : Real.log (n : ℝ) ≠ 0 := ne_of_gt (Real.log_pos (Nat.one_lt_cast.mpr hn))
  rw [Real.log_mul (ne_of_gt hd_pos) (ne_of_gt hn_pos)]
  field_simp [hlogn_ne]
  ring

/-- The ratio log(2 + n) / log(n) converges to 1 as n tends to infinity. -/
theorem logShiftRatioTendstoOne :
    Filter.Tendsto (fun (n : ℕ) => Real.log ((2 : ℝ) + (n : ℝ)) / Real.log (n : ℝ)) Filter.atTop (nhds
      (1 : ℝ)) := by
  have hinv_log :
      Filter.Tendsto (fun (n : ℕ) => (Real.log (n : ℝ))⁻¹) Filter.atTop (nhds (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have h2n : Filter.Tendsto (fun (n : ℕ) => (2 : ℝ) / (n : ℝ)) Filter.atTop (nhds (0 : ℝ)) := by
    have h := tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop :
        Filter.Tendsto (fun (n : ℕ) => (n : ℝ)) Filter.atTop Filter.atTop)
    simpa [div_eq_mul_inv] using h.const_mul (2 : ℝ)
  have h12n : Filter.Tendsto (fun (n : ℕ) => (1 : ℝ) + (2 : ℝ) / (n : ℝ))
      Filter.atTop (nhds (1 : ℝ)) := by
    simpa using h2n.const_add (1 : ℝ)
  have hlog12n : Filter.Tendsto (fun (n : ℕ) => Real.log ((1 : ℝ) + (2 : ℝ) / (n : ℝ)))
      Filter.atTop (nhds (0 : ℝ)) := by
    have hcomp := (Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto.comp h12n
    rw [Real.log_one] at hcomp
    exact hcomp
  have hlim : Filter.Tendsto
      (fun (n : ℕ) => (1 : ℝ) + Real.log ((1 : ℝ) + (2 : ℝ) / (n : ℝ)) * (Real.log (n : ℝ))⁻¹)
      Filter.atTop (nhds (1 : ℝ)) := by
    simpa using (hlog12n.mul hinv_log).const_add (1 : ℝ)
  apply hlim.congr'
  filter_upwards [Filter.eventually_ge_atTop (2 : ℕ)] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlogn_ne : Real.log (n : ℝ) ≠ 0 := ne_of_gt (Real.log_pos (Nat.one_lt_cast.mpr hn))
  have hfac : (2 : ℝ) + (n : ℝ) = (n : ℝ) * ((1 : ℝ) + (2 : ℝ) / (n : ℝ)) := by
    field_simp [ne_of_gt hn_pos]
    ring
  rw [hfac, Real.log_mul (ne_of_gt hn_pos) (by positivity)]
  field_simp [hlogn_ne]

/-- The unit-scale logarithmic weighted self-convolution at n, equal to the sum over 1 <= k <= n - 1
of sqrt(log(2 + k) * log(2 + n - k)) / (pi * sqrt(k * (n - k))). -/
noncomputable def unitWeightedConv : ℕ → ℝ :=
  fun (n : ℕ) => Finset.sum (Finset.Icc (1 : ℕ) (n - 1)) (fun (k : ℕ) =>
    Real.sqrt (Real.log ((2 : ℝ) + (k : ℝ)) * Real.log ((2 : ℝ) + ((n - k : ℕ) : ℝ))) / (Real.pi *
    Real.sqrt ((k : ℝ) * ((n - k : ℕ) : ℝ))))

/-- For any positive constant c, weight function w with w(0) = 0 and w(x) = sqrt(c * log(2 + x) /
(pi * x)) for x > 0, and n >= 2, the antidiagonal self-convolution of w at n equals c times the
unit-scale weighted convolution. -/
theorem weightedAntidiagonalEq :
    ∀ (c : ℝ), (0 : ℝ) < c → ∀ (w : ℕ → ℝ), (w (0 : ℕ) = (0 : ℝ) ∧ (∀ (x : ℕ), (0 : ℕ) < x →
      w x = Real.sqrt ((c * Real.log ((2 : ℝ) + (x : ℝ))) / (Real.pi * (x : ℝ))))) →
      ∀ (n : ℕ), (2 : ℕ) ≤ n → Finset.sum (Finset.HasAntidiagonal.antidiagonal n) (fun (p : Prod ℕ ℕ) =>
      w (Prod.fst p) * w (Prod.snd p)) = c * unitWeightedConv n := by
  intro c hc w hw n hn
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun (a : ℕ) (b : ℕ) => w a * w b) n]
  -- Drop boundary terms k = n and k = 0 using w 0 = 0.
  rw [Finset.sum_range_succ, Nat.sub_self, hw.1, mul_zero, add_zero]
  have hrange : Finset.sum (Finset.range n) (fun (k : ℕ) => w k * w (n - k)) =
      Finset.sum (Finset.Icc (1 : ℕ) (n - 1)) (fun (k : ℕ) => w k * w (n - k)) := by
    have hsplit : Finset.range n = insert (0 : ℕ) (Finset.Icc (1 : ℕ) (n - 1)) := by
      ext k
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
      omega
    rw [hsplit, Finset.sum_insert (by simp), hw.1, zero_mul, zero_add]
  rw [hrange]
  unfold unitWeightedConv
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hk1 : (0 : ℕ) < k := (Finset.mem_Icc.mp hk).1
  have hkn : (0 : ℕ) < n - k := by
    have hk2 : k ≤ n - 1 := (Finset.mem_Icc.mp hk).2
    omega
  rw [hw.2 k hk1, hw.2 (n - k) hkn]
  have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hnk_nonneg : (0 : ℝ) ≤ ((n - k : ℕ) : ℝ) := Nat.cast_nonneg (n - k)
  have hlog1 : (0 : ℝ) ≤ Real.log ((2 : ℝ) + (k : ℝ)) := Real.log_nonneg (by linarith)
  have hlog2 : (0 : ℝ) ≤ Real.log ((2 : ℝ) + ((n - k : ℕ) : ℝ)) := Real.log_nonneg (by linarith)
  have hpi : (0 : ℝ) ≤ Real.pi := le_of_lt Real.pi_pos
  rw [Real.sqrt_div (mul_nonneg (le_of_lt hc) hlog1),
    Real.sqrt_div (mul_nonneg (le_of_lt hc) hlog2),
    div_mul_div_comm,
    ← Real.sqrt_mul (mul_nonneg (le_of_lt hc) hlog1),
    ← Real.sqrt_mul (mul_nonneg hpi hk_nonneg)]
  have hnum :
      (c * Real.log ((2 : ℝ) + (k : ℝ))) * (c * Real.log ((2 : ℝ) + ((n - k : ℕ) : ℝ))) =
        (c * c) * (Real.log ((2 : ℝ) + (k : ℝ)) * Real.log ((2 : ℝ) + ((n - k : ℕ) : ℝ))) := by
    ring
  have hden :
      (Real.pi * (k : ℝ)) * (Real.pi * ((n - k : ℕ) : ℝ)) =
        (Real.pi * Real.pi) * ((k : ℝ) * ((n - k : ℕ) : ℝ)) := by
    ring
  rw [hnum, hden,
    Real.sqrt_mul (mul_nonneg (le_of_lt hc) (le_of_lt hc)),
    Real.sqrt_mul (mul_nonneg hpi hpi),
    Real.sqrt_mul_self (le_of_lt hc),
    Real.sqrt_mul_self hpi]
  ring

/-- For positive integers K and n > 2K, the sum of 1 / (pi * sqrt(k * (n - k))) over K <= k <= n - K
is at most 1 + 1 / (2K). -/
theorem invPiSqrtMiddleBound :
    ∀ (K : ℕ), (1 : ℕ) ≤ K → ∀ (n : ℕ), (2 : ℕ) * K < n →
      Finset.sum (Finset.Icc K (n - K)) (fun (k : ℕ) => (1 : ℝ) / (Real.pi * Real.sqrt ((k : ℝ) *
      ((n - k : ℕ) : ℝ)))) ≤ (1 : ℝ) + (1 : ℝ) / ((2 : ℝ) * (K : ℝ)) := by
  intro K hK n hn
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  -- Pointwise Wallis lower bound for every j ≥ K.
  have hfactor : ∀ (j : ℕ), K ≤ j →
      (1 : ℝ) / Real.sqrt (Real.pi * (j : ℝ)) ≤
        Real.sqrt ((1 : ℝ) + (1 : ℝ) / ((2 : ℝ) * (K : ℝ))) * centralBinomNorm j := by
    intro j hj
    have hj1 : 1 ≤ j := le_trans hK hj
    have hwallis := (centralBinomNormWallisBounds j hj1).1
    have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj1
    have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
    have hjK : (K : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hj
    have hratio : ((j : ℝ) + (1 : ℝ) / (2 : ℝ)) / (j : ℝ) ≤
        (1 : ℝ) + (1 : ℝ) / ((2 : ℝ) * (K : ℝ)) := by
      have h1 : ((j : ℝ) + (1 : ℝ) / (2 : ℝ)) / (j : ℝ) =
          (1 : ℝ) + (1 : ℝ) / ((2 : ℝ) * (j : ℝ)) := by
        field_simp [ne_of_gt hj_pos]
      rw [h1]
      have h2 : (1 : ℝ) / ((2 : ℝ) * (j : ℝ)) ≤ (1 : ℝ) / ((2 : ℝ) * (K : ℝ)) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      linarith
    have h_id :
        (1 : ℝ) / Real.sqrt (Real.pi * (j : ℝ)) =
          Real.sqrt (((j : ℝ) + (1 : ℝ) / (2 : ℝ)) / (j : ℝ)) *
            ((1 : ℝ) / Real.sqrt (Real.pi * ((j : ℝ) + (1 : ℝ) / (2 : ℝ)))) := by
      have hnum_eq :
          ((j : ℝ) + (1 : ℝ) / (2 : ℝ)) / (j : ℝ) =
            (Real.pi * ((j : ℝ) + (1 : ℝ) / (2 : ℝ))) / (Real.pi * (j : ℝ)) :=
        (mul_div_mul_left ((j : ℝ) + (1 : ℝ) / (2 : ℝ)) (j : ℝ) (ne_of_gt hpi_pos)).symm
      rw [hnum_eq, Real.sqrt_div (by positivity)]
      have hne : Real.sqrt (Real.pi * ((j : ℝ) + (1 : ℝ) / (2 : ℝ))) ≠ 0 := by positivity
      field_simp [hne]
    calc
      (1 : ℝ) / Real.sqrt (Real.pi * (j : ℝ))
        = Real.sqrt (((j : ℝ) + (1 : ℝ) / (2 : ℝ)) / (j : ℝ)) *
            ((1 : ℝ) / Real.sqrt (Real.pi * ((j : ℝ) + (1 : ℝ) / (2 : ℝ)))) := h_id
      _ ≤ Real.sqrt ((1 : ℝ) + (1 : ℝ) / ((2 : ℝ) * (K : ℝ))) *
            centralBinomNorm j :=
          mul_le_mul (Real.sqrt_le_sqrt hratio) hwallis (by positivity) (by positivity)
  -- Compare with the full normalized central-binomial self-convolution.
  calc
    Finset.sum (Finset.Icc K (n - K))
        (fun (k : ℕ) => (1 : ℝ) / (Real.pi * Real.sqrt ((k : ℝ) * ((n - k : ℕ) : ℝ))))
      ≤ Finset.sum (Finset.Icc K (n - K))
          (fun (k : ℕ) =>
            ((1 : ℝ) + (1 : ℝ) / ((2 : ℝ) * (K : ℝ))) *
              (centralBinomNorm k * centralBinomNorm (n - k))) := by
        apply Finset.sum_le_sum
        intro k hk
        have hk_icc := Finset.mem_Icc.mp hk
        have hkK : K ≤ k := hk_icc.1
        have hnkK : K ≤ n - k := by omega
        rw [← invPiSqrtProd k (n - k)]
        have h1 := hfactor k hkK
        have h2 := hfactor (n - k) hnkK
        have hnonneg_r :
            (0 : ℝ) ≤ Real.sqrt ((1 : ℝ) + (1 : ℝ) / ((2 : ℝ) * (K : ℝ))) * centralBinomNorm k :=
          mul_nonneg (Real.sqrt_nonneg ((1 : ℝ) + (1 : ℝ) / ((2 : ℝ) * (K : ℝ))))
            (le_of_lt (centralBinomNormPos k))
        have hprod := mul_le_mul h1 h2 (by positivity) hnonneg_r
        have hsq :
            Real.sqrt ((1 : ℝ) + (1 : ℝ) / ((2 : ℝ) * (K : ℝ))) *
              Real.sqrt ((1 : ℝ) + (1 : ℝ) / ((2 : ℝ) * (K : ℝ))) =
            (1 : ℝ) + (1 : ℝ) / ((2 : ℝ) * (K : ℝ)) :=
          Real.mul_self_sqrt (by positivity)
        calc
          ((1 : ℝ) / Real.sqrt (Real.pi * (k : ℝ))) *
              ((1 : ℝ) / Real.sqrt (Real.pi * ((n - k : ℕ) : ℝ)))
            ≤ (Real.sqrt ((1 : ℝ) + (1 : ℝ) / ((2 : ℝ) * (K : ℝ))) * centralBinomNorm k) *
                (Real.sqrt ((1 : ℝ) + (1 : ℝ) / ((2 : ℝ) * (K : ℝ))) *
                  centralBinomNorm (n - k)) := hprod
          _ = (Real.sqrt ((1 : ℝ) + (1 : ℝ) / ((2 : ℝ) * (K : ℝ))) *
                Real.sqrt ((1 : ℝ) + (1 : ℝ) / ((2 : ℝ) * (K : ℝ)))) *
                (centralBinomNorm k * centralBinomNorm (n - k)) := by ring
          _ = ((1 : ℝ) + (1 : ℝ) / ((2 : ℝ) * (K : ℝ))) *
                (centralBinomNorm k * centralBinomNorm (n - k)) := by rw [hsq]
    _ = ((1 : ℝ) + (1 : ℝ) / ((2 : ℝ) * (K : ℝ))) *
          Finset.sum (Finset.Icc K (n - K))
            (fun (k : ℕ) => centralBinomNorm k * centralBinomNorm (n - k)) := by
        rw [← Finset.mul_sum]
    _ ≤ ((1 : ℝ) + (1 : ℝ) / ((2 : ℝ) * (K : ℝ))) *
          Finset.sum (Finset.range (n + 1))
            (fun (k : ℕ) => centralBinomNorm k * centralBinomNorm (n - k)) := by
        apply mul_le_mul_of_nonneg_left
        · apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro k hk
            simp only [Finset.mem_Icc] at hk
            simp only [Finset.mem_range]
            omega
          · intro k hk hnot
            exact mul_nonneg (le_of_lt (centralBinomNormPos k))
              (le_of_lt (centralBinomNormPos (n - k)))
        · positivity
    _ = (1 : ℝ) + (1 : ℝ) / ((2 : ℝ) * (K : ℝ)) := by
        rw [centralBinomNormSelfConv n, mul_one]

/-- For 0 < d < 1/2 and every natural number n with d * n >= 2, the normalized unit-scale weighted
convolution at n is bounded below by (log(d * n) / log n) * (1 - 2 / sqrt(pi * n) - (4 / pi) *
sqrt(d / (1 - d))). -/
theorem unitWeightedConvLowerBound :
    ∀ (d : ℝ), (0 : ℝ) < d → d < (1 : ℝ) / (2 : ℝ) → ∀ (n : ℕ), (2 : ℝ) ≤ d * (n : ℝ) →
      (Real.log (d * (n : ℝ)) / Real.log (n : ℝ)) * ((1 : ℝ) - (2 : ℝ) / Real.sqrt (Real.pi * (n : ℝ)) -
      ((4 : ℝ) / Real.pi) * Real.sqrt (d / ((1 : ℝ) - d))) ≤ unitWeightedConv n / Real.log (n : ℝ) := by
  intro d hd_pos hd_lt n hdn
  have hn_gt4 : (4 : ℝ) < (n : ℝ) := by nlinarith
  have hlogn_pos : (0 : ℝ) < Real.log (n : ℝ) := Real.log_pos (by linarith)
  have hlogdn_pos : (0 : ℝ) < Real.log (d * (n : ℝ)) := Real.log_pos (by linarith)
  -- Choose the cutoff m = floor(d * n).
  set m : ℕ := Nat.floor (d * (n : ℝ)) with hm_def
  have hm_le : (m : ℝ) ≤ d * (n : ℝ) := Nat.floor_le (by linarith)
  have hm_gt : d * (n : ℝ) < (m : ℝ) + 1 := Nat.lt_floor_add_one (d * (n : ℝ))
  have hm_ge2 : 2 ≤ m := Nat.le_floor hdn
  have hm_ge1 : 1 ≤ m := le_trans (by decide : 1 ≤ 2) hm_ge2
  have h2m_lt : 2 * m < n := by
    have hreal : ((2 * m : ℕ) : ℝ) < (n : ℝ) := by
      push_cast
      nlinarith
    exact Nat.cast_lt.mp hreal
  -- Drop nonnegative terms outside [m, n - m] and apply the Wallis upper bound on [m, n - m].
  have hmid_le :
      Real.log (d * (n : ℝ)) *
        Finset.sum (Finset.Icc m (n - m))
          (fun (k : ℕ) => centralBinomNorm k * centralBinomNorm (n - k)) ≤
      unitWeightedConv n := by
    unfold unitWeightedConv
    rw [Finset.mul_sum]
    calc
      Finset.sum (Finset.Icc m (n - m))
          (fun (k : ℕ) => Real.log (d * (n : ℝ)) * (centralBinomNorm k * centralBinomNorm (n - k)))
        ≤ Finset.sum (Finset.Icc m (n - m))
            (fun (k : ℕ) =>
              Real.sqrt (Real.log ((2 : ℝ) + (k : ℝ)) * Real.log ((2 : ℝ) + ((n - k : ℕ) : ℝ))) /
                (Real.pi * Real.sqrt ((k : ℝ) * ((n - k : ℕ) : ℝ)))) := by
          apply Finset.sum_le_sum
          intro k hk
          have hk_m : m ≤ k := (Finset.mem_Icc.mp hk).1
          have hnk_m : m ≤ n - k := by
            have hk_hi : k ≤ n - m := (Finset.mem_Icc.mp hk).2
            omega
          have hk1 : 1 ≤ k := le_trans hm_ge1 hk_m
          have hnk1 : 1 ≤ n - k := le_trans hm_ge1 hnk_m
          have hlog1 : Real.log (d * (n : ℝ)) ≤ Real.log ((2 : ℝ) + (k : ℝ)) := by
            apply Real.log_le_log (by linarith)
            have hkm : (m : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk_m
            linarith
          have hlog2 : Real.log (d * (n : ℝ)) ≤ Real.log ((2 : ℝ) + ((n - k : ℕ) : ℝ)) := by
            apply Real.log_le_log (by linarith)
            have hnkm : (m : ℝ) ≤ ((n - k : ℕ) : ℝ) := Nat.cast_le.mpr hnk_m
            linarith
          have hnum :
              Real.log (d * (n : ℝ)) ≤
                Real.sqrt (Real.log ((2 : ℝ) + (k : ℝ)) * Real.log ((2 : ℝ) + ((n - k : ℕ) : ℝ))) := by
            calc
              Real.log (d * (n : ℝ))
                = Real.sqrt (Real.log (d * (n : ℝ)) * Real.log (d * (n : ℝ))) :=
                  (Real.sqrt_mul_self (le_of_lt hlogdn_pos)).symm
              _ ≤ Real.sqrt (Real.log ((2 : ℝ) + (k : ℝ)) *
                    Real.log ((2 : ℝ) + ((n - k : ℕ) : ℝ))) :=
                  Real.sqrt_le_sqrt
                    (mul_le_mul hlog1 hlog2 (le_of_lt hlogdn_pos)
                      (le_trans (le_of_lt hlogdn_pos) hlog1))
          have hwallis :
              centralBinomNorm k * centralBinomNorm (n - k) ≤
                (1 : ℝ) / (Real.pi * Real.sqrt ((k : ℝ) * ((n - k : ℕ) : ℝ))) := by
            have h1 := (centralBinomNormWallisBounds k hk1).2
            have h2 := (centralBinomNormWallisBounds (n - k) hnk1).2
            rw [← invPiSqrtProd k (n - k)]
            exact mul_le_mul h1 h2 (le_of_lt (centralBinomNormPos (n - k))) (by positivity)
          have hcomb := mul_le_mul hnum hwallis
            (mul_nonneg (le_of_lt (centralBinomNormPos k)) (le_of_lt (centralBinomNormPos (n - k))))
            (Real.sqrt_nonneg (Real.log ((2 : ℝ) + (k : ℝ)) *
              Real.log ((2 : ℝ) + ((n - k : ℕ) : ℝ))))
          rw [mul_one_div] at hcomb
          exact hcomb
      _ ≤ Finset.sum (Finset.Icc (1 : ℕ) (n - 1))
            (fun (k : ℕ) =>
              Real.sqrt (Real.log ((2 : ℝ) + (k : ℝ)) * Real.log ((2 : ℝ) + ((n - k : ℕ) : ℝ))) /
                (Real.pi * Real.sqrt ((k : ℝ) * ((n - k : ℕ) : ℝ)))) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro k hk
            simp only [Finset.mem_Icc] at hk ⊢
            omega
          · intro k hk hnot
            exact div_nonneg
              (Real.sqrt_nonneg (Real.log ((2 : ℝ) + (k : ℝ)) *
                Real.log ((2 : ℝ) + ((n - k : ℕ) : ℝ))))
              (mul_nonneg (le_of_lt Real.pi_pos) (Real.sqrt_nonneg ((k : ℝ) * ((n - k : ℕ) : ℝ))))
  -- Combine the middle-sum identity with the tail bound and divide by log n > 0.
  have hpart := centralBinomNormMiddleIdentity n m h2m_lt
  have htail := centralBinomNormTailBound d hd_pos hd_lt n m hm_ge1 hm_le
  have h2tail :
      (2 : ℝ) * ((1 : ℝ) / Real.sqrt (Real.pi * (n : ℝ)) +
        ((2 : ℝ) / Real.pi) * Real.sqrt (d / ((1 : ℝ) - d))) =
      (2 : ℝ) / Real.sqrt (Real.pi * (n : ℝ)) +
        ((4 : ℝ) / Real.pi) * Real.sqrt (d / ((1 : ℝ) - d)) := by ring
  have hlow :
      (1 : ℝ) - (2 : ℝ) / Real.sqrt (Real.pi * (n : ℝ)) -
        ((4 : ℝ) / Real.pi) * Real.sqrt (d / ((1 : ℝ) - d)) ≤
      Finset.sum (Finset.Icc m (n - m))
        (fun (k : ℕ) => centralBinomNorm k * centralBinomNorm (n - k)) := by
    rw [hpart]
    linarith
  have hmul :
      Real.log (d * (n : ℝ)) *
        ((1 : ℝ) - (2 : ℝ) / Real.sqrt (Real.pi * (n : ℝ)) -
          ((4 : ℝ) / Real.pi) * Real.sqrt (d / ((1 : ℝ) - d))) ≤
      unitWeightedConv n :=
    le_trans (mul_le_mul_of_nonneg_left hlow (le_of_lt hlogdn_pos)) hmid_le
  have hdiv := div_le_div_of_nonneg_right hmul (le_of_lt hlogn_pos)
  simpa [mul_div_right_comm] using hdiv

/-- For positive integers K and n > 2K, the normalized unit-scale weighted convolution at n is
bounded above by (log(2 + n) / log n) * (1 + 1 / (2K) + 2K / (pi * sqrt(n - 1))). -/
theorem unitWeightedConvUpperBound :
    ∀ (K : ℕ), (1 : ℕ) ≤ K → ∀ (n : ℕ), (2 : ℕ) * K < n →
      unitWeightedConv n / Real.log (n : ℝ) ≤ (Real.log ((2 : ℝ) + (n : ℝ)) / Real.log (n : ℝ)) *
      ((1 : ℝ) + (1 : ℝ) / ((2 : ℝ) * (K : ℝ)) + ((2 : ℝ) * (K : ℝ)) / (Real.pi * Real.sqrt ((n : ℝ) -
      (1 : ℝ)))) := by
  intro K hK n hn
  have hlogn_pos : (0 : ℝ) < Real.log (n : ℝ) :=
    Real.log_pos (Nat.one_lt_cast.mpr (by omega))
  have hlog2n_nonneg : (0 : ℝ) ≤ Real.log ((2 : ℝ) + (n : ℝ)) := by
    have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    exact Real.log_nonneg (by linarith)
  -- Bound the logarithmic numerator in each summand by log(2 + n).
  have h_log_step :
      unitWeightedConv n ≤
        Real.log ((2 : ℝ) + (n : ℝ)) *
          Finset.sum (Finset.Icc (1 : ℕ) (n - 1))
            (fun (k : ℕ) => (1 : ℝ) / (Real.pi * Real.sqrt ((k : ℝ) * ((n - k : ℕ) : ℝ)))) := by
    unfold unitWeightedConv
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k hk
    have hk_le : k ≤ n := by
      have hk2 : k ≤ n - 1 := (Finset.mem_Icc.mp hk).2
      omega
    have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hnk_nonneg : (0 : ℝ) ≤ ((n - k : ℕ) : ℝ) := Nat.cast_nonneg (n - k)
    have h1 : Real.log ((2 : ℝ) + (k : ℝ)) ≤ Real.log ((2 : ℝ) + (n : ℝ)) := by
      apply Real.log_le_log (by positivity)
      have hkn : (k : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hk_le
      linarith
    have h2 : Real.log ((2 : ℝ) + ((n - k : ℕ) : ℝ)) ≤ Real.log ((2 : ℝ) + (n : ℝ)) := by
      apply Real.log_le_log (by positivity)
      have hnk : ((n - k : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (Nat.sub_le n k)
      linarith
    have hsqrt_le :
        Real.sqrt (Real.log ((2 : ℝ) + (k : ℝ)) * Real.log ((2 : ℝ) + ((n - k : ℕ) : ℝ))) ≤
          Real.log ((2 : ℝ) + (n : ℝ)) := by
      calc
        Real.sqrt (Real.log ((2 : ℝ) + (k : ℝ)) * Real.log ((2 : ℝ) + ((n - k : ℕ) : ℝ)))
          ≤ Real.sqrt (Real.log ((2 : ℝ) + (n : ℝ)) * Real.log ((2 : ℝ) + (n : ℝ))) :=
            Real.sqrt_le_sqrt
              (mul_le_mul h1 h2 (Real.log_nonneg (by linarith)) hlog2n_nonneg)
        _ = Real.log ((2 : ℝ) + (n : ℝ)) := Real.sqrt_mul_self hlog2n_nonneg
    have hden_nonneg : (0 : ℝ) ≤ Real.pi * Real.sqrt ((k : ℝ) * ((n - k : ℕ) : ℝ)) :=
      mul_nonneg (le_of_lt Real.pi_pos) (Real.sqrt_nonneg ((k : ℝ) * ((n - k : ℕ) : ℝ)))
    rw [mul_one_div]
    exact div_le_div_of_nonneg_right hsqrt_le hden_nonneg
  -- Partition {1, ..., n - 1} into lower tail, middle, and symmetric upper tail.
  have hunion :
      Finset.Icc (1 : ℕ) (n - 1) =
        (Finset.Icc (1 : ℕ) (K - 1) ∪ Finset.Icc K (n - K)) ∪ Finset.Icc (n - K + 1) (n - 1) := by
    ext k
    simp only [Finset.mem_union, Finset.mem_Icc]
    omega
  have hdisj1 : Disjoint (Finset.Icc (1 : ℕ) (K - 1)) (Finset.Icc K (n - K)) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [Finset.mem_Icc] at hk1 hk2
    omega
  have hdisj2 :
      Disjoint (Finset.Icc (1 : ℕ) (K - 1) ∪ Finset.Icc K (n - K))
        (Finset.Icc (n - K + 1) (n - 1)) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [Finset.mem_union, Finset.mem_Icc] at hk1
    simp only [Finset.mem_Icc] at hk2
    omega
  have hsym :
      Finset.sum (Finset.Icc (n - K + 1) (n - 1))
        (fun (k : ℕ) => (1 : ℝ) / (Real.pi * Real.sqrt ((k : ℝ) * ((n - k : ℕ) : ℝ)))) =
      Finset.sum (Finset.Icc (1 : ℕ) (K - 1))
        (fun (k : ℕ) => (1 : ℝ) / (Real.pi * Real.sqrt ((k : ℝ) * ((n - k : ℕ) : ℝ)))) := by
    apply Finset.sum_bij (fun (k : ℕ) (hk : k ∈ Finset.Icc (n - K + 1) (n - 1)) => n - k)
    · intro k hk
      simp only [Finset.mem_Icc] at hk ⊢
      omega
    · intro k1 hk1 k2 hk2 heq
      simp only [Finset.mem_Icc] at hk1 hk2
      omega
    · intro j hj
      have hj_icc := Finset.mem_Icc.mp hj
      have hmem : n - j ∈ Finset.Icc (n - K + 1) (n - 1) :=
        Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      exact ⟨n - j, hmem, by omega⟩
    · intro k hk
      simp only [Finset.mem_Icc] at hk
      have hsub : n - (n - k) = k := Nat.sub_sub_self (by omega)
      rw [hsub, mul_comm ((n - k : ℕ) : ℝ) (k : ℝ)]
  have hsum_bound :
      Finset.sum (Finset.Icc (1 : ℕ) (n - 1))
        (fun (k : ℕ) => (1 : ℝ) / (Real.pi * Real.sqrt ((k : ℝ) * ((n - k : ℕ) : ℝ)))) ≤
      (1 : ℝ) + (1 : ℝ) / ((2 : ℝ) * (K : ℝ)) +
        ((2 : ℝ) * (K : ℝ)) / (Real.pi * Real.sqrt ((n : ℝ) - (1 : ℝ))) := by
    rw [hunion, Finset.sum_union hdisj2, Finset.sum_union hdisj1, hsym]
    have hmid := invPiSqrtMiddleBound K hK n hn
    have htail := invPiSqrtTailBound K hK n hn
    have h2tail :
        (K : ℝ) / (Real.pi * Real.sqrt ((n : ℝ) - (1 : ℝ))) +
          (K : ℝ) / (Real.pi * Real.sqrt ((n : ℝ) - (1 : ℝ))) =
        ((2 : ℝ) * (K : ℝ)) / (Real.pi * Real.sqrt ((n : ℝ) - (1 : ℝ))) := by ring
    linarith
  have hcomb :
      unitWeightedConv n ≤
        Real.log ((2 : ℝ) + (n : ℝ)) *
          ((1 : ℝ) + (1 : ℝ) / ((2 : ℝ) * (K : ℝ)) +
            ((2 : ℝ) * (K : ℝ)) / (Real.pi * Real.sqrt ((n : ℝ) - (1 : ℝ)))) :=
    le_trans h_log_step (mul_le_mul_of_nonneg_left hsum_bound hlog2n_nonneg)
  have hdiv := div_le_div_of_nonneg_right hcomb (le_of_lt hlogn_pos)
  simpa [mul_div_right_comm] using hdiv

/-- For every positive real number e, the normalized unit-scale weighted convolution at n is
eventually strictly greater than 1 - e. -/
theorem unitWeightedConvEventuallyLower :
    ∀ (e : ℝ), (0 : ℝ) < e → ∃ (N : ℕ), ∀ (n : ℕ), N ≤ n →
      (1 : ℝ) - e < unitWeightedConv n / Real.log (n : ℝ) := by
  intro e he
  -- Choose d = min(1/8, (e / 4)^2) so (4 / pi) * sqrt(d / (1 - d)) < e / 2.
  set d : ℝ := min ((1 : ℝ) / (8 : ℝ)) ((e / (4 : ℝ)) ^ 2) with hd_def
  have hd_pos : (0 : ℝ) < d := lt_min (by norm_num) (sq_pos_of_pos (by linarith))
  have hd_le8 : d ≤ (1 : ℝ) / (8 : ℝ) := min_le_left ((1 : ℝ) / (8 : ℝ)) ((e / (4 : ℝ)) ^ 2)
  have hd_le_sq : d ≤ (e / (4 : ℝ)) ^ 2 := min_le_right ((1 : ℝ) / (8 : ℝ)) ((e / (4 : ℝ)) ^ 2)
  have hd_lt_half : d < (1 : ℝ) / (2 : ℝ) := by linarith
  have h_err_lt : ((4 : ℝ) / Real.pi) * Real.sqrt (d / ((1 : ℝ) - d)) < e / (2 : ℝ) := by
    have hfrac : d / ((1 : ℝ) - d) ≤ ((3 : ℝ) / (2 : ℝ) * (e / (4 : ℝ))) ^ 2 := by
      rw [div_le_iff₀ (by linarith)]
      have hsq_nonneg : (0 : ℝ) ≤ (e / (4 : ℝ)) ^ 2 := sq_nonneg (e / (4 : ℝ))
      nlinarith
    have hsqrt_le : Real.sqrt (d / ((1 : ℝ) - d)) ≤ (3 : ℝ) / (2 : ℝ) * (e / (4 : ℝ)) := by
      calc
        Real.sqrt (d / ((1 : ℝ) - d))
          ≤ Real.sqrt (((3 : ℝ) / (2 : ℝ) * (e / (4 : ℝ))) ^ 2) := Real.sqrt_le_sqrt hfrac
        _ = (3 : ℝ) / (2 : ℝ) * (e / (4 : ℝ)) := Real.sqrt_sq (by linarith)
    have h4pi : (4 : ℝ) / Real.pi < (4 : ℝ) / (3 : ℝ) := by
      have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
      rw [div_lt_div_iff₀ Real.pi_pos (by norm_num : (0 : ℝ) < 3)]
      linarith
    have hsqrt_pos : (0 : ℝ) < Real.sqrt (d / ((1 : ℝ) - d)) :=
      Real.sqrt_pos.mpr (div_pos hd_pos (by linarith))
    calc
      ((4 : ℝ) / Real.pi) * Real.sqrt (d / ((1 : ℝ) - d))
        < ((4 : ℝ) / (3 : ℝ)) * Real.sqrt (d / ((1 : ℝ) - d)) :=
          mul_lt_mul_of_pos_right h4pi hsqrt_pos
      _ ≤ ((4 : ℝ) / (3 : ℝ)) * ((3 : ℝ) / (2 : ℝ) * (e / (4 : ℝ))) :=
          mul_le_mul_of_nonneg_left hsqrt_le (by norm_num)
      _ = e / (2 : ℝ) := by ring
  -- Show the explicit lower envelope tends to 1 - (4 / pi) * sqrt(d / (1 - d)) > 1 - e.
  have h_sqrt_tail :
      Filter.Tendsto (fun (n : ℕ) => (2 : ℝ) / Real.sqrt (Real.pi * (n : ℝ)))
        Filter.atTop (nhds (0 : ℝ)) := by
    have hden : Filter.Tendsto (fun (n : ℕ) => Real.sqrt (Real.pi * (n : ℝ)))
        Filter.atTop Filter.atTop :=
      Real.tendsto_sqrt_atTop.comp
        (Filter.Tendsto.const_mul_atTop Real.pi_pos tendsto_natCast_atTop_atTop)
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hden).const_mul (2 : ℝ)
  have h_lower_lim :
      Filter.Tendsto
        (fun (n : ℕ) =>
          (Real.log (d * (n : ℝ)) / Real.log (n : ℝ)) *
            ((1 : ℝ) - (2 : ℝ) / Real.sqrt (Real.pi * (n : ℝ)) -
              ((4 : ℝ) / Real.pi) * Real.sqrt (d / ((1 : ℝ) - d))))
        Filter.atTop (nhds ((1 : ℝ) - ((4 : ℝ) / Real.pi) * Real.sqrt (d / ((1 : ℝ) - d)))) := by
    have hright : Filter.Tendsto
        (fun (n : ℕ) =>
          (1 : ℝ) - (2 : ℝ) / Real.sqrt (Real.pi * (n : ℝ)) -
            ((4 : ℝ) / Real.pi) * Real.sqrt (d / ((1 : ℝ) - d)))
        Filter.atTop (nhds ((1 : ℝ) - ((4 : ℝ) / Real.pi) * Real.sqrt (d / ((1 : ℝ) - d)))) := by
      have hsub : Filter.Tendsto (fun (n : ℕ) => (1 : ℝ) - (2 : ℝ) / Real.sqrt (Real.pi * (n : ℝ)))
          Filter.atTop (nhds (1 : ℝ)) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h_sqrt_tail
      simpa using hsub.sub
        (tendsto_const_nhds (x := ((4 : ℝ) / Real.pi) * Real.sqrt (d / ((1 : ℝ) - d))))
    simpa using (logScaleRatioTendstoOne d hd_pos).mul hright
  have hev : ∀ᶠ (n : ℕ) in Filter.atTop, (1 : ℝ) - e < unitWeightedConv n / Real.log (n : ℝ) := by
    have hgt := h_lower_lim.eventually
      (lt_mem_nhds (by linarith : (1 : ℝ) - e < (1 : ℝ) - ((4 : ℝ) / Real.pi) * Real.sqrt (d / ((1 : ℝ) - d))))
    have hdn_ev : ∀ᶠ (n : ℕ) in Filter.atTop, (2 : ℝ) ≤ d * (n : ℝ) := by
      have hlim := Filter.Tendsto.const_mul_atTop hd_pos
        (tendsto_natCast_atTop_atTop :
          Filter.Tendsto (fun (n : ℕ) => (n : ℝ)) Filter.atTop Filter.atTop)
      exact hlim.eventually (Filter.eventually_ge_atTop (2 : ℝ))
    filter_upwards [hdn_ev, hgt] with n hdn hgt_n
    exact lt_of_lt_of_le hgt_n (unitWeightedConvLowerBound d hd_pos hd_lt_half n hdn)
  exact Filter.eventually_atTop.mp hev

/-- For every positive real number e, the normalized unit-scale weighted convolution at n is
eventually strictly less than 1 + e. -/
theorem unitWeightedConvEventuallyUpper :
    ∀ (e : ℝ), (0 : ℝ) < e → ∃ (N : ℕ), ∀ (n : ℕ), N ≤ n →
      unitWeightedConv n / Real.log (n : ℝ) < (1 : ℝ) + e := by
  intro e he
  -- Choose K large enough that 1 / (2K) < e / 2.
  set K : ℕ := Nat.floor ((1 : ℝ) / e) + 1 with hK_def
  have hK_ge1 : 1 ≤ K := Nat.succ_le_succ (Nat.zero_le (Nat.floor ((1 : ℝ) / e)))
  have hK_gt : (1 : ℝ) / e < (K : ℝ) := by
    have hlt := Nat.lt_floor_add_one ((1 : ℝ) / e)
    simpa [hK_def] using hlt
  have h1_div_2K : (1 : ℝ) / ((2 : ℝ) * (K : ℝ)) < e / (2 : ℝ) := by
    have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK_ge1
    rw [div_lt_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
    rw [div_lt_iff₀ he] at hK_gt
    nlinarith
  -- Show the explicit upper envelope tends to 1 + 1 / (2K) < 1 + e.
  have h_tail_upper :
      Filter.Tendsto
        (fun (n : ℕ) => ((2 : ℝ) * (K : ℝ)) / (Real.pi * Real.sqrt ((n : ℝ) - (1 : ℝ))))
        Filter.atTop (nhds (0 : ℝ)) := by
    have hsub : Filter.Tendsto (fun (n : ℕ) => (n : ℝ) - (1 : ℝ)) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_add_const_right Filter.atTop (-(1 : ℝ)) tendsto_natCast_atTop_atTop
    have hden : Filter.Tendsto (fun (n : ℕ) => Real.pi * Real.sqrt ((n : ℝ) - (1 : ℝ)))
        Filter.atTop Filter.atTop :=
      Filter.Tendsto.const_mul_atTop Real.pi_pos (Real.tendsto_sqrt_atTop.comp hsub)
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hden).const_mul ((2 : ℝ) * (K : ℝ))
  have h_upper_lim :
      Filter.Tendsto
        (fun (n : ℕ) =>
          (Real.log ((2 : ℝ) + (n : ℝ)) / Real.log (n : ℝ)) *
            ((1 : ℝ) + (1 : ℝ) / ((2 : ℝ) * (K : ℝ)) +
              ((2 : ℝ) * (K : ℝ)) / (Real.pi * Real.sqrt ((n : ℝ) - (1 : ℝ)))))
        Filter.atTop (nhds ((1 : ℝ) + (1 : ℝ) / ((2 : ℝ) * (K : ℝ)))) := by
    have hright : Filter.Tendsto
        (fun (n : ℕ) =>
          (1 : ℝ) + (1 : ℝ) / ((2 : ℝ) * (K : ℝ)) +
            ((2 : ℝ) * (K : ℝ)) / (Real.pi * Real.sqrt ((n : ℝ) - (1 : ℝ))))
        Filter.atTop (nhds ((1 : ℝ) + (1 : ℝ) / ((2 : ℝ) * (K : ℝ)))) := by
      simpa using h_tail_upper.const_add ((1 : ℝ) + (1 : ℝ) / ((2 : ℝ) * (K : ℝ)))
    simpa using logShiftRatioTendstoOne.mul hright
  have hev : ∀ᶠ (n : ℕ) in Filter.atTop, unitWeightedConv n / Real.log (n : ℝ) < (1 : ℝ) + e := by
    have hlt := h_upper_lim.eventually
      (gt_mem_nhds (by linarith : (1 : ℝ) + (1 : ℝ) / ((2 : ℝ) * (K : ℝ)) < (1 : ℝ) + e))
    filter_upwards [Filter.eventually_gt_atTop (2 * K), hlt] with n hn hlt_n
    exact lt_of_le_of_lt (unitWeightedConvUpperBound K hK_ge1 n hn) hlt_n
  exact Filter.eventually_atTop.mp hev

/-- The unit-scale logarithmic weighted self-convolution at n divided by log(n) converges to 1 as n
tends to infinity. -/
theorem unitWeightedConvTendstoOne :
    Filter.Tendsto (fun (n : ℕ) => unitWeightedConv n / Real.log (n : ℝ)) Filter.atTop (nhds (1 : ℝ)) := by
  rw [Metric.tendsto_atTop]
  intro e he
  obtain ⟨N1, hN1⟩ := unitWeightedConvEventuallyUpper e he
  obtain ⟨N2, hN2⟩ := unitWeightedConvEventuallyLower e he
  use max N1 N2
  intro n hn
  have hhi := hN1 n (le_trans (le_max_left N1 N2) hn)
  have hlo := hN2 n (le_trans (le_max_right N1 N2) hn)
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- For any positive constant c and weight function w vanishing at 0 with w(x) = sqrt(c * log(2 + x)
/ (pi * x)) for x > 0, the antidiagonal self-convolution of w at n divided by log(n) converges to c.
-/
theorem weightedConvTendsto :
    ∀ (c : ℝ), (0 : ℝ) < c → ∀ (w : ℕ → ℝ), (w (0 : ℕ) = (0 : ℝ) ∧ (∀ (x : ℕ), (0 : ℕ) < x →
      w x = Real.sqrt ((c * Real.log ((2 : ℝ) + (x : ℝ))) / (Real.pi * (x : ℝ))))) →
      Filter.Tendsto (fun (n : ℕ) => (Finset.sum (Finset.HasAntidiagonal.antidiagonal n) (fun
      (p : Prod ℕ ℕ) => w (Prod.fst p) * w (Prod.snd p))) / Real.log (n : ℝ)) Filter.atTop (nhds c) :=
      by
  intro c hc w hw
  have hlim :
      Filter.Tendsto (fun (n : ℕ) => c * (unitWeightedConv n / Real.log (n : ℝ)))
        Filter.atTop (nhds c) := by
    simpa [mul_one] using unitWeightedConvTendstoOne.const_mul c
  apply hlim.congr'
  filter_upwards [Filter.eventually_ge_atTop (2 : ℕ)] with n hn
  rw [weightedAntidiagonalEq c hc w hw n hn, mul_div_assoc]

end Erdos66

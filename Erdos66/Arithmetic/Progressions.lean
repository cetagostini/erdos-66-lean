module

public import Erdos66.Arithmetic.Sums

/-! # A prime in a bounded multiplicative interval in a fixed progression -/

@[expose] public section

namespace Erdos66

/-- For any non-principal Dirichlet character χ modulo m + 1 and every natural number M, the partial
sum ∑_{n=1}^M χ(n) has norm at most m + 1. -/
theorem dirichletCharPartialSumBound :
    ∀ (m : ℕ) (χ : DirichletCharacter ℂ (m + 1)), χ ≠ (1 : DirichletCharacter ℂ (m + 1)) →
      ∀ (M : ℕ), norm (Finset.sum (Finset.Icc (1 : ℕ) M) (fun (n : ℕ) => χ (n : ZMod (m + 1)))) ≤
      ((m + 1 : ℕ) : ℝ) := by
  intro m χ hχ M
  -- Every complete block of m + 1 consecutive integers sums to ∑_{x : ZMod (m + 1)} χ x = 0.
  have hsum_zero :
      Finset.sum (Finset.univ : Finset (ZMod (m + 1))) (fun (x : ZMod (m + 1)) => χ x) = (0 : ℂ) :=
    MulChar.sum_eq_zero_of_ne_one hχ
  have hblock_zero : ∀ (k : ℕ),
      Finset.sum (Finset.Ioc k (k + (m + 1))) (fun (n : ℕ) => χ (n : ZMod (m + 1))) = (0 : ℂ) := by
    intro k
    rw [← hsum_zero]
    apply Finset.sum_nbij (fun (n : ℕ) => (n : ZMod (m + 1)))
    · intro n hn
      exact Finset.mem_univ (n : ZMod (m + 1))
    · intro n₁ hn₁ n₂ hn₂ heq
      rcases Finset.mem_Ioc.mp hn₁ with ⟨h1a, h1b⟩
      rcases Finset.mem_Ioc.mp hn₂ with ⟨h2a, h2b⟩
      have hmod : Nat.ModEq (m + 1) n₁ n₂ := (ZMod.natCast_eq_natCast_iff n₁ n₂ (m + 1)).mp heq
      have hsub1 : n₁ - (k + 1) < m + 1 := by omega
      have hsub2 : n₂ - (k + 1) < m + 1 := by omega
      have hmod' : Nat.ModEq (m + 1) (n₁ - (k + 1)) (n₂ - (k + 1)) := by
        have hadd1 : n₁ - (k + 1) + (k + 1) = n₁ := by omega
        have hadd2 : n₂ - (k + 1) + (k + 1) = n₂ := by omega
        exact Nat.ModEq.add_right_cancel' (k + 1) (by rw [hadd1, hadd2]; exact hmod)
      have heq_sub : n₁ - (k + 1) = n₂ - (k + 1) := by
        have h1 : (n₁ - (k + 1)) % (m + 1) = n₁ - (k + 1) := Nat.mod_eq_of_lt hsub1
        have h2 : (n₂ - (k + 1)) % (m + 1) = n₂ - (k + 1) := Nat.mod_eq_of_lt hsub2
        exact Eq.trans h1.symm (Eq.trans hmod' h2)
      omega
    · intro x hx
      let r : ℕ := (x - ((k + 1 : ℕ) : ZMod (m + 1))).val
      have hr : r < m + 1 := ZMod.val_lt (x - ((k + 1 : ℕ) : ZMod (m + 1)))
      use k + 1 + r
      constructor
      · exact Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
      · simp only [r, Nat.cast_add, ZMod.natCast_zmod_val]
        ring
    · intro n hn
      rfl
  -- Reduce M modulo m + 1 by strong induction and bound the remainder via ‖χ(n)‖ ≤ 1.
  induction M using Nat.strong_induction_on with
  | ind M ih =>
    by_cases hlt : M < m + 1
    · have h1 := norm_sum_le (Finset.Icc (1 : ℕ) M) (fun (n : ℕ) => χ (n : ZMod (m + 1)))
      have h2 :
          Finset.sum (Finset.Icc (1 : ℕ) M) (fun (n : ℕ) => norm (χ (n : ZMod (m + 1)))) ≤
            Finset.sum (Finset.Icc (1 : ℕ) M) (fun (n : ℕ) => (1 : ℝ)) :=
        Finset.sum_le_sum (fun (n : ℕ) (hn : n ∈ Finset.Icc (1 : ℕ) M) =>
          DirichletCharacter.norm_le_one χ (n : ZMod (m + 1)))
      rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one] at h2
      have hcard_le : M + 1 - 1 ≤ m + 1 := by omega
      have hcard_r : ((M + 1 - 1 : ℕ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast hcard_le
      exact le_trans h1 (le_trans h2 hcard_r)
    · let k : ℕ := M - (m + 1)
      have hkM : k + (m + 1) = M := by omega
      have hsplit : Finset.Icc (1 : ℕ) M = Finset.Icc (1 : ℕ) k ∪ Finset.Ioc k M := by
        ext n
        simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]
        omega
      have hdisj : Disjoint (Finset.Icc (1 : ℕ) k) (Finset.Ioc k M) := by
        rw [Finset.disjoint_left]
        intro n hn1 hn2
        rcases Finset.mem_Icc.mp hn1 with ⟨h1a, hle⟩
        rcases Finset.mem_Ioc.mp hn2 with ⟨hlt', h2b⟩
        omega
      rw [hsplit, Finset.sum_union hdisj, ← hkM, hblock_zero k, add_zero]
      exact ih k (by omega)

/-- Character orthogonality identity for the von Mangoldt function: for any a coprime to m + 1 and
any X : ℕ, φ(m + 1) times the sum of Λ(n) / n over 1 ≤ n ≤ X with n ≡ a (mod m + 1) equals ∑_χ
χ(a⁻¹) ∑_{n=1}^X χ(n) Λ(n) / n. -/
theorem dirichletCharOrthoVonMangoldt :
    ∀ (m : ℕ) (a : ℕ), Nat.Coprime a (m + 1) → ∀ (X : ℕ),
      ((Nat.totient (m + 1) : ℕ) : ℂ) * ((Finset.sum (Finset.filter (fun (n : ℕ) =>
      Nat.ModEq (m + 1) n a) (Finset.Icc (1 : ℕ) X)) (fun (n : ℕ) =>
      ArithmeticFunction.vonMangoldt n / (n : ℝ)) : ℝ) : ℂ) =
      Finset.sum (Finset.univ : Finset (DirichletCharacter ℂ (m + 1))) (fun (χ : DirichletCharacter ℂ
      (m + 1)) => χ (Inv.inv (a : ZMod (m + 1))) * Finset.sum (Finset.Icc (1 : ℕ) X) (fun (n : ℕ) =>
      χ (n : ZMod (m + 1)) * (((ArithmeticFunction.vonMangoldt n / (n : ℝ) : ℝ) : ℂ)))) := by
  intro m a ha X
  have hu : IsUnit (a : ZMod (m + 1)) := (ZMod.isUnit_iff_coprime a (m + 1)).mpr ha
  rw [Complex.ofReal_sum, Finset.mul_sum, Finset.sum_filter]
  -- Exchange the order of summation and apply Dirichlet character orthogonality modulo m + 1.
  have hswap :
      Finset.sum (Finset.univ : Finset (DirichletCharacter ℂ (m + 1)))
          (fun (χ : DirichletCharacter ℂ (m + 1)) =>
            χ (Inv.inv (a : ZMod (m + 1))) *
              Finset.sum (Finset.Icc (1 : ℕ) X)
                (fun (n : ℕ) => χ (n : ZMod (m + 1)) *
                  (((ArithmeticFunction.vonMangoldt n / (n : ℝ) : ℝ) : ℂ)))) =
        Finset.sum (Finset.Icc (1 : ℕ) X)
          (fun (n : ℕ) =>
            (Finset.sum (Finset.univ : Finset (DirichletCharacter ℂ (m + 1)))
              (fun (χ : DirichletCharacter ℂ (m + 1)) =>
                χ (Inv.inv (a : ZMod (m + 1))) * χ (n : ZMod (m + 1)))) *
              (((ArithmeticFunction.vonMangoldt n / (n : ℝ) : ℝ) : ℂ))) := by
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro n hn
    apply Finset.sum_congr rfl
    intro χ hχ
    ring
  rw [hswap]
  apply Finset.sum_congr rfl
  intro n hn
  rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ hu (n : ZMod (m + 1))]
  have hiff : ((a : ZMod (m + 1)) = (n : ZMod (m + 1))) ↔ Nat.ModEq (m + 1) n a := by
    rw [eq_comm, ZMod.natCast_eq_natCast_iff]
  by_cases hmod : Nat.ModEq (m + 1) n a
  · simp only [hmod, hiff.mpr hmod, ↓reduceIte]
  · simp only [hmod, show ¬ ((a : ZMod (m + 1)) = (n : ZMod (m + 1))) from
      fun (h : (a : ZMod (m + 1)) = (n : ZMod (m + 1))) => hmod (hiff.mp h), ↓reduceIte, zero_mul]

/-- An explicit modulus-dependent error constant for Mertens' First Theorem in reduced arithmetic
progressions modulo m + 1, combining the principal character error, the non-principal 1 / ‖L(1, χ)‖
bounds, and the higher prime-power bound. -/
noncomputable def mertensAPErrorBound : ℕ → ℝ :=
  fun (m : ℕ) => (((2 : ℝ) + Real.log ((m + 1 : ℕ) : ℝ)) + Finset.sum (Finset.erase
    (Finset.univ : Finset (DirichletCharacter ℂ (m + 1))) (1 : DirichletCharacter ℂ (m + 1))) (fun
    (χ : DirichletCharacter ℂ (m + 1)) => ((1 : ℝ) + (5 : ℝ) * ((m + 1 : ℕ) : ℝ)) / norm
    (DirichletCharacter.LFunction χ (1 : ℂ)))) / ((Nat.totient (m + 1) : ℕ) : ℝ) + (6 : ℝ)

/-- For any non-principal Dirichlet character χ modulo m + 1 and every natural number X, the sum
∑_{n=1}^X χ(n) (log n / n) has norm at most 1 + (m + 1). -/
theorem dirichletCharLogDivSumBound :
    ∀ (m : ℕ) (χ : DirichletCharacter ℂ (m + 1)), χ ≠ (1 : DirichletCharacter ℂ (m + 1)) →
      ∀ (X : ℕ), norm (Finset.sum (Finset.Icc (1 : ℕ) X) (fun (n : ℕ) =>
      χ (n : ZMod (m + 1)) * (((Real.log (n : ℝ) / (n : ℝ) : ℝ) : ℂ)))) ≤ (1 : ℝ) + ((m + 1 : ℕ) : ℝ) :=
      by
  intro m χ hχ X
  have hlog2 : Real.log (2 : ℝ) ≤ (1 : ℝ) := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < (2 : ℝ))
    linarith
  have hlog3 : Real.log (3 : ℝ) ≤ (3 : ℝ) / (2 : ℝ) := by
    have h32 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < (3 : ℝ) / (2 : ℝ))
    have hmul : Real.log (3 : ℝ) = Real.log (2 : ℝ) + Real.log ((3 : ℝ) / (2 : ℝ)) := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]
      norm_num
    linarith
  have hIcc2 :
      norm (Finset.sum (Finset.Icc (1 : ℕ) (2 : ℕ))
        (fun (n : ℕ) => χ (n : ZMod (m + 1)) * (((Real.log (n : ℝ) / (n : ℝ) : ℝ) : ℂ)))) ≤ (1 : ℝ) := by
    have hset : Finset.Icc (1 : ℕ) (2 : ℕ) = {1, 2} := by decide
    rw [hset, Finset.sum_pair (by omega : (1 : ℕ) ≠ 2)]
    simp only [Nat.cast_one, Real.log_one, zero_div, Complex.ofReal_zero, mul_zero, zero_add,
      Nat.cast_ofNat]
    have hlog2nn : (0 : ℝ) ≤ Real.log (2 : ℝ) := by simpa using natLogNonneg 2
    have hnn : (0 : ℝ) ≤ Real.log (2 : ℝ) / (2 : ℝ) := div_nonneg hlog2nn (by norm_num)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hnn]
    have hchi := DirichletCharacter.norm_le_one χ ((2 : ℕ) : ZMod (m + 1))
    have hle1 : norm (χ ((2 : ℕ) : ZMod (m + 1))) * (Real.log (2 : ℝ) / (2 : ℝ)) ≤
        (1 : ℝ) * (Real.log (2 : ℝ) / (2 : ℝ)) :=
      mul_le_mul_of_nonneg_right hchi hnn
    linarith
  -- Handle small X ≤ 2 directly, and split Icc 1 X = Icc 1 2 ∪ Ioc 2 X for X ≥ 3.
  by_cases hX0 : X = 0
  · subst hX0
    simp only [Finset.Icc_eq_empty (by omega : ¬ (1 ≤ 0)), Finset.sum_empty, norm_zero]
    positivity
  · by_cases hX1 : X = 1
    · subst hX1
      simp only [Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, Real.log_one,
        zero_div, Complex.ofReal_zero, mul_zero, norm_zero]
      positivity
    · by_cases hX2 : X = 2
      · subst hX2
        have hm_nn : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by positivity
        linarith
      · have hsplit : Finset.Icc (1 : ℕ) X = Finset.Icc (1 : ℕ) (2 : ℕ) ∪ Finset.Ioc (2 : ℕ) X := by
          ext n
          simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]
          omega
        have hdisj : Disjoint (Finset.Icc (1 : ℕ) (2 : ℕ)) (Finset.Ioc (2 : ℕ) X) := by
          rw [Finset.disjoint_left]
          intro n hn1 hn2
          rcases Finset.mem_Icc.mp hn1 with ⟨h1a, hle⟩
          rcases Finset.mem_Ioc.mp hn2 with ⟨hlt, h2b⟩
          omega
        rw [hsplit, Finset.sum_union hdisj]
        have htail := abelSummationBound
          (fun (n : ℕ) => χ (n : ZMod (m + 1)))
          (fun (n : ℕ) => Real.log (n : ℝ) / (n : ℝ))
          ((m + 1 : ℕ) : ℝ) 2 X
          (by positivity)
          (dirichletCharPartialSumBound m χ hχ)
          (div_nonneg (natLogNonneg 3) (by norm_num))
          (fun (k : ℕ) (hk : 2 + 1 ≤ k) =>
            ⟨div_nonneg (natLogNonneg (k + 1)) (by positivity), logDivNatAntitone k hk⟩)
          (by omega)
        have htri := norm_add_le
          (Finset.sum (Finset.Icc (1 : ℕ) (2 : ℕ))
            (fun (n : ℕ) => χ (n : ZMod (m + 1)) * (((Real.log (n : ℝ) / (n : ℝ) : ℝ) : ℂ))))
          (Finset.sum (Finset.Ioc (2 : ℕ) X)
            (fun (n : ℕ) => χ (n : ZMod (m + 1)) * (((Real.log (n : ℝ) / (n : ℝ) : ℝ) : ℂ))))
        have htail_le :
            (2 : ℝ) * ((m + 1 : ℕ) : ℝ) * (Real.log ((2 + 1 : ℕ) : ℝ) / ((2 + 1 : ℕ) : ℝ)) ≤
              ((m + 1 : ℕ) : ℝ) := by
          have h3eq : ((2 + 1 : ℕ) : ℝ) = (3 : ℝ) := by norm_num
          rw [h3eq]
          have hqnn : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by positivity
          nlinarith
        linarith

/-- For any non-principal Dirichlet character χ modulo m + 1, any real σ > 1, and any M : ℕ, the
tail of L(σ, χ) after the first M Dirichlet-series terms has norm at most 2 (m + 1) / (M + 1). -/
theorem dirichletLFunctionTailBoundGtOne :
    ∀ (m : ℕ) (χ : DirichletCharacter ℂ (m + 1)), χ ≠ (1 : DirichletCharacter ℂ (m + 1)) →
      ∀ (σ : ℝ), (1 : ℝ) < σ → ∀ (M : ℕ), norm (DirichletCharacter.LFunction χ (σ : ℂ) - Finset.sum
      (Finset.Icc (1 : ℕ) M) (fun (n : ℕ) => χ (n : ZMod (m + 1)) * (((((n : ℝ) ^ (-σ)) : ℝ) : ℂ)))) ≤
      ((2 : ℝ) * ((m + 1 : ℕ) : ℝ)) / ((M + 1 : ℕ) : ℝ) := by
  intro m χ hχ σ hσ M
  -- Identify L(σ, χ) with the convergent Dirichlet series and rewrite its partial sums over Icc 1 N.
  have hre : (1 : ℝ) < ((σ : ℂ)).re := by simpa using hσ
  have hlser := DirichletCharacter.LFunction_eq_LSeries χ hre
  have hsumm := DirichletCharacter.LSeriesSummable_of_one_lt_re χ hre
  have hhas : HasSum (LSeries.term (fun (n : ℕ) => χ (n : ZMod (m + 1))) (σ : ℂ))
      (DirichletCharacter.LFunction χ (σ : ℂ)) := by
    rw [hlser]
    exact hsumm.LSeriesHasSum
  have htend_range := hhas.tendsto_sum_nat
  have hsum_icc_eq : ∀ (N : ℕ),
      Finset.sum (Finset.range (N + 1))
          (LSeries.term (fun (n : ℕ) => χ (n : ZMod (m + 1))) (σ : ℂ)) =
        Finset.sum (Finset.Icc (1 : ℕ) N)
          (fun (n : ℕ) => χ (n : ZMod (m + 1)) * (((((n : ℝ) ^ (-σ)) : ℝ) : ℂ))) := by
    intro N
    rw [Finset.sum_range_succ', LSeries.term_zero, add_zero]
    apply Finset.sum_nbij (fun (k : ℕ) => k + 1)
    · intro k hk
      have hklt : k < N := Finset.mem_range.mp hk
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro k₁ hk₁ k₂ hk₂ heq
      dsimp only at heq
      omega
    · intro n hn
      rcases Finset.mem_Icc.mp hn with ⟨h1, h2⟩
      use n - 1
      constructor
      · exact Finset.mem_range.mpr (by omega)
      · dsimp only
        omega
    · intro k hk
      rw [LSeries.term_of_ne_zero (by omega : k + 1 ≠ 0)]
      have hpos : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by positivity
      rw [Real.rpow_neg hpos, Complex.ofReal_inv, Complex.ofReal_cpow hpos]
      simp [div_eq_mul_inv]
  have htend_N :
      Filter.Tendsto
        (fun (N : ℕ) => norm (Finset.sum (Finset.Icc (1 : ℕ) N)
            (fun (n : ℕ) => χ (n : ZMod (m + 1)) * (((((n : ℝ) ^ (-σ)) : ℝ) : ℂ))) -
          Finset.sum (Finset.Icc (1 : ℕ) M)
            (fun (n : ℕ) => χ (n : ZMod (m + 1)) * (((((n : ℝ) ^ (-σ)) : ℝ) : ℂ)))))
        Filter.atTop
        (nhds (norm (DirichletCharacter.LFunction χ (σ : ℂ) -
          Finset.sum (Finset.Icc (1 : ℕ) M)
            (fun (n : ℕ) => χ (n : ZMod (m + 1)) * (((((n : ℝ) ^ (-σ)) : ℝ) : ℂ)))))) := by
    have ht1 : Filter.Tendsto
        (fun (N : ℕ) => Finset.sum (Finset.Icc (1 : ℕ) N)
          (fun (n : ℕ) => χ (n : ZMod (m + 1)) * (((((n : ℝ) ^ (-σ)) : ℝ) : ℂ))))
        Filter.atTop (nhds (DirichletCharacter.LFunction χ (σ : ℂ))) := by
      have ht0 := htend_range.comp (Filter.tendsto_add_atTop_nat 1)
      exact ht0.congr (fun (N : ℕ) => hsum_icc_eq N)
    exact (ht1.sub_const (Finset.sum (Finset.Icc (1 : ℕ) M)
      (fun (n : ℕ) => χ (n : ZMod (m + 1)) * (((((n : ℝ) ^ (-σ)) : ℝ) : ℂ))))).norm
  -- Apply Abel summation uniformly for every N ≥ M and pass to the limit N → ∞.
  have hev : ∀ᶠ (N : ℕ) in Filter.atTop,
      norm (Finset.sum (Finset.Icc (1 : ℕ) N)
          (fun (n : ℕ) => χ (n : ZMod (m + 1)) * (((((n : ℝ) ^ (-σ)) : ℝ) : ℂ))) -
        Finset.sum (Finset.Icc (1 : ℕ) M)
          (fun (n : ℕ) => χ (n : ZMod (m + 1)) * (((((n : ℝ) ^ (-σ)) : ℝ) : ℂ)))) ≤
        ((2 : ℝ) * ((m + 1 : ℕ) : ℝ)) / ((M + 1 : ℕ) : ℝ) := by
    apply Filter.eventually_atTop.mpr
    use M
    intro N hMN
    have hsplit : Finset.Icc (1 : ℕ) N = Finset.Icc (1 : ℕ) M ∪ Finset.Ioc M N := by
      ext n
      simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]
      omega
    have hdisj : Disjoint (Finset.Icc (1 : ℕ) M) (Finset.Ioc M N) := by
      rw [Finset.disjoint_left]
      intro n hn1 hn2
      rcases Finset.mem_Icc.mp hn1 with ⟨h1a, hle⟩
      rcases Finset.mem_Ioc.mp hn2 with ⟨hlt, h2b⟩
      omega
    rw [hsplit, Finset.sum_union hdisj, add_sub_cancel_left]
    have habel := abelSummationBound
      (fun (n : ℕ) => χ (n : ZMod (m + 1)))
      (fun (n : ℕ) => (n : ℝ) ^ (-σ))
      ((m + 1 : ℕ) : ℝ) M N
      (by positivity)
      (dirichletCharPartialSumBound m χ hχ)
      (by positivity)
      (fun (k : ℕ) (hk : M + 1 ≤ k) => by
        constructor
        · positivity
        · apply Real.rpow_le_rpow_of_nonpos (by exact_mod_cast (by omega : 0 < k))
            (by exact_mod_cast Nat.le_succ k) (by linarith))
      hMN
    have hrpow_le : ((M + 1 : ℕ) : ℝ) ^ (-σ) ≤ (1 : ℝ) / ((M + 1 : ℕ) : ℝ) := by
      rw [Real.rpow_neg (by positivity), one_div]
      apply inv_anti₀ (by positivity)
      have h1le : (1 : ℝ) ≤ ((M + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ M + 1)
      calc
        ((M + 1 : ℕ) : ℝ) = ((M + 1 : ℕ) : ℝ) ^ (1 : ℝ) := (Real.rpow_one ((M + 1 : ℕ) : ℝ)).symm
        _ ≤ ((M + 1 : ℕ) : ℝ) ^ σ := Real.rpow_le_rpow_of_exponent_le h1le (le_of_lt hσ)
    have hqnn : (0 : ℝ) ≤ (2 : ℝ) * ((m + 1 : ℕ) : ℝ) := by positivity
    calc
      norm (Finset.sum (Finset.Ioc M N)
          (fun (k : ℕ) => χ (k : ZMod (m + 1)) * (((((k : ℝ) ^ (-σ)) : ℝ) : ℂ))))
        ≤ (2 : ℝ) * ((m + 1 : ℕ) : ℝ) * (((M + 1 : ℕ) : ℝ) ^ (-σ)) := habel
      _ ≤ (2 : ℝ) * ((m + 1 : ℕ) : ℝ) * ((1 : ℝ) / ((M + 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hrpow_le hqnn
      _ = ((2 : ℝ) * ((m + 1 : ℕ) : ℝ)) / ((M + 1 : ℕ) : ℝ) := by ring
  exact le_of_tendsto htend_N hev

/-- For any Dirichlet character χ modulo m + 1 and any natural number X, ∑_{n=1}^X χ(n) (log n / n)
equals ∑_{d=1}^X (χ(d) Λ(d) / d) ∑_{k=1}^{⌊X/d⌋} χ(k) / k. -/
theorem dirichletCharLogDivHyperbola :
    ∀ (m : ℕ) (χ : DirichletCharacter ℂ (m + 1)) (X : ℕ),
      Finset.sum (Finset.Icc (1 : ℕ) X) (fun (n : ℕ) => χ (n : ZMod (m + 1)) * (((Real.log (n : ℝ) /
      (n : ℝ) : ℝ) : ℂ))) = Finset.sum (Finset.Icc (1 : ℕ) X) (fun (d : ℕ) =>
      (χ (d : ZMod (m + 1)) * (((ArithmeticFunction.vonMangoldt d / (d : ℝ) : ℝ) : ℂ))) * Finset.sum
      (Finset.Icc (1 : ℕ) (X / d)) (fun (k : ℕ) => χ (k : ZMod (m + 1)) / ((k : ℝ) : ℂ))) := by
  intro m χ X
  -- Expand log n = ∑_{d ∣ n} Λ(d), factor χ(n) = χ(d) χ(n / d), and apply divisor hyperbola reindexing.
  have hexpand :
      Finset.sum (Finset.Icc (1 : ℕ) X)
          (fun (n : ℕ) => χ (n : ZMod (m + 1)) * (((Real.log (n : ℝ) / (n : ℝ) : ℝ) : ℂ))) =
        Finset.sum (Finset.Icc (1 : ℕ) X) (fun (n : ℕ) =>
          Finset.sum (Nat.divisors n) (fun (d : ℕ) =>
            (χ (d : ZMod (m + 1)) * (((ArithmeticFunction.vonMangoldt d / (d : ℝ) : ℝ) : ℂ))) *
              (χ ((n / d : ℕ) : ZMod (m + 1)) / (((n / d : ℕ) : ℝ) : ℂ)))) := by
    apply Finset.sum_congr rfl
    intro n hn
    rw [← ArithmeticFunction.vonMangoldt_sum, Finset.sum_div, Complex.ofReal_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d hd
    rcases Nat.mem_divisors.mp hd with ⟨hdn, hn0⟩
    have hmul_eq : d * (n / d) = n := Nat.mul_div_cancel' hdn
    have hchi_mul : χ (n : ZMod (m + 1)) =
        χ (d : ZMod (m + 1)) * χ ((n / d : ℕ) : ZMod (m + 1)) := by
      conv_lhs => rw [← hmul_eq]
      rw [Nat.cast_mul, map_mul]
    have hcast_mul : ((n : ℝ) : ℂ) = ((d : ℝ) : ℂ) * (((n / d : ℕ) : ℝ) : ℂ) := by
      exact_mod_cast hmul_eq.symm
    rw [hchi_mul, Complex.ofReal_div, Complex.ofReal_div, hcast_mul]
    ring
  rw [hexpand]
  have hreidx := divisorHyperbolaSumComplex X (fun (d : ℕ) (k : ℕ) =>
    (χ (d : ZMod (m + 1)) * (((ArithmeticFunction.vonMangoldt d / (d : ℝ) : ℝ) : ℂ))) *
      (χ (k : ZMod (m + 1)) / ((k : ℝ) : ℂ)))
  rw [hreidx]
  apply Finset.sum_congr rfl
  intro d hd
  rw [← Finset.mul_sum]

/-- For any non-principal Dirichlet character χ modulo m + 1 and every natural number M, the value
L(1, χ) differs from the M-th partial sum ∑_{n=1}^M χ(n) / n by at most 2 (m + 1) / (M + 1) in norm.
-/
theorem dirichletLFunctionTailBound :
    ∀ (m : ℕ) (χ : DirichletCharacter ℂ (m + 1)), χ ≠ (1 : DirichletCharacter ℂ (m + 1)) →
      ∀ (M : ℕ), norm (DirichletCharacter.LFunction χ (1 : ℂ) - Finset.sum (Finset.Icc (1 : ℕ) M) (fun
      (n : ℕ) => χ (n : ZMod (m + 1)) / ((n : ℝ) : ℂ))) ≤
      ((2 : ℝ) * ((m + 1 : ℕ) : ℝ)) / ((M + 1 : ℕ) : ℝ) := by
  intro m χ hχ M
  -- Pass σ_k = 1 + 1 / (k + 1) → 1⁺ in the uniform σ > 1 tail bound using continuity of L(·, χ) at 1.
  let seq : ℕ → ℝ := fun (k : ℕ) => (1 : ℝ) + (1 : ℝ) / ((k + 1 : ℕ) : ℝ)
  have hseq_gt : ∀ (k : ℕ), (1 : ℝ) < seq k := by
    intro k
    have hpos : (0 : ℝ) < (1 : ℝ) / ((k + 1 : ℕ) : ℝ) := by positivity
    linarith
  have hseq_tend : Filter.Tendsto seq Filter.atTop (nhds (1 : ℝ)) := by
    have hinv : Filter.Tendsto (fun (k : ℕ) => (1 : ℝ) / ((k + 1 : ℕ) : ℝ)) Filter.atTop (nhds (0 : ℝ)) := by
      have h0 := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      exact h0.congr (fun (k : ℕ) => by push_cast; rfl)
    simpa [seq] using (tendsto_const_nhds (x := (1 : ℝ))).add hinv
  have hL_cont : ContinuousAt (fun (σ : ℝ) => DirichletCharacter.LFunction χ (σ : ℂ)) (1 : ℝ) := by
    have hdiff : DifferentiableAt ℂ (DirichletCharacter.LFunction χ) ((1 : ℝ) : ℂ) := by
      simpa using DirichletCharacter.differentiableAt_LFunction χ (1 : ℂ) (Or.inr hχ)
    exact hdiff.continuousAt.comp Complex.continuous_ofReal.continuousAt
  have hL_tend : Filter.Tendsto (fun (k : ℕ) => DirichletCharacter.LFunction χ ((seq k : ℝ) : ℂ))
      Filter.atTop (nhds (DirichletCharacter.LFunction χ (1 : ℂ))) := by
    simpa only [Function.comp_def, Complex.ofReal_one] using hL_cont.tendsto.comp hseq_tend
  have hterm : ∀ (n : ℕ), n ∈ Finset.Icc (1 : ℕ) M →
      Filter.Tendsto (fun (k : ℕ) => χ (n : ZMod (m + 1)) * (((((n : ℝ) ^ (-(seq k))) : ℝ) : ℂ)))
        Filter.atTop (nhds (χ (n : ZMod (m + 1)) / ((n : ℝ) : ℂ))) := by
    intro n hn
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
    have hpow_cont : ContinuousAt (fun (σ : ℝ) => (n : ℝ) ^ (-σ)) (1 : ℝ) :=
      ContinuousAt.rpow continuousAt_const continuousAt_neg (Or.inl (ne_of_gt hnpos))
    have hpow_tend : Filter.Tendsto (fun (k : ℕ) => (n : ℝ) ^ (-(seq k)))
        Filter.atTop (nhds ((n : ℝ) ^ (-(1 : ℝ)))) :=
      hpow_cont.tendsto.comp hseq_tend
    have hterm_tend :=
      (tendsto_const_nhds (x := χ (n : ZMod (m + 1)))).mul
        (Complex.continuous_ofReal.continuousAt.tendsto.comp hpow_tend)
    have hlim : χ (n : ZMod (m + 1)) * (((((n : ℝ) ^ (-(1 : ℝ))) : ℝ) : ℂ)) =
        χ (n : ZMod (m + 1)) / ((n : ℝ) : ℂ) := by
      rw [Real.rpow_neg_one, Complex.ofReal_inv, div_eq_mul_inv]
    simpa [hlim] using hterm_tend
  have hsum_tend : ∀ (s : Finset ℕ),
      (∀ (n : ℕ), n ∈ s →
        Filter.Tendsto (fun (k : ℕ) => χ (n : ZMod (m + 1)) * (((((n : ℝ) ^ (-(seq k))) : ℝ) : ℂ)))
          Filter.atTop (nhds (χ (n : ZMod (m + 1)) / ((n : ℝ) : ℂ)))) →
      Filter.Tendsto
        (fun (k : ℕ) => Finset.sum s
          (fun (n : ℕ) => χ (n : ZMod (m + 1)) * (((((n : ℝ) ^ (-(seq k))) : ℝ) : ℂ))))
        Filter.atTop
        (nhds (Finset.sum s (fun (n : ℕ) => χ (n : ZMod (m + 1)) / ((n : ℝ) : ℂ)))) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty =>
      intro hmem
      simp
    | insert a s ha ih =>
      intro hmem
      have ha_tend := hmem a (Finset.mem_insert_self a s)
      have hs_tend := ih (fun (n : ℕ) (hn : n ∈ s) => hmem n (Finset.mem_insert_of_mem hn))
      simpa [Finset.sum_insert ha] using ha_tend.add hs_tend
  have hfin_tend := hsum_tend (Finset.Icc (1 : ℕ) M) hterm
  have hnorm_tend := (hL_tend.sub hfin_tend).norm
  exact le_of_tendsto hnorm_tend
    (Filter.Eventually.of_forall (fun (k : ℕ) =>
      dirichletLFunctionTailBoundGtOne m χ hχ (seq k) (hseq_gt k) M))

/-- For any non-principal Dirichlet character χ modulo m + 1 and every integer X ≥ 1, the sum
∑_{d=1}^X χ(d) Λ(d) / d is uniformly bounded in norm by (1 + 5 (m + 1)) / ‖L(1, χ)‖. -/
theorem dirichletCharVonMangoldtSumBound :
    ∀ (m : ℕ) (χ : DirichletCharacter ℂ (m + 1)), χ ≠ (1 : DirichletCharacter ℂ (m + 1)) →
      ∀ (X : ℕ), (1 : ℕ) ≤ X → norm (Finset.sum (Finset.Icc (1 : ℕ) X) (fun (d : ℕ) =>
      χ (d : ZMod (m + 1)) * (((ArithmeticFunction.vonMangoldt d / (d : ℝ) : ℝ) : ℂ)))) ≤
      ((1 : ℝ) + (5 : ℝ) * ((m + 1 : ℕ) : ℝ)) / norm (DirichletCharacter.LFunction χ (1 : ℂ)) := by
  intro m χ hχ X hX
  let L : ℂ := DirichletCharacter.LFunction χ (1 : ℂ)
  let Lpart : ℕ → ℂ := fun (M : ℕ) =>
    Finset.sum (Finset.Icc (1 : ℕ) M) (fun (k : ℕ) => χ (k : ZMod (m + 1)) / ((k : ℝ) : ℂ))
  let S : ℂ := Finset.sum (Finset.Icc (1 : ℕ) X)
    (fun (d : ℕ) => χ (d : ZMod (m + 1)) * (((ArithmeticFunction.vonMangoldt d / (d : ℝ) : ℝ) : ℂ)))
  let T : ℂ := Finset.sum (Finset.Icc (1 : ℕ) X)
    (fun (n : ℕ) => χ (n : ZMod (m + 1)) * (((Real.log (n : ℝ) / (n : ℝ) : ℝ) : ℂ)))
  -- Substitute Lpart(X / d) = L - (L - Lpart(X / d)) in the hyperbola identity to isolate L * S.
  have hLS :
      L * S = T + Finset.sum (Finset.Icc (1 : ℕ) X)
        (fun (d : ℕ) =>
          (χ (d : ZMod (m + 1)) * (((ArithmeticFunction.vonMangoldt d / (d : ℝ) : ℝ) : ℂ))) *
            (L - Lpart (X / d))) := by
    rw [show T = Finset.sum (Finset.Icc (1 : ℕ) X)
          (fun (d : ℕ) =>
            (χ (d : ZMod (m + 1)) * (((ArithmeticFunction.vonMangoldt d / (d : ℝ) : ℝ) : ℂ))) *
              Lpart (X / d)) from dirichletCharLogDivHyperbola m χ X]
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d hd
    ring
  -- Bound the tail error sum by 4 * (m + 1) using the L(1, χ) tail bound and Chebyshev's bound.
  have herr :
      norm (Finset.sum (Finset.Icc (1 : ℕ) X)
          (fun (d : ℕ) =>
            (χ (d : ZMod (m + 1)) * (((ArithmeticFunction.vonMangoldt d / (d : ℝ) : ℝ) : ℂ))) *
              (L - Lpart (X / d)))) ≤
        (4 : ℝ) * ((m + 1 : ℕ) : ℝ) := by
    have h1 := norm_sum_le (Finset.Icc (1 : ℕ) X) (fun (d : ℕ) =>
      (χ (d : ZMod (m + 1)) * (((ArithmeticFunction.vonMangoldt d / (d : ℝ) : ℝ) : ℂ))) *
        (L - Lpart (X / d)))
    have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX
    have h2 :
        Finset.sum (Finset.Icc (1 : ℕ) X)
            (fun (d : ℕ) => norm ((χ (d : ZMod (m + 1)) *
              (((ArithmeticFunction.vonMangoldt d / (d : ℝ) : ℝ) : ℂ))) * (L - Lpart (X / d)))) ≤
          Finset.sum (Finset.Icc (1 : ℕ) X)
            (fun (d : ℕ) => (((2 : ℝ) * ((m + 1 : ℕ) : ℝ)) / (X : ℝ)) *
              ArithmeticFunction.vonMangoldt d) := by
      apply Finset.sum_le_sum
      intro d hd
      have h1d : 1 ≤ d := (Finset.mem_Icc.mp hd).1
      have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast h1d
      have hdiv_lt : X < d * (X / d + 1) := by
        have hdiv := Nat.div_add_mod X d
        have hmod := Nat.mod_lt X (by omega : 0 < d)
        nlinarith
      have hinv_le : (1 : ℝ) / ((X / d + 1 : ℕ) : ℝ) ≤ (d : ℝ) / (X : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) hXpos]
        have hle : (X : ℝ) ≤ (d : ℝ) * ((X / d + 1 : ℕ) : ℝ) := by
          exact_mod_cast le_of_lt hdiv_lt
        linarith
      have htail := dirichletLFunctionTailBound m χ hχ (X / d)
      have hchi := DirichletCharacter.norm_le_one χ (d : ZMod (m + 1))
      have hlam_nn : (0 : ℝ) ≤ ArithmeticFunction.vonMangoldt d / (d : ℝ) :=
        div_nonneg ArithmeticFunction.vonMangoldt_nonneg (le_of_lt hdpos)
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hlam_nn]
      have hstep_chi : norm (χ (d : ZMod (m + 1))) * (ArithmeticFunction.vonMangoldt d / (d : ℝ)) ≤
          ArithmeticFunction.vonMangoldt d / (d : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_right hchi hlam_nn
        linarith
      have hstep_tail : norm (L - Lpart (X / d)) ≤
          ((2 : ℝ) * ((m + 1 : ℕ) : ℝ)) * ((d : ℝ) / (X : ℝ)) := by
        have hqnn : (0 : ℝ) ≤ (2 : ℝ) * ((m + 1 : ℕ) : ℝ) := by positivity
        calc
          norm (L - Lpart (X / d))
            ≤ ((2 : ℝ) * ((m + 1 : ℕ) : ℝ)) / ((X / d + 1 : ℕ) : ℝ) := htail
          _ = ((2 : ℝ) * ((m + 1 : ℕ) : ℝ)) * ((1 : ℝ) / ((X / d + 1 : ℕ) : ℝ)) := by ring
          _ ≤ ((2 : ℝ) * ((m + 1 : ℕ) : ℝ)) * ((d : ℝ) / (X : ℝ)) :=
              mul_le_mul_of_nonneg_left hinv_le hqnn
      have hmul := mul_le_mul hstep_chi hstep_tail (norm_nonneg (L - Lpart (X / d))) hlam_nn
      have hsimp :
          (ArithmeticFunction.vonMangoldt d / (d : ℝ)) *
              (((2 : ℝ) * ((m + 1 : ℕ) : ℝ)) * ((d : ℝ) / (X : ℝ))) =
            (((2 : ℝ) * ((m + 1 : ℕ) : ℝ)) / (X : ℝ)) * ArithmeticFunction.vonMangoldt d := by
        field_simp [ne_of_gt hdpos, ne_of_gt hXpos]
      linarith
    rw [← Finset.mul_sum] at h2
    have hpsi := chebyshevPsiUpperBound X
    have hlog2 : Real.log (2 : ℝ) ≤ (1 : ℝ) := by
      have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < (2 : ℝ))
      linarith
    have hpsi2 : chebyshevPsi X ≤ (2 : ℝ) * (X : ℝ) := by nlinarith
    have hfac_nn : (0 : ℝ) ≤ ((2 : ℝ) * ((m + 1 : ℕ) : ℝ)) / (X : ℝ) := by positivity
    have h3 :
        (((2 : ℝ) * ((m + 1 : ℕ) : ℝ)) / (X : ℝ)) * chebyshevPsi X ≤
          (4 : ℝ) * ((m + 1 : ℕ) : ℝ) := by
      calc
        (((2 : ℝ) * ((m + 1 : ℕ) : ℝ)) / (X : ℝ)) * chebyshevPsi X
          ≤ (((2 : ℝ) * ((m + 1 : ℕ) : ℝ)) / (X : ℝ)) * ((2 : ℝ) * (X : ℝ)) :=
            mul_le_mul_of_nonneg_left hpsi2 hfac_nn
        _ = (4 : ℝ) * ((m + 1 : ℕ) : ℝ) := by
            field_simp [ne_of_gt hXpos]
            ring
    exact le_trans h1 (le_trans h2 h3)
  -- Divide by ‖L(1, χ)‖ > 0 using Mathlib's nonvanishing theorem L(1, χ) ≠ 0.
  have hLne : L ≠ (0 : ℂ) :=
    DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) (by simp)
  have hLpos : (0 : ℝ) < norm L := norm_pos_iff.mpr hLne
  have hT_bd : norm T ≤ (1 : ℝ) + ((m + 1 : ℕ) : ℝ) := dirichletCharLogDivSumBound m χ hχ X
  have hLS_bd : norm (L * S) ≤ (1 : ℝ) + (5 : ℝ) * ((m + 1 : ℕ) : ℝ) := by
    rw [hLS]
    have htri := norm_add_le T
      (Finset.sum (Finset.Icc (1 : ℕ) X)
        (fun (d : ℕ) =>
          (χ (d : ZMod (m + 1)) * (((ArithmeticFunction.vonMangoldt d / (d : ℝ) : ℝ) : ℂ))) *
            (L - Lpart (X / d))))
    linarith
  rw [norm_mul] at hLS_bd
  rw [le_div_iff₀ hLpos]
  linarith

/-- For the principal Dirichlet character χ₀ modulo m + 1 and every integer X ≥ 1, the weighted sum
∑_{n=1}^X χ₀(n) Λ(n) / n differs from log X by at most 2 + log(m + 1) in norm. -/
theorem mertensPrincipalCharBound :
    ∀ (m : ℕ) (X : ℕ), (1 : ℕ) ≤ X → norm (Finset.sum (Finset.Icc (1 : ℕ) X) (fun (n : ℕ) =>
      ((1 : DirichletCharacter ℂ (m + 1)) (n : ZMod (m + 1))) * (((ArithmeticFunction.vonMangoldt n /
      (n : ℝ) : ℝ) : ℂ))) - ((Real.log (X : ℝ) : ℝ) : ℂ)) ≤ (2 : ℝ) + Real.log ((m + 1 : ℕ) : ℝ) := by
  intro m X hX
  -- Rewrite the principal character sum as the real filtered sum over n coprime to m + 1.
  have hsum_eq :
      Finset.sum (Finset.Icc (1 : ℕ) X)
          (fun (n : ℕ) => ((1 : DirichletCharacter ℂ (m + 1)) (n : ZMod (m + 1))) *
            (((ArithmeticFunction.vonMangoldt n / (n : ℝ) : ℝ) : ℂ))) =
        ((Finset.sum (Finset.filter (fun (n : ℕ) => Nat.Coprime n (m + 1)) (Finset.Icc (1 : ℕ) X))
          (fun (n : ℕ) => ArithmeticFunction.vonMangoldt n / (n : ℝ)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro n hn
    by_cases hc : Nat.Coprime n (m + 1)
    · have hu : IsUnit (n : ZMod (m + 1)) := (ZMod.isUnit_iff_coprime n (m + 1)).mpr hc
      rw [MulChar.one_apply hu, one_mul]
      simp [hc]
    · have hnu : ¬ IsUnit (n : ZMod (m + 1)) := by
        rwa [ZMod.isUnit_iff_coprime]
      rw [MulChar.map_nonunit (1 : DirichletCharacter ℂ (m + 1)) hnu, zero_mul]
      simp [hc]
  rw [hsum_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  -- Split the full sum over Icc 1 X into coprime and non-coprime parts.
  have hsplit := Finset.sum_filter_add_sum_filter_not
    (Finset.Icc (1 : ℕ) X)
    (fun (n : ℕ) => Nat.Coprime n (m + 1))
    (fun (n : ℕ) => ArithmeticFunction.vonMangoldt n / (n : ℝ))
  have hrew :
      Finset.sum (Finset.filter (fun (n : ℕ) => Nat.Coprime n (m + 1)) (Finset.Icc (1 : ℕ) X))
          (fun (n : ℕ) => ArithmeticFunction.vonMangoldt n / (n : ℝ)) - Real.log (X : ℝ) =
        (Finset.sum (Finset.Icc (1 : ℕ) X)
          (fun (n : ℕ) => ArithmeticFunction.vonMangoldt n / (n : ℝ)) - Real.log (X : ℝ)) -
        Finset.sum (Finset.filter (fun (n : ℕ) => ¬ Nat.Coprime n (m + 1)) (Finset.Icc (1 : ℕ) X))
          (fun (n : ℕ) => ArithmeticFunction.vonMangoldt n / (n : ℝ)) := by
    linarith
  rw [hrew]
  have hnoncop_nonneg :
      (0 : ℝ) ≤ Finset.sum (Finset.filter (fun (n : ℕ) => ¬ Nat.Coprime n (m + 1)) (Finset.Icc (1 : ℕ) X))
        (fun (n : ℕ) => ArithmeticFunction.vonMangoldt n / (n : ℝ)) :=
    Finset.sum_nonneg (fun (n : ℕ) (hn : n ∈ Finset.filter (fun (k : ℕ) => ¬ Nat.Coprime k (m + 1)) (Finset.Icc (1 : ℕ) X)) =>
      div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg n))
  have h1 := mertensFirstUnrestricted X hX
  have h2 := vonMangoldtNonCoprimeSumLe (m + 1) (by omega) X
  have htri := abs_sub
    (Finset.sum (Finset.Icc (1 : ℕ) X)
      (fun (n : ℕ) => ArithmeticFunction.vonMangoldt n / (n : ℝ)) - Real.log (X : ℝ))
    (Finset.sum (Finset.filter (fun (n : ℕ) => ¬ Nat.Coprime n (m + 1)) (Finset.Icc (1 : ℕ) X))
      (fun (n : ℕ) => ArithmeticFunction.vonMangoldt n / (n : ℝ)))
  rw [abs_of_nonneg hnoncop_nonneg] at htri
  linarith

/-- For any a coprime to m + 1 and any integer X ≥ 1, the sum of Λ(n) / n over 1 ≤ n ≤ X with n ≡ a
(mod m + 1) differs from log X / φ(m + 1) by at most mertensAPErrorBound m - 6. -/
theorem mertensAPVonMangoldtBound :
    ∀ (m : ℕ) (a : ℕ), Nat.Coprime a (m + 1) → ∀ (X : ℕ), (1 : ℕ) ≤ X →
      abs (Finset.sum (Finset.filter (fun (n : ℕ) => Nat.ModEq (m + 1) n a) (Finset.Icc (1 : ℕ) X)) (fun
      (n : ℕ) => ArithmeticFunction.vonMangoldt n / (n : ℝ)) - Real.log (X : ℝ) / ((Nat.totient
      (m + 1) : ℕ) : ℝ)) ≤ mertensAPErrorBound m - (6 : ℝ) := by
  intro m a ha X hX
  have hphi_pos : (0 : ℝ) < ((Nat.totient (m + 1) : ℕ) : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.succ_pos m)
  have hu : IsUnit (a : ZMod (m + 1)) := (ZMod.isUnit_iff_coprime a (m + 1)).mpr ha
  have hu_inv : IsUnit (Inv.inv (a : ZMod (m + 1))) := by
    have hmul : (a : ZMod (m + 1)) * Inv.inv (a : ZMod (m + 1)) = 1 :=
      ZMod.mul_inv_of_unit (a : ZMod (m + 1)) hu
    exact ⟨⟨Inv.inv (a : ZMod (m + 1)), (a : ZMod (m + 1)), by rw [mul_comm]; exact hmul, hmul⟩, rfl⟩
  -- Separate the principal character χ = 1 from the non-principal characters in the orthogonality identity.
  have hsplit_char :
      ((Nat.totient (m + 1) : ℕ) : ℂ) *
          ((Finset.sum (Finset.filter (fun (n : ℕ) => Nat.ModEq (m + 1) n a) (Finset.Icc (1 : ℕ) X))
            (fun (n : ℕ) => ArithmeticFunction.vonMangoldt n / (n : ℝ)) : ℝ) : ℂ) -
        ((Real.log (X : ℝ) : ℝ) : ℂ) =
        (Finset.sum (Finset.Icc (1 : ℕ) X)
            (fun (n : ℕ) => ((1 : DirichletCharacter ℂ (m + 1)) (n : ZMod (m + 1))) *
              (((ArithmeticFunction.vonMangoldt n / (n : ℝ) : ℝ) : ℂ))) -
          ((Real.log (X : ℝ) : ℝ) : ℂ)) +
        Finset.sum
          (Finset.erase (Finset.univ : Finset (DirichletCharacter ℂ (m + 1)))
            (1 : DirichletCharacter ℂ (m + 1)))
          (fun (χ : DirichletCharacter ℂ (m + 1)) =>
            χ (Inv.inv (a : ZMod (m + 1))) *
              Finset.sum (Finset.Icc (1 : ℕ) X)
                (fun (n : ℕ) => χ (n : ZMod (m + 1)) *
                  (((ArithmeticFunction.vonMangoldt n / (n : ℝ) : ℝ) : ℂ)))) := by
    rw [dirichletCharOrthoVonMangoldt m a ha X]
    rw [← Finset.add_sum_erase (Finset.univ : Finset (DirichletCharacter ℂ (m + 1)))
        (fun (χ : DirichletCharacter ℂ (m + 1)) =>
          χ (Inv.inv (a : ZMod (m + 1))) *
            Finset.sum (Finset.Icc (1 : ℕ) X)
              (fun (n : ℕ) => χ (n : ZMod (m + 1)) *
                (((ArithmeticFunction.vonMangoldt n / (n : ℝ) : ℝ) : ℂ))))
        (Finset.mem_univ (1 : DirichletCharacter ℂ (m + 1)))]
    rw [MulChar.one_apply hu_inv, one_mul]
    ring
  have hnorm_lhs :
      norm (((Nat.totient (m + 1) : ℕ) : ℂ) *
          ((Finset.sum (Finset.filter (fun (n : ℕ) => Nat.ModEq (m + 1) n a) (Finset.Icc (1 : ℕ) X))
            (fun (n : ℕ) => ArithmeticFunction.vonMangoldt n / (n : ℝ)) : ℝ) : ℂ) -
        ((Real.log (X : ℝ) : ℝ) : ℂ)) =
        ((Nat.totient (m + 1) : ℕ) : ℝ) *
          abs (Finset.sum (Finset.filter (fun (n : ℕ) => Nat.ModEq (m + 1) n a) (Finset.Icc (1 : ℕ) X))
              (fun (n : ℕ) => ArithmeticFunction.vonMangoldt n / (n : ℝ)) -
            Real.log (X : ℝ) / ((Nat.totient (m + 1) : ℕ) : ℝ)) := by
    have hcast :
        ((Nat.totient (m + 1) : ℕ) : ℂ) *
            ((Finset.sum (Finset.filter (fun (n : ℕ) => Nat.ModEq (m + 1) n a) (Finset.Icc (1 : ℕ) X))
              (fun (n : ℕ) => ArithmeticFunction.vonMangoldt n / (n : ℝ)) : ℝ) : ℂ) -
          ((Real.log (X : ℝ) : ℝ) : ℂ) =
          ((((Nat.totient (m + 1) : ℕ) : ℝ) *
            (Finset.sum (Finset.filter (fun (n : ℕ) => Nat.ModEq (m + 1) n a) (Finset.Icc (1 : ℕ) X))
                (fun (n : ℕ) => ArithmeticFunction.vonMangoldt n / (n : ℝ)) -
              Real.log (X : ℝ) / ((Nat.totient (m + 1) : ℕ) : ℝ)) : ℝ) : ℂ) := by
      push_cast
      have hne : (((Nat.totient (m + 1) : ℕ) : ℝ) : ℂ) ≠ (0 : ℂ) := by
        exact_mod_cast ne_of_gt hphi_pos
      field_simp [hne]
    rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hphi_pos]
  -- Bound the non-principal character sum termwise via dirichletCharVonMangoldtSumBound.
  have hnonprinc :
      norm (Finset.sum
          (Finset.erase (Finset.univ : Finset (DirichletCharacter ℂ (m + 1)))
            (1 : DirichletCharacter ℂ (m + 1)))
          (fun (χ : DirichletCharacter ℂ (m + 1)) =>
            χ (Inv.inv (a : ZMod (m + 1))) *
              Finset.sum (Finset.Icc (1 : ℕ) X)
                (fun (n : ℕ) => χ (n : ZMod (m + 1)) *
                  (((ArithmeticFunction.vonMangoldt n / (n : ℝ) : ℝ) : ℂ))))) ≤
        Finset.sum
          (Finset.erase (Finset.univ : Finset (DirichletCharacter ℂ (m + 1)))
            (1 : DirichletCharacter ℂ (m + 1)))
          (fun (χ : DirichletCharacter ℂ (m + 1)) =>
            ((1 : ℝ) + (5 : ℝ) * ((m + 1 : ℕ) : ℝ)) /
              norm (DirichletCharacter.LFunction χ (1 : ℂ))) := by
    have htri_sum := norm_sum_le
      (Finset.erase (Finset.univ : Finset (DirichletCharacter ℂ (m + 1)))
        (1 : DirichletCharacter ℂ (m + 1)))
      (fun (χ : DirichletCharacter ℂ (m + 1)) =>
        χ (Inv.inv (a : ZMod (m + 1))) *
          Finset.sum (Finset.Icc (1 : ℕ) X)
            (fun (n : ℕ) => χ (n : ZMod (m + 1)) *
              (((ArithmeticFunction.vonMangoldt n / (n : ℝ) : ℝ) : ℂ))))
    apply le_trans htri_sum
    apply Finset.sum_le_sum
    intro χ hχ
    have hne1 : χ ≠ (1 : DirichletCharacter ℂ (m + 1)) := (Finset.mem_erase.mp hχ).1
    rw [norm_mul]
    have h1 := DirichletCharacter.norm_le_one χ (Inv.inv (a : ZMod (m + 1)))
    have h2 := dirichletCharVonMangoldtSumBound m χ hne1 X hX
    have hmul := mul_le_mul_of_nonneg_right h1
      (norm_nonneg (Finset.sum (Finset.Icc (1 : ℕ) X)
        (fun (n : ℕ) => χ (n : ZMod (m + 1)) *
          (((ArithmeticFunction.vonMangoldt n / (n : ℝ) : ℝ) : ℂ)))))
    linarith
  have hprinc := mertensPrincipalCharBound m X hX
  have htri := norm_add_le
    (Finset.sum (Finset.Icc (1 : ℕ) X)
        (fun (n : ℕ) => ((1 : DirichletCharacter ℂ (m + 1)) (n : ZMod (m + 1))) *
          (((ArithmeticFunction.vonMangoldt n / (n : ℝ) : ℝ) : ℂ))) -
      ((Real.log (X : ℝ) : ℝ) : ℂ))
    (Finset.sum
      (Finset.erase (Finset.univ : Finset (DirichletCharacter ℂ (m + 1)))
        (1 : DirichletCharacter ℂ (m + 1)))
      (fun (χ : DirichletCharacter ℂ (m + 1)) =>
        χ (Inv.inv (a : ZMod (m + 1))) *
          Finset.sum (Finset.Icc (1 : ℕ) X)
            (fun (n : ℕ) => χ (n : ZMod (m + 1)) *
              (((ArithmeticFunction.vonMangoldt n / (n : ℝ) : ℝ) : ℂ)))))
  rw [← hsplit_char, hnorm_lhs] at htri
  unfold mertensAPErrorBound
  rw [add_sub_cancel_right, le_div_iff₀' hphi_pos]
  linarith

/-- Mertens' First Theorem in reduced arithmetic progressions: for every a coprime to m + 1 and
every integer X ≥ 1, |∑_{p ≤ X, p ≡ a (mod m + 1)} (log p) / p - log X / φ(m + 1)| ≤
mertensAPErrorBound m. -/
theorem mertensFirstAP :
    ∀ (m : ℕ) (a : ℕ), Nat.Coprime a (m + 1) → ∀ (X : ℕ), (1 : ℕ) ≤ X →
      abs (Finset.sum (Finset.filter (fun (p : ℕ) => Nat.Prime p ∧
      Nat.ModEq (m + 1) p a) (Finset.Icc (1 : ℕ) X)) (fun (p : ℕ) =>
      Real.log (p : ℝ) / (p : ℝ)) - Real.log (X : ℝ) / ((Nat.totient (m + 1) : ℕ) : ℝ)) ≤
      mertensAPErrorBound m := by
  intro m a ha X hX
  -- Split the von Mangoldt sum over n ≡ a (mod m + 1) into primes and non-primes.
  have hsplit := Finset.sum_filter_add_sum_filter_not
    (Finset.filter (fun (n : ℕ) => Nat.ModEq (m + 1) n a) (Finset.Icc (1 : ℕ) X))
    (fun (n : ℕ) => Nat.Prime n)
    (fun (n : ℕ) => ArithmeticFunction.vonMangoldt n / (n : ℝ))
  have hprime_eq :
      Finset.sum (Finset.filter (fun (n : ℕ) => Nat.Prime n)
          (Finset.filter (fun (n : ℕ) => Nat.ModEq (m + 1) n a) (Finset.Icc (1 : ℕ) X)))
          (fun (n : ℕ) => ArithmeticFunction.vonMangoldt n / (n : ℝ)) =
        Finset.sum (Finset.filter (fun (p : ℕ) => Nat.Prime p ∧ Nat.ModEq (m + 1) p a)
          (Finset.Icc (1 : ℕ) X))
          (fun (p : ℕ) => Real.log (p : ℝ) / (p : ℝ)) := by
    have hfilt :
        Finset.filter (fun (n : ℕ) => Nat.Prime n)
            (Finset.filter (fun (n : ℕ) => Nat.ModEq (m + 1) n a) (Finset.Icc (1 : ℕ) X)) =
          Finset.filter (fun (p : ℕ) => Nat.Prime p ∧ Nat.ModEq (m + 1) p a)
            (Finset.Icc (1 : ℕ) X) := by
      ext p
      simp only [Finset.mem_filter]
      tauto
    rw [hfilt]
    apply Finset.sum_congr rfl
    intro p hp
    rw [ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hp).2.1]
  have hnonprime_le :
      Finset.sum (Finset.filter (fun (n : ℕ) => ¬ Nat.Prime n)
          (Finset.filter (fun (n : ℕ) => Nat.ModEq (m + 1) n a) (Finset.Icc (1 : ℕ) X)))
          (fun (n : ℕ) => ArithmeticFunction.vonMangoldt n / (n : ℝ)) ≤ (6 : ℝ) := by
    have hsub :
        Finset.filter (fun (n : ℕ) => ¬ Nat.Prime n)
            (Finset.filter (fun (n : ℕ) => Nat.ModEq (m + 1) n a) (Finset.Icc (1 : ℕ) X)) ⊆
          Finset.filter (fun (n : ℕ) => ¬ Nat.Prime n) (Finset.Icc (1 : ℕ) X) := by
      intro n hn
      rcases Finset.mem_filter.mp hn with ⟨hn1, hnp⟩
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hn1).1, hnp⟩
    have hle := Finset.sum_le_sum_of_subset_of_nonneg
      (f := fun (n : ℕ) => ArithmeticFunction.vonMangoldt n / (n : ℝ)) hsub
      (fun (n : ℕ)
        (hn1 : n ∈ Finset.filter (fun (k : ℕ) => ¬ Nat.Prime k) (Finset.Icc (1 : ℕ) X))
        (hn2 : n ∉ Finset.filter (fun (k : ℕ) => ¬ Nat.Prime k)
          (Finset.filter (fun (k : ℕ) => Nat.ModEq (m + 1) k a) (Finset.Icc (1 : ℕ) X))) =>
        div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg n))
    exact le_trans hle (mertensHigherPrimePowersLe X)
  have hnonprime_nn :
      (0 : ℝ) ≤ Finset.sum (Finset.filter (fun (n : ℕ) => ¬ Nat.Prime n)
          (Finset.filter (fun (n : ℕ) => Nat.ModEq (m + 1) n a) (Finset.Icc (1 : ℕ) X)))
          (fun (n : ℕ) => ArithmeticFunction.vonMangoldt n / (n : ℝ)) :=
    Finset.sum_nonneg (fun (n : ℕ)
      (hn : n ∈ Finset.filter (fun (k : ℕ) => ¬ Nat.Prime k)
        (Finset.filter (fun (k : ℕ) => Nat.ModEq (m + 1) k a) (Finset.Icc (1 : ℕ) X))) =>
      div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg n))
  have hlam := mertensAPVonMangoldtBound m a ha X hX
  rw [hprime_eq] at hsplit
  have hrew :
      Finset.sum (Finset.filter (fun (p : ℕ) => Nat.Prime p ∧ Nat.ModEq (m + 1) p a)
            (Finset.Icc (1 : ℕ) X))
          (fun (p : ℕ) => Real.log (p : ℝ) / (p : ℝ)) -
        Real.log (X : ℝ) / ((Nat.totient (m + 1) : ℕ) : ℝ) =
        (Finset.sum (Finset.filter (fun (n : ℕ) => Nat.ModEq (m + 1) n a) (Finset.Icc (1 : ℕ) X))
            (fun (n : ℕ) => ArithmeticFunction.vonMangoldt n / (n : ℝ)) -
          Real.log (X : ℝ) / ((Nat.totient (m + 1) : ℕ) : ℝ)) -
        Finset.sum (Finset.filter (fun (n : ℕ) => ¬ Nat.Prime n)
            (Finset.filter (fun (n : ℕ) => Nat.ModEq (m + 1) n a) (Finset.Icc (1 : ℕ) X)))
            (fun (n : ℕ) => ArithmeticFunction.vonMangoldt n / (n : ℝ)) := by
    linarith
  rw [hrew]
  have htri := abs_sub
    (Finset.sum (Finset.filter (fun (n : ℕ) => Nat.ModEq (m + 1) n a) (Finset.Icc (1 : ℕ) X))
        (fun (n : ℕ) => ArithmeticFunction.vonMangoldt n / (n : ℝ)) -
      Real.log (X : ℝ) / ((Nat.totient (m + 1) : ℕ) : ℝ))
    (Finset.sum (Finset.filter (fun (n : ℕ) => ¬ Nat.Prime n)
        (Finset.filter (fun (n : ℕ) => Nat.ModEq (m + 1) n a) (Finset.Icc (1 : ℕ) X)))
        (fun (n : ℕ) => ArithmeticFunction.vonMangoldt n / (n : ℝ)))
  rw [abs_of_nonneg hnonprime_nn] at htri
  linarith

/-- Bounded-multiplicative prime interval theorem in reduced arithmetic progressions: for every
modulus q ≥ 1 and every a coprime to q, there exist a real constant C > 1 and a threshold N₀ such
that every interval (N, C N] with N ≥ N₀ contains a prime p ≡ a (mod q). -/
theorem existsPrimeInBoundedMultiplicativeIntervalAP :
    ∀ (q : ℕ), (1 : ℕ) ≤ q → ∀ (a : ℕ), Nat.Coprime a q → ∃ (C : ℝ), ∃ (N₀ : ℕ), (1 : ℝ) < C ∧
      (∀ (N : ℕ), N₀ ≤ N → ∃ (p : ℕ), Nat.Prime p ∧ Nat.ModEq q p a ∧ N < p ∧
      (p : ℝ) ≤ C * (N : ℝ)) := by
  intro q hq a ha
  cases q with
  | zero => omega
  | succ m =>
    have hphi_pos : (0 : ℝ) < ((Nat.totient (m + 1) : ℕ) : ℝ) := by
      exact_mod_cast Nat.totient_pos.mpr (Nat.succ_pos m)
    -- Choose an integer multiplier K large enough that log K / φ(m + 1) > 2 * M(m).
    let K : ℕ :=
      Nat.ceil (Real.exp ((2 : ℝ) * ((Nat.totient (m + 1) : ℕ) : ℝ) * mertensAPErrorBound m + (1 : ℝ))) + 2
    use (K : ℝ), (1 : ℕ)
    constructor
    · have hK2 : 2 ≤ K := by omega
      exact_mod_cast (by omega : 1 < K)
    · intro N hN
      have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
      have hKN_ge1 : 1 ≤ K * N := by nlinarith [show 2 ≤ K by omega]
      -- Difference mertensFirstAP at K * N and N to show the prime sum over (N, K * N] is positive.
      have hKN_bound := mertensFirstAP m a ha (K * N) hKN_ge1
      have hN_bound := mertensFirstAP m a ha N hN
      have hlogK :
          (2 : ℝ) * ((Nat.totient (m + 1) : ℕ) : ℝ) * mertensAPErrorBound m + (1 : ℝ) <
            Real.log (K : ℝ) := by
        have hceil := Nat.le_ceil
          (Real.exp ((2 : ℝ) * ((Nat.totient (m + 1) : ℕ) : ℝ) * mertensAPErrorBound m + (1 : ℝ)))
        have hexp_lt :
            Real.exp ((2 : ℝ) * ((Nat.totient (m + 1) : ℕ) : ℝ) * mertensAPErrorBound m + (1 : ℝ)) <
              (K : ℝ) := by
          have hK_eq : (K : ℝ) =
              ((Nat.ceil (Real.exp ((2 : ℝ) * ((Nat.totient (m + 1) : ℕ) : ℝ) *
                mertensAPErrorBound m + (1 : ℝ))) : ℕ) : ℝ) + (2 : ℝ) := by
            simp only [K, Nat.cast_add, Nat.cast_ofNat]
          linarith
        have hlog_lt := Real.log_lt_log
          (Real.exp_pos ((2 : ℝ) * ((Nat.totient (m + 1) : ℕ) : ℝ) * mertensAPErrorBound m + (1 : ℝ)))
          hexp_lt
        rwa [Real.log_exp] at hlog_lt
      have hlog_diff :
          Real.log ((K * N : ℕ) : ℝ) - Real.log (N : ℝ) = Real.log (K : ℝ) := by
        rw [Nat.cast_mul, Real.log_mul (ne_of_gt hKpos) (ne_of_gt hNpos)]
        ring
      have hdiff_pos :
          (0 : ℝ) <
            Finset.sum (Finset.filter (fun (p : ℕ) => Nat.Prime p ∧ Nat.ModEq (m + 1) p a)
                (Finset.Icc (1 : ℕ) (K * N)))
              (fun (p : ℕ) => Real.log (p : ℝ) / (p : ℝ)) -
            Finset.sum (Finset.filter (fun (p : ℕ) => Nat.Prime p ∧ Nat.ModEq (m + 1) p a)
                (Finset.Icc (1 : ℕ) N))
              (fun (p : ℕ) => Real.log (p : ℝ) / (p : ℝ)) := by
        rw [abs_le] at hKN_bound hN_bound
        have h1 :
            Real.log (K : ℝ) / ((Nat.totient (m + 1) : ℕ) : ℝ) - (2 : ℝ) * mertensAPErrorBound m ≤
              Finset.sum (Finset.filter (fun (p : ℕ) => Nat.Prime p ∧ Nat.ModEq (m + 1) p a)
                  (Finset.Icc (1 : ℕ) (K * N)))
                (fun (p : ℕ) => Real.log (p : ℝ) / (p : ℝ)) -
              Finset.sum (Finset.filter (fun (p : ℕ) => Nat.Prime p ∧ Nat.ModEq (m + 1) p a)
                  (Finset.Icc (1 : ℕ) N))
                (fun (p : ℕ) => Real.log (p : ℝ) / (p : ℝ)) := by
          have hsub_div :
              Real.log ((K * N : ℕ) : ℝ) / ((Nat.totient (m + 1) : ℕ) : ℝ) -
                Real.log (N : ℝ) / ((Nat.totient (m + 1) : ℕ) : ℝ) =
                Real.log (K : ℝ) / ((Nat.totient (m + 1) : ℕ) : ℝ) := by
            rw [← sub_div, hlog_diff]
          linarith
        have h2 : (0 : ℝ) <
            Real.log (K : ℝ) / ((Nat.totient (m + 1) : ℕ) : ℝ) - (2 : ℝ) * mertensAPErrorBound m := by
          rw [sub_pos, lt_div_iff₀ hphi_pos]
          linarith
        linarith
      -- Rewrite the difference as the prime sum over Ioc N (K * N) and extract a prime element.
      set P : Finset ℕ :=
        Finset.filter (fun (p : ℕ) => Nat.Prime p ∧ Nat.ModEq (m + 1) p a) (Finset.Ioc N (K * N))
      have hP_pos : (0 : ℝ) < Finset.sum P (fun (p : ℕ) => Real.log (p : ℝ) / (p : ℝ)) := by
        have hsplit : Finset.Icc (1 : ℕ) (K * N) = Finset.Icc (1 : ℕ) N ∪ Finset.Ioc N (K * N) := by
          ext p
          simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]
          have hNle : N ≤ K * N := Nat.le_mul_of_pos_left N (by omega)
          omega
        have hdisj : Disjoint (Finset.Icc (1 : ℕ) N) (Finset.Ioc N (K * N)) := by
          rw [Finset.disjoint_left]
          intro p hp1 hp2
          rcases Finset.mem_Icc.mp hp1 with ⟨h1a, hle⟩
          rcases Finset.mem_Ioc.mp hp2 with ⟨hlt, h2b⟩
          omega
        have hfilt_union :
            Finset.filter (fun (p : ℕ) => Nat.Prime p ∧ Nat.ModEq (m + 1) p a)
                (Finset.Icc (1 : ℕ) (K * N)) =
              Finset.filter (fun (p : ℕ) => Nat.Prime p ∧ Nat.ModEq (m + 1) p a)
                (Finset.Icc (1 : ℕ) N) ∪ P := by
          rw [hsplit, Finset.filter_union]
        have hfilt_disj :
            Disjoint
              (Finset.filter (fun (p : ℕ) => Nat.Prime p ∧ Nat.ModEq (m + 1) p a)
                (Finset.Icc (1 : ℕ) N))
              P :=
          Disjoint.mono
            (Finset.filter_subset (fun (p : ℕ) => Nat.Prime p ∧ Nat.ModEq (m + 1) p a) (Finset.Icc (1 : ℕ) N))
            (Finset.filter_subset (fun (p : ℕ) => Nat.Prime p ∧ Nat.ModEq (m + 1) p a) (Finset.Ioc N (K * N)))
            hdisj
        rw [hfilt_union, Finset.sum_union hfilt_disj, add_sub_cancel_left] at hdiff_pos
        exact hdiff_pos
      have hP_nonempty : P.Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty.mp hempty, Finset.sum_empty] at hP_pos
        exact lt_irrefl (0 : ℝ) hP_pos
      rcases hP_nonempty with ⟨p, hp⟩
      rcases Finset.mem_filter.mp hp with ⟨hIoc, hprime, hmod⟩
      rcases Finset.mem_Ioc.mp hIoc with ⟨hNlt, hple⟩
      use p
      exact ⟨hprime, hmod, hNlt, by exact_mod_cast hple⟩

end Erdos66

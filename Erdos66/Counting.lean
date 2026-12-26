/-
Copyright 2025 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0; see LICENSE.
Adapted from google-deepmind/formal-conjectures at a370ac7b70407eff0cef2472ba36997aeba5a45f:
FormalConjecturesForMathlib/Algebra/Group/Indicator.lean and
FormalConjecturesForMathlib/Combinatorics/Additive/Convolution.lean.
The indicator and convolution are specialized to natural numbers in namespace Erdos66.
-/
module

public import Mathlib.Algebra.BigOperators.NatAntidiagonal
public import Mathlib.Data.Set.Card
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # Ordered representations and their indicator convolution -/

@[expose] public section

namespace Erdos66

/-- The indicator function of a set of natural numbers, taking the value 1 on elements of the set
and 0 outside it. -/
noncomputable def indicatorOne : Set ℕ → ℕ → ℕ :=
  fun (A : Set ℕ) => Set.indicator A (Function.const ℕ (1 : ℕ))

/-- The additive convolution of two functions on the natural numbers, mapping n to the sum of f(a) *
g(b) over all ordered pairs (a, b) of natural numbers with a + b = n. -/
noncomputable def sumConv : (ℕ → ℕ) → (ℕ → ℕ) → ℕ → ℕ :=
  fun (f : ℕ → ℕ) (g : ℕ → ℕ) (n : ℕ) => Finset.sum (Finset.HasAntidiagonal.antidiagonal n) (fun
    (p : Prod ℕ ℕ) => f (Prod.fst p) * g (Prod.snd p))

/-- The additive representation function of a set A of natural numbers, equal to the additive
self-convolution of the indicator function of A and counting ordered pairs (a, b) in A × A with a +
b = n. -/
noncomputable def sumRep : Set ℕ → ℕ → ℕ :=
  fun (A : Set ℕ) => sumConv (indicatorOne A) (indicatorOne A)

/-- Expresses the additive representation count sumRep A n as the cardinality of the set of ordered
pairs (a, b) in A × A belonging to the n-th antidiagonal a + b = n. -/
theorem sumRep_eq_ncard_antidiagonal :
    ∀ (A : Set ℕ), ∀ (n : ℕ), sumRep A n = Set.ncard (Set.inter
      (Finset.HasAntidiagonal.antidiagonal n : Set (Prod ℕ ℕ)) (Set.prod A A)) := by
  classical
  intro A n
  -- Rewrite sumRep as a sum of 0/1 indicators for membership in A × A over the antidiagonal.
  have hsum :
      sumRep A n =
        Finset.sum (Finset.HasAntidiagonal.antidiagonal n)
          (fun (p : Prod ℕ ℕ) => if p ∈ Set.prod A A then (1 : ℕ) else (0 : ℕ)) := by
    unfold sumRep sumConv indicatorOne
    apply Finset.sum_congr rfl
    intro p hp
    by_cases h1 : p.1 ∈ A
    · by_cases h2 : p.2 ∈ A
      · have hpA : p ∈ Set.prod A A := And.intro h1 h2
        simp [Set.indicator_of_mem, h1, h2, hpA]
      · have hpA : p ∉ Set.prod A A := fun (hmem : p ∈ Set.prod A A) => h2 hmem.2
        simp [Set.indicator_of_mem, Set.indicator_of_notMem, h1, h2, hpA]
    · have hpA : p ∉ Set.prod A A := fun (hmem : p ∈ Set.prod A A) => h1 hmem.1
      simp [Set.indicator_of_notMem, h1, hpA]
  -- Evaluate the 0/1 sum as the cardinality of the filtered antidiagonal finset.
  let S : Finset (Prod ℕ ℕ) :=
    Finset.filter (fun (p : Prod ℕ ℕ) => p ∈ Set.prod A A) (Finset.HasAntidiagonal.antidiagonal n)
  have hcard : sumRep A n = S.card := by
    rw [hsum]
    simp [S, Finset.sum_boole]
  -- Match the underlying set of the filtered finset with the intersection in Set (ℕ × ℕ).
  have hset :
      (S : Set (Prod ℕ ℕ)) =
        Set.inter (Finset.HasAntidiagonal.antidiagonal n : Set (Prod ℕ ℕ)) (Set.prod A A) := by
    ext p
    change p ∈ S ↔ p ∈ (Finset.HasAntidiagonal.antidiagonal n : Set (Prod ℕ ℕ)) ∧ p ∈ Set.prod A A
    rw [Finset.mem_filter, Finset.mem_coe]
  rw [hcard, ← Set.ncard_coe_finset S, hset]

/-- If the normalized representation function sumRep A n / log n converges to a nonzero real limit c
as n → ∞, then c is strictly positive. -/
theorem sumRepLogLimitPos :
    ∀ (A : Set ℕ) (c : ℝ), c ≠ (0 : ℝ) → Filter.Tendsto (fun (n : ℕ) =>
      (sumRep A n : ℝ) / Real.log (n : ℝ)) Filter.atTop (nhds c) → (0 : ℝ) < c := by
  intro A c hcne hlim
  -- For every `n ≥ 2`, both `sumRep A n` and `Real.log n` are nonnegative, so their ratio is nonnegative.
  have hev : ∀ᶠ (n : ℕ) in Filter.atTop, (0 : ℝ) ≤ (sumRep A n : ℝ) / Real.log (n : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop (2 : ℕ)] with n hn
    have hlog : (0 : ℝ) ≤ Real.log (n : ℝ) := by
      apply Real.log_nonneg
      have h1 : (1 : ℕ) ≤ n := by omega
      exact_mod_cast h1
    exact div_nonneg (Nat.cast_nonneg (sumRep A n)) hlog
  have hnonneg : (0 : ℝ) ≤ c := ge_of_tendsto hlim hev
  exact lt_of_le_of_ne hnonneg hcne.symm

end Erdos66

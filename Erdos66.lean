/-
Copyright 2025 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0; see LICENSE.
Adapted from google-deepmind/formal-conjectures at a370ac7b70407eff0cef2472ba36997aeba5a45f:
FormalConjectures/ErdosProblems/66.lean. The statement of erdos_66 uses the local
convolution on naturals; the proof and extensions are supplied here.
-/
module

public import Erdos66.PrescribedLimit
public import Erdos66.SparsePreservation
public import Erdos66.SparseSlots

/-! # Erdős problem 66: ordered representations on all natural targets -/

@[expose] public section

namespace Erdos66
open Filter
open scoped Topology

/-- Erdős Problem 66. We take the limit to be one. -/
theorem erdos_66 :
    ∃ (A : Set ℕ), ∃ (c : ℝ), c ≠ 0 ∧
      Filter.Tendsto (fun (n : ℕ) => (sumRep A n : ℝ) / Real.log (n : ℝ))
        Filter.atTop (nhds c) := by
  obtain ⟨A, _, hA⟩ := prescribed_sumRep_limit 1 zero_lt_one
  exact ⟨A, 1, one_ne_zero, hA⟩

/-- A finite real occurs as a limit exactly when it is nonnegative. -/
theorem sumRep_limit_iff (c : ℝ) :
    (∃ A : Set ℕ, 0 ∉ A ∧
      Tendsto (fun n : ℕ ↦ (sumRep A n : ℝ) / Real.log n) atTop (𝓝 c)) ↔ 0 ≤ c := by
  constructor
  · rintro ⟨A, _, h⟩
    by_cases hc : c = 0
    · exact hc.ge
    · exact (sumRepLogLimitPos A c hc h).le
  · intro hc
    rcases hc.eq_or_lt with h | h
    · subst c
      refine ⟨∅, by simp, ?_⟩
      simp only [sumRep, sumConv, indicatorOne, Set.indicator_empty,
        zero_mul, Finset.sum_const_zero, Nat.cast_zero, zero_div]
      exact tendsto_const_nhds
    · exact prescribed_sumRep_limit c h

/-- Any prescribed membership pattern is compatible with the limit on a mask
whose counting function is `o(log n)`. The pattern can include zero. -/
theorem sumRep_limit_on_mask {c : ℝ} (hc : 0 ≤ c) {S : Set ℕ}
    (hS : Tendsto (fun n : ℕ ↦ (prefixCount S n : ℝ) / Real.log n) atTop (𝓝 0))
    (P : Set ℕ) : ∃ A : Set ℕ, (∀ x ∈ S, x ∈ A ↔ x ∈ P) ∧
      Tendsto (fun n : ℕ ↦ (sumRep A n : ℝ) / Real.log n) atTop (𝓝 c) := by
  obtain ⟨D, _, hD⟩ := (sumRep_limit_iff c).2 hc
  refine ⟨(D \ S) ∪ (P ∩ S), fun x hx ↦ by simp [hx], ?_⟩
  exact sumRep_tendsto_of_sparse_change (fun x hx ↦ by simp [hx]) hS hD

/-- Every admissible limit allows independently specified words of unbounded
length: word `k` occupies `2^((k+1)^3) + i` for `0 ≤ i ≤ k`. -/
theorem sumRep_limit_with_words {c : ℝ} (hc : 0 ≤ c) (P : ℕ → ℕ → Prop) :
    ∃ A : Set ℕ, 0 ∉ A ∧
      Tendsto (fun n : ℕ ↦ (sumRep A n : ℝ) / Real.log n) atTop (𝓝 c) ∧
      ∀ k i : ℕ, i ≤ k → (slot k + i ∈ A ↔ P k i) := by
  obtain ⟨D, h0, hD⟩ := (sumRep_limit_iff c).2 hc
  obtain ⟨A, hA, _, hz, hp⟩ := exists_sumRep_tendsto_with_slots P hD
  exact ⟨A, mt hz.mpr h0, hA, hp⟩

/-- There are continuum many distinct witnesses for each nonnegative limit.
The indexing set can be read back from membership at the slot starts. -/
theorem sumRep_limit_family {c : ℝ} (hc : 0 ≤ c) :
    ∃ F : Set ℕ ↪ Set ℕ, ∀ S : Set ℕ, 0 ∉ F S ∧
      Tendsto (fun n : ℕ ↦ (sumRep (F S) n : ℝ) / Real.log n) atTop (𝓝 c) ∧
      ∀ k, slot k ∈ F S ↔ k ∈ S := by
  choose f h0 ht hw using fun S : Set ℕ ↦ sumRep_limit_with_words hc (fun k _ ↦ k ∈ S)
  have code (S : Set ℕ) (k : ℕ) : slot k ∈ f S ↔ k ∈ S := by
    simpa only [Nat.add_zero] using hw S k 0 (Nat.zero_le k)
  have hinj : Function.Injective f := by
    intro S T h
    ext k
    rw [← code S k, h, code T k]
  exact ⟨⟨f, hinj⟩, fun S ↦ ⟨h0 S, ht S, code S⟩⟩

end Erdos66

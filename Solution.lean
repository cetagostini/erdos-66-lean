/-
The statement `erdos_66` adapts `FormalConjectures/ErdosProblems/66.lean` from
`google-deepmind/formal-conjectures` at a370ac7b70407eff0cef2472ba36997aeba5a45f.
Copyright 2025 The Formal Conjectures Authors. Apache-2.0; see LICENSE.
The ordered convolution is expressed here as the cardinality of a set of pairs.
-/
module

public import Erdos66

/-! # Erdős problem 66: proofs of the audited statements -/

@[expose] public section

namespace Erdos66.Submission

open Filter

/-- The number of ordered pairs in `A × A` summing to `n`, counting each diagonal pair once. -/
noncomputable def repCount (A : Set ℕ) (n : ℕ) : ℕ :=
  Set.ncard {p : ℕ × ℕ | p.1 + p.2 = n ∧ p.1 ∈ A ∧ p.2 ∈ A}

/-- The number of elements of `S` in the inclusive prefix from `0` to `n`. -/
noncomputable def prefixCount (S : Set ℕ) (n : ℕ) : ℕ :=
  Set.ncard {x : ℕ | x ≤ n ∧ x ∈ S}

/-- Convergence along all natural targets after division by the natural logarithm.
Division by zero gives value `0` at targets `0` and `1`, which do not affect the limit. -/
def HasLimit (A : Set ℕ) (c : ℝ) : Prop :=
  Tendsto (fun n : ℕ => (repCount A n : ℝ) / Real.log (n : ℝ)) atTop (nhds c)

/-- The inclusive prefix count is `o(log n)`. -/
def Sparse (S : Set ℕ) : Prop :=
  Tendsto (fun n : ℕ => (prefixCount S n : ℝ) / Real.log (n : ℝ)) atTop (nhds 0)

/-- Membership in `A` and `B` agrees on the complement of `S`. -/
def AgreeOff (S A B : Set ℕ) : Prop :=
  ∀ x, x ∉ S → (x ∈ A ↔ x ∈ B)

/-- For nonnegative `f`, the upper limit of `f n / log n`, allowing infinity. -/
noncomputable def logPeak (f : ℕ → ℝ) : ENNReal :=
  limsup (fun n : ℕ => ENNReal.ofReal (f n / Real.log n)) atTop

private theorem repCount_eq_sumRep (A : Set ℕ) (n : ℕ) :
    repCount A n = Erdos66.sumRep A n := by
  rw [Erdos66.sumRep_eq_ncard_antidiagonal, repCount]
  apply congrArg Set.ncard
  ext p
  change (p.1 + p.2 = n ∧ p.1 ∈ A ∧ p.2 ∈ A) ↔
    (p ∈ Finset.HasAntidiagonal.antidiagonal n ∧ p.1 ∈ A ∧ p.2 ∈ A)
  rw [Finset.HasAntidiagonal.mem_antidiagonal]

private theorem prefixCount_eq_legacy (S : Set ℕ) (n : ℕ) :
    prefixCount S n = Erdos66.prefixCount S n := by
  classical
  rw [Erdos66.prefixCount_eq_card_filter, ← Set.ncard_coe_finset, prefixCount]
  apply congrArg Set.ncard
  ext x
  change (x ≤ n ∧ x ∈ S) ↔ x ∈ (Finset.range (n + 1)).filter (· ∈ S)
  rw [Finset.mem_filter, Finset.mem_range]
  exact and_congr Nat.lt_succ_iff.symm Iff.rfl

/-- The factor two counts both orders of each affected representation. -/
theorem limsup_bound (S A B : Set ℕ) (h : AgreeOff S A B) :
    logPeak (fun n => |(repCount A n : ℝ) - (repCount B n : ℝ)|) ≤
      2 * logPeak (fun n => (prefixCount S n : ℝ)) := by
  simpa only [logPeak, Erdos66.logPeak, repCount_eq_sumRep, prefixCount_eq_legacy] using
    Erdos66.sumRep_limsup_bound S A B h

/-- If the mask has limit zero, some starting set of limit zero attains this bound. -/
theorem limsup_attained (S : Set ℕ) (hS : HasLimit S 0) :
    ∃ R : Set ℕ, HasLimit R 0 ∧ logPeak (fun n => (repCount (R ∪ S) n : ℝ)) =
      2 * logPeak (fun n => (prefixCount S n : ℝ)) := by
  simp only [HasLimit, repCount_eq_sumRep] at hS
  simpa only [HasLimit, logPeak, Erdos66.logPeak, repCount_eq_sumRep, prefixCount_eq_legacy] using
    Erdos66.Reflections.limsup_attained S hS

/-- A mask preserves every finite limit under arbitrary changes exactly when it is sparse. -/
theorem stability (S : Set ℕ) :
    (∀ (A B : Set ℕ) (c : ℝ), AgreeOff S A B → HasLimit A c → HasLimit B c) ↔
      Sparse S := by
  simpa only [AgreeOff, HasLimit, Sparse, repCount_eq_sumRep, prefixCount_eq_legacy] using
    Erdos66.sumRep_preserves_limits_iff S

/-- It suffices to test preservation at limit zero when adjoining the mask. -/
theorem zero_test (S : Set ℕ) :
    (∀ A : Set ℕ, HasLimit A 0 → HasLimit (A ∪ S) 0) ↔ Sparse S := by
  constructor
  · simpa only [HasLimit, Sparse, repCount_eq_sumRep, prefixCount_eq_legacy] using
      Erdos66.Reflections.sparse_of_zero_union S
  · intro hS A hA
    exact (stability S).2 hS A (A ∪ S) 0 (fun x hx => by simp [hx]) hA

/-- Only pairs meeting the mask can change; `repCount S n` corrects for double counting.
Equality is attained by `Set.univ` and `Set.univ \ S`. -/
theorem sharp_bound (S : Set ℕ) (n : ℕ) :
    (∀ A B : Set ℕ, AgreeOff S A B →
      |(repCount A n : ℝ) - (repCount B n : ℝ)| ≤
        2 * (prefixCount S n : ℝ) - (repCount S n : ℝ)) ∧
    |(repCount Set.univ n : ℝ) - (repCount (Set.univ \ S) n : ℝ)| =
      2 * (prefixCount S n : ℝ) - (repCount S n : ℝ) := by
  simp only [AgreeOff, repCount_eq_sumRep, prefixCount_eq_legacy]
  exact ⟨fun _ _ h => Erdos66.abs_sumRep_sub_le_sparse_change h n,
    Erdos66.abs_sumRep_univ_sub_sumRep_univ_diff S n⟩

/-- Exactly the nonnegative real limits are attained by sets omitting `0`. -/
theorem attainable (c : ℝ) :
    (∃ A : Set ℕ, 0 ∉ A ∧ HasLimit A c) ↔ 0 ≤ c := by
  simpa only [HasLimit, repCount_eq_sumRep] using Erdos66.sumRep_limit_iff c

/-- Erdős problem 66: some set has a finite nonzero limit. -/
theorem erdos_66 : ∃ A : Set ℕ, ∃ c : ℝ, c ≠ 0 ∧ HasLimit A c := by
  obtain ⟨A, _, hA⟩ := (attainable 1).2 zero_le_one
  exact ⟨A, 1, one_ne_zero, hA⟩

/-- Any pattern on a sparse mask is compatible with the limit, including membership at zero. -/
theorem prescribe {c : ℝ} (hc : 0 ≤ c) {S : Set ℕ} (hS : Sparse S) (P : Set ℕ) :
    ∃ A : Set ℕ, (∀ x ∈ S, x ∈ A ↔ x ∈ P) ∧ HasLimit A c := by
  simp only [Sparse, prefixCount_eq_legacy] at hS
  simpa only [HasLimit, repCount_eq_sumRep] using Erdos66.sumRep_limit_on_mask hc hS P

/-- Any sequence of words of lengths `k + 1` can be coded at the displayed slot positions. -/
theorem words {c : ℝ} (hc : 0 ≤ c) (P : ℕ → ℕ → Prop) :
    ∃ A : Set ℕ, 0 ∉ A ∧ HasLimit A c ∧
      ∀ k i : ℕ, i ≤ k → (2 ^ ((k + 1) ^ 3) + i ∈ A ↔ P k i) := by
  simpa only [HasLimit, repCount_eq_sumRep, Erdos66.slot] using
    Erdos66.sumRep_limit_with_words hc P

/-- Distinct witnesses are indexed by subsets of `ℕ` and decoded at the slot starts. -/
theorem continuum {c : ℝ} (hc : 0 ≤ c) :
    ∃ F : Set ℕ ↪ Set ℕ, ∀ S : Set ℕ, 0 ∉ F S ∧ HasLimit (F S) c ∧
      ∀ k : ℕ, 2 ^ ((k + 1) ^ 3) ∈ F S ↔ k ∈ S := by
  simpa only [HasLimit, repCount_eq_sumRep, Erdos66.slot] using
    Erdos66.sumRep_limit_family hc

/-- Even after fixing every word, the independent bits at three times the slot starts
encode a continuum of distinct witnesses. -/
theorem words_continuum {c : ℝ} (hc : 0 ≤ c) (P : ℕ → ℕ → Prop) :
    ∃ F : Set ℕ ↪ Set ℕ, ∀ T : Set ℕ, 0 ∉ F T ∧ HasLimit (F T) c ∧
      (∀ k i : ℕ, i ≤ k → (2 ^ ((k + 1) ^ 3) + i ∈ F T ↔ P k i)) ∧
      ∀ k : ℕ, 3 * 2 ^ ((k + 1) ^ 3) ∈ F T ↔ k ∈ T := by
  obtain ⟨D, h0, hD⟩ := (Erdos66.sumRep_limit_iff c).2 hc
  simpa only [HasLimit, repCount_eq_sumRep, Erdos66.slot] using
    Erdos66.sumRep_word_family_of_limit h0 hD P

end Erdos66.Submission

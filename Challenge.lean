/-
The statement `erdos_66` adapts `FormalConjectures/ErdosProblems/66.lean` from
`google-deepmind/formal-conjectures` at a370ac7b70407eff0cef2472ba36997aeba5a45f.
Copyright 2025 The Formal Conjectures Authors. Apache-2.0; see LICENSE.
The ordered convolution is expressed here as the cardinality of a set of pairs.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Order.LiminfLimsup

/-! # Erdős problem 66: audited statements -/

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

/-- The factor two counts both orders of each affected representation. -/
theorem limsup_bound (S A B : Set ℕ) (h : AgreeOff S A B) :
    logPeak (fun n => |(repCount A n : ℝ) - (repCount B n : ℝ)|) ≤
      2 * logPeak (fun n => (prefixCount S n : ℝ)) := by
  sorry

/-- If the mask has limit zero, some starting set of limit zero attains this bound. -/
theorem limsup_attained (S : Set ℕ) (hS : HasLimit S 0) :
    ∃ R : Set ℕ, HasLimit R 0 ∧ logPeak (fun n => (repCount (R ∪ S) n : ℝ)) =
      2 * logPeak (fun n => (prefixCount S n : ℝ)) := by
  sorry

/-- A mask preserves every finite limit under arbitrary changes exactly when it is sparse. -/
theorem stability (S : Set ℕ) :
    (∀ (A B : Set ℕ) (c : ℝ), AgreeOff S A B → HasLimit A c → HasLimit B c) ↔
      Sparse S := by
  sorry

/-- It suffices to test preservation at limit zero when adjoining the mask. -/
theorem zero_test (S : Set ℕ) :
    (∀ A : Set ℕ, HasLimit A 0 → HasLimit (A ∪ S) 0) ↔ Sparse S := by
  sorry

/-- Only pairs meeting the mask can change; `repCount S n` corrects for double counting.
Equality is attained by `Set.univ` and `Set.univ \ S`. -/
theorem sharp_bound (S : Set ℕ) (n : ℕ) :
    (∀ A B : Set ℕ, AgreeOff S A B →
      |(repCount A n : ℝ) - (repCount B n : ℝ)| ≤
        2 * (prefixCount S n : ℝ) - (repCount S n : ℝ)) ∧
    |(repCount Set.univ n : ℝ) - (repCount (Set.univ \ S) n : ℝ)| =
      2 * (prefixCount S n : ℝ) - (repCount S n : ℝ) := by
  sorry

/-- Exactly the nonnegative real limits are attained by sets omitting `0`. -/
theorem attainable (c : ℝ) :
    (∃ A : Set ℕ, 0 ∉ A ∧ HasLimit A c) ↔ 0 ≤ c := by
  sorry

/-- Erdős problem 66: some set has a finite nonzero limit. -/
theorem erdos_66 : ∃ A : Set ℕ, ∃ c : ℝ, c ≠ 0 ∧ HasLimit A c := by
  sorry

/-- Any pattern on a sparse mask is compatible with the limit, including membership at zero. -/
theorem prescribe {c : ℝ} (hc : 0 ≤ c) {S : Set ℕ} (hS : Sparse S) (P : Set ℕ) :
    ∃ A : Set ℕ, (∀ x ∈ S, x ∈ A ↔ x ∈ P) ∧ HasLimit A c := by
  sorry

/-- Any sequence of words of lengths `k + 1` can be coded at the displayed slot positions. -/
theorem words {c : ℝ} (hc : 0 ≤ c) (P : ℕ → ℕ → Prop) :
    ∃ A : Set ℕ, 0 ∉ A ∧ HasLimit A c ∧
      ∀ k i : ℕ, i ≤ k → (2 ^ ((k + 1) ^ 3) + i ∈ A ↔ P k i) := by
  sorry

/-- Distinct witnesses are indexed by subsets of `ℕ` and decoded at the slot starts. -/
theorem continuum {c : ℝ} (hc : 0 ≤ c) :
    ∃ F : Set ℕ ↪ Set ℕ, ∀ S : Set ℕ, 0 ∉ F S ∧ HasLimit (F S) c ∧
      ∀ k : ℕ, 2 ^ ((k + 1) ^ 3) ∈ F S ↔ k ∈ S := by
  sorry

/-- Even after fixing every word, the independent bits at three times the slot starts
encode a continuum of distinct witnesses. -/
theorem words_continuum {c : ℝ} (hc : 0 ≤ c) (P : ℕ → ℕ → Prop) :
    ∃ F : Set ℕ ↪ Set ℕ, ∀ T : Set ℕ, 0 ∉ F T ∧ HasLimit (F T) c ∧
      (∀ k i : ℕ, i ≤ k → (2 ^ ((k + 1) ^ 3) + i ∈ F T ↔ P k i)) ∧
      ∀ k : ℕ, 3 * 2 ^ ((k + 1) ^ 3) ∈ F T ↔ k ∈ T := by
  sorry

end Erdos66.Submission

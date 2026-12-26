module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Erdos66.Counting

/-! # Sparse changes of a set -/

@[expose] public section

open scoped BigOperators Classical

namespace Erdos66

/-- The number of elements of `S` in the inclusive prefix from `0` to `n`. -/
noncomputable def prefixCount (S : Set ℕ) (n : ℕ) : ℕ :=
  ∑ x ∈ Finset.range (n + 1), indicatorOne S x

private theorem indicatorOne_eq_ite (S : Set ℕ) (x : ℕ) :
    indicatorOne S x = if x ∈ S then 1 else 0 := by
  simp [indicatorOne, Set.indicator_apply]

/-- The prefix count is the cardinality of the filtered range. -/
theorem prefixCount_eq_card_filter (S : Set ℕ) (n : ℕ) :
    prefixCount S n = ((Finset.range (n + 1)).filter (· ∈ S)).card := by
  rw [prefixCount]
  simp only [indicatorOne_eq_ite, Finset.sum_boole, Nat.cast_id]

private theorem sumRep_eq_sum_range (S : Set ℕ) (n : ℕ) :
    sumRep S n = ∑ x ∈ Finset.range (n + 1), indicatorOne S x * indicatorOne S (n - x) :=
  Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun x y => indicatorOne S x * indicatorOne S y) n

private theorem sumRep_real_eq_sum_range (S : Set ℕ) (n : ℕ) :
    (sumRep S n : ℝ) =
      ∑ x ∈ Finset.range (n + 1), (indicatorOne S x : ℝ) * (indicatorOne S (n - x) : ℝ) := by
  simp only [sumRep_eq_sum_range, Nat.cast_sum, Nat.cast_mul]

/-- Each prefix element is the first coordinate of at most one representation of `n`. -/
theorem sumRep_le_prefixCount (S : Set ℕ) (n : ℕ) : sumRep S n ≤ prefixCount S n := by
  rw [sumRep_eq_sum_range, prefixCount]
  apply Finset.sum_le_sum
  intro x _
  have h : indicatorOne S (n - x) ≤ 1 := by
    by_cases hx : n - x ∈ S <;> simp [indicatorOne_eq_ite, hx]
  simpa only [mul_one] using Nat.mul_le_mul_left (indicatorOne S x) h

private theorem sumRep_univ_sub_sumRep_univ_diff (S : Set ℕ) (n : ℕ) :
    (sumRep Set.univ n : ℝ) - (sumRep (Set.univ \ S) n : ℝ) =
      2 * (prefixCount S n : ℝ) - (sumRep S n : ℝ) := by
  have hreflect : (∑ x ∈ Finset.range (n + 1), (indicatorOne S (n - x) : ℝ)) =
      (prefixCount S n : ℝ) := by
    simpa only [prefixCount, Nat.cast_sum, Nat.add_sub_cancel] using
      Finset.sum_range_reflect (fun x => (indicatorOne S x : ℝ)) (n + 1)
  simp only [sumRep_real_eq_sum_range, ← Finset.sum_sub_distrib]
  calc
    _ = ∑ x ∈ Finset.range (n + 1),
        ((indicatorOne S x : ℝ) + (indicatorOne S (n - x) : ℝ) -
          (indicatorOne S x : ℝ) * (indicatorOne S (n - x) : ℝ)) := by
      apply Finset.sum_congr rfl
      intro x _
      have huniv (y : ℕ) : (indicatorOne Set.univ y : ℝ) = 1 := by
        simp [indicatorOne_eq_ite]
      have hcompl (y : ℕ) : (indicatorOne (Set.univ \ S) y : ℝ) =
          1 - (indicatorOne S y : ℝ) := by
        by_cases hy : y ∈ S <;> norm_num [indicatorOne_eq_ite, hy]
      simp only [huniv, hcompl]
      ring
    _ = _ := by
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, hreflect]
      simp only [two_mul, prefixCount, Nat.cast_sum]

/-- The sharp bound is attained by the full set and the full set with `S` removed. -/
theorem abs_sumRep_univ_sub_sumRep_univ_diff (S : Set ℕ) (n : ℕ) :
    |(sumRep Set.univ n : ℝ) - (sumRep (Set.univ \ S) n : ℝ)| =
      2 * (prefixCount S n : ℝ) - (sumRep S n : ℝ) := by
  have hrep : (sumRep S n : ℝ) ≤ (prefixCount S n : ℝ) := by
    exact_mod_cast sumRep_le_prefixCount S n
  have hp : (0 : ℝ) ≤ (prefixCount S n : ℝ) := Nat.cast_nonneg _
  have hnonneg : 0 ≤ 2 * (prefixCount S n : ℝ) - (sumRep S n : ℝ) := by linarith
  rw [sumRep_univ_sub_sumRep_univ_diff, abs_of_nonneg hnonneg]

/-- Only ordered pairs with at least one coordinate in `S` can change their contribution.
The term `sumRep S n` corrects for counting pairs with both coordinates in `S` twice. -/
theorem abs_sumRep_sub_le_sparse_change {A B S : Set ℕ}
    (h : ∀ x, x ∉ S → (x ∈ A ↔ x ∈ B)) (n : ℕ) :
    |(sumRep A n : ℝ) - (sumRep B n : ℝ)| ≤
      2 * (prefixCount S n : ℝ) - (sumRep S n : ℝ) := by
  rw [← sumRep_univ_sub_sumRep_univ_diff]
  simp only [sumRep_real_eq_sum_range, ← Finset.sum_sub_distrib]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum ?_)
  intro x _
  by_cases hxy : x ∈ S ∨ n - x ∈ S
  · have hprod (T : Set ℕ) :
        0 ≤ (indicatorOne T x : ℝ) * (indicatorOne T (n - x) : ℝ) ∧
          (indicatorOne T x : ℝ) * (indicatorOne T (n - x) : ℝ) ≤ 1 := by
      by_cases hx : x ∈ T <;> by_cases hy : n - x ∈ T <;>
        norm_num [indicatorOne_eq_ite, hx, hy]
    have hdiff :
        |(indicatorOne A x : ℝ) * (indicatorOne A (n - x) : ℝ) -
          (indicatorOne B x : ℝ) * (indicatorOne B (n - x) : ℝ)| ≤ 1 := by
      rw [abs_le]
      exact ⟨by linarith [(hprod A).1, (hprod B).2], by linarith [(hprod A).2, (hprod B).1]⟩
    rcases hxy with hx | hy
    · simpa [indicatorOne_eq_ite, hx] using hdiff
    · simpa [indicatorOne_eq_ite, hy] using hdiff
  · have hx : x ∉ S := fun hx => hxy (Or.inl hx)
    have hy : n - x ∉ S := fun hy => hxy (Or.inr hy)
    simp [indicatorOne_eq_ite, hx, hy, h x hx, h (n - x) hy]

private theorem real_log_nat_nonneg (n : ℕ) : 0 ≤ Real.log n := by
  cases n with
  | zero => simp
  | succ n =>
    apply Real.log_nonneg
    exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)

/-- Every change confined to `S` has vanishing normalized difference if and only if
`S` has sublogarithmic prefix count. -/
theorem sumRep_sparse_change_iff (S : Set ℕ) :
    (∀ A B : Set ℕ, (∀ x, x ∉ S → (x ∈ A ↔ x ∈ B)) →
      Filter.Tendsto (fun n : ℕ => ((sumRep A n : ℝ) - (sumRep B n : ℝ)) / Real.log n)
        Filter.atTop (nhds 0)) ↔
    Filter.Tendsto (fun n : ℕ => (prefixCount S n : ℝ) / Real.log n) Filter.atTop (nhds 0) := by
  constructor
  · intro h
    have hlim := h Set.univ (Set.univ \ S) (fun x hx => by simp [hx])
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    · exact Filter.Eventually.of_forall fun n =>
        div_nonneg (Nat.cast_nonneg _) (real_log_nat_nonneg n)
    · apply Filter.Eventually.of_forall
      intro n
      apply div_le_div_of_nonneg_right _ (real_log_nat_nonneg n)
      rw [sumRep_univ_sub_sumRep_univ_diff]
      have hrep : (sumRep S n : ℝ) ≤ (prefixCount S n : ℝ) := by
        exact_mod_cast sumRep_le_prefixCount S n
      linarith
  · intro hS A B h
    have hbound (n : ℕ) :
        |((sumRep A n : ℝ) - (sumRep B n : ℝ)) / Real.log n| ≤
          2 * ((prefixCount S n : ℝ) / Real.log n) := by
      have hlog := real_log_nat_nonneg n
      rw [abs_div, abs_of_nonneg hlog, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right
        ((abs_sumRep_sub_le_sparse_change h n).trans
          (sub_le_self _ (Nat.cast_nonneg (sumRep S n)))) hlog
    have hupper : Filter.Tendsto (fun n : ℕ => 2 * ((prefixCount S n : ℝ) / Real.log n))
        Filter.atTop (nhds 0) := by
      simpa only [mul_zero] using hS.const_mul (2 : ℝ)
    have hlower : Filter.Tendsto (fun n : ℕ => -(2 * ((prefixCount S n : ℝ) / Real.log n)))
        Filter.atTop (nhds 0) := by
      simpa only [neg_zero] using hupper.neg
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower hupper
      (Filter.Eventually.of_forall fun n => (abs_le.mp (hbound n)).1)
      (Filter.Eventually.of_forall fun n => (abs_le.mp (hbound n)).2)

/-- A change on a set with sublogarithmic prefix count preserves the normalized limit. -/
theorem sumRep_tendsto_of_sparse_change {A B S : Set ℕ} {c : ℝ}
    (h : ∀ x, x ∉ S → (x ∈ A ↔ x ∈ B))
    (hS : Filter.Tendsto (fun n : ℕ => (prefixCount S n : ℝ) / Real.log n) Filter.atTop (nhds 0))
    (hA : Filter.Tendsto (fun n : ℕ => (sumRep A n : ℝ) / Real.log n) Filter.atTop (nhds c)) :
    Filter.Tendsto (fun n : ℕ => (sumRep B n : ℝ) / Real.log n) Filter.atTop (nhds c) := by
  have hdiff := (sumRep_sparse_change_iff S).2 hS A B h
  simpa only [sub_div, sub_sub_cancel, sub_zero] using hA.sub hdiff

end Erdos66

/- Adapted from MathLab erdos-66-limit-v1.0.0, lean/Erdos66/Ideal.lean.
   Copyright (c) 2026 Chengyi Fang. MIT; see LICENSE. -/
module

public import Erdos66.Fang.Arcsine
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Set.Card

/-! The ideal weights of §§1, 6 and 8, including control of the omitted
ends of the antidiagonal. At zero the total division convention gives zero. -/

@[expose] public section
open Finset Real Filter
open scoped Topology Classical

noncomputable section
namespace Erdos66.Fang
open Arcsine

def weight (c : ℝ) (x : ℕ) : ℝ := √(c * log ((x : ℝ) + 2) / (π * x))

def ideal (c : ℝ) (n : ℕ) : ℝ :=
  ∑ p ∈ antidiagonal n, weight c p.1 * weight c p.2

@[simp] theorem weight_zero (c : ℝ) : weight c 0 = 0 := by simp [weight]
theorem weight_nonneg (c : ℝ) (x : ℕ) : 0 ≤ weight c x := sqrt_nonneg _

theorem weight_sq {c : ℝ} (hc : 0 < c) (x : ℕ) :
    weight c x ^ 2 = c * log ((x : ℝ) + 2) / (π * x) := by
  have hl : 0 ≤ log ((x : ℝ) + 2) := log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) x])
  exact sq_sqrt (by positivity)

theorem weight_upper {c : ℝ} (hc : 0 < c) {x n : ℕ} (hx : x+1 ≤ n) :
    weight c (x+1) ≤ √(c * log ((n : ℝ) + 2)) * b x := by
  have hl : 0 ≤ log ((n : ℝ) + 2) := log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have he := log_le_log (by positivity : 0 < ((x+1 : ℕ) : ℝ) + 2)
    (add_le_add_left (Nat.cast_le.mpr hx) 2)
  apply (sqrt_le_left (mul_nonneg (sqrt_nonneg _) (pos x).le)).mpr
  rw [mul_pow, sq_sqrt (by positivity), div_le_iff₀ (by positivity)]
  calc
    _ ≤ c * log ((n : ℝ) + 2) := mul_le_mul_of_nonneg_left he hc.le
    _ ≤ c * log ((n : ℝ) + 2) * (π * ((x : ℝ)+1) * b x ^ 2) :=
      le_mul_of_one_le_right (by positivity) (lower x)
    _ = _ := by rw [Nat.cast_succ]; ring

theorem ideal_shift (c : ℝ) (n : ℕ) :
    ideal c (n + 2) = ∑ p ∈ antidiagonal n, weight c (p.1+1) * weight c (p.2+1) := by
  rw [ideal, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ']
  simp

theorem shifted_product_le {c : ℝ} (hc : 0 < c) {p : ℕ × ℕ} {n : ℕ}
    (hp : p ∈ antidiagonal n) :
    weight c (p.1+1) * weight c (p.2+1) ≤
    (c * log (((n+2 : ℕ) : ℝ) + 2)) * (b p.1 * b p.2) := by
  have he := mem_antidiagonal.mp hp
  have h1 := weight_upper hc (by omega : p.1+1 ≤ n+2)
  have h2 := weight_upper hc (by omega : p.2+1 ≤ n+2)
  refine (mul_le_mul h1 h2 (weight_nonneg _ _) (mul_nonneg (sqrt_nonneg _) (pos _).le)).trans ?_
  rw [mul_mul_mul_comm, Real.mul_self_sqrt]
  exact mul_nonneg hc.le (log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (n+2)]))

theorem ideal_upper {c : ℝ} (hc : 0 < c) {n : ℕ} (hn : 2 ≤ n) :
    ideal c n ≤ c * log ((n : ℝ) + 2) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [ideal_shift]
  refine (sum_le_sum fun _ hp ↦ shifted_product_le hc hp).trans ?_
  rw [← mul_sum, convolution, mul_one]

theorem tendsto_log_nat : Tendsto (fun n : ℕ ↦ Real.log n) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

theorem log_add_two_ratio :
    Tendsto (fun n : ℕ ↦ log ((n : ℝ) + 2) / log n) atTop (𝓝 1) := by
  have h : Tendsto (fun n : ℕ ↦ log ((n : ℝ) + 2) - log n) atTop (𝓝 0) :=
    (tendsto_log_comp_add_sub_log 2).comp tendsto_natCast_atTop_atTop
  have hh := (h.div_atTop tendsto_log_nat).add_const 1
  rw [zero_add] at hh
  refine hh.congr' ?_
  filter_upwards [tendsto_log_nat.eventually (eventually_gt_atTop 0)] with n hn
  rw [sub_div, div_self hn.ne', sub_add_cancel]

end Erdos66.Fang

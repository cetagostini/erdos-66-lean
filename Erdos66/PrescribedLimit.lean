module

public import Erdos66.Analysis.Convolution
public import Erdos66.Compactness
public import Erdos66.Fang.ExperimentLimit
public import Erdos66.Fang.RemoteFar
public import Erdos66.Oracle.Transfer

/-!
# One infinite set for every positive limit

We apply the repository's prefix compactness theorem to stage estimates, not to
choices of random labels. A prefix of length `n + 1` is tested only on stages whose
whole dependency interval has already ended. In particular no consistency of
independently sampled finite witnesses is required.

The diagonal choice of accuracies and the tail estimate adapt the argument of
MathLab erdos-66-limit-v1.0.0, `Compact.lean` and `FullTail.lean`.
Copyright (c) 2026 Chengyi Fang. MIT; see `Fang/LICENSE`.
-/

@[expose] public section

namespace Erdos66
open Finset Filter Real
open scoped Classical Topology

namespace Fang
open Grid

namespace Experiment

private theorem choose_good {B : ℕ → ℕ} {A : Library} {c : ℝ}
    (hc : 0 < c) (ht : Timing c B) (hA : Prepared B A) :
    ∃ D : Set ℕ, 0 ∉ D ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, StageGood c (X B) D j ε := by
  obtain ⟨a, ha, ha'⟩ := choose_slow (fun k : ℕ ↦
    all_errors hc ht hA (far hc ht hA) (η := 1/((k : ℝ)+1)) (by positivity))
  let e (j : ℕ) := (1 : ℝ) / ((a j : ℝ)+1)
  have he : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat.comp ha
  obtain ⟨J, hJ⟩ := eventually_atTop.1 ha'
  let P (n : ℕ) (D : Set ℕ) :=
    0 ∉ D ∧ ∀ j ≥ J, X B (j+2) ≤ n → StageGood c (X B) D j (e j)
  have hloc : ∀ n D E, (∀ k ≤ n, k ∈ D ↔ k ∈ E) → (P n D ↔ P n E) := by
    intro n D E h
    refine and_congr (not_congr (h 0 (Nat.zero_le n))) ?_
    refine forall_congr' fun j ↦ forall_congr' fun _ ↦ forall_congr' fun hj ↦ ?_
    exact stageGood_local (strict_X B) (fun x hx ↦ h x (hx.le.trans hj))
  have hfin : ∀ M : ℕ, 0 ≤ M → ∃ D, ∀ n ∈ Set.Icc 0 M, P n D := by
    intro M _
    let N := M + 1
    obtain ⟨C, _, hC⟩ := exists_finite_horizon
      (bernoulli_law _ _ (prob hc ht hA (N+1))).nonneg (bernoulli_total _ _) (J := J) (N := N)
      (E := fun j C ↦ ¬ StageGood c (X B) (selected B A C) j (e j))
      (fun j hj ↦ hJ j (mem_Ico.mp hj).1 N (mem_Ico.mp hj).2)
    refine ⟨selected B A C, fun n hn ↦ ⟨zero_notMem B A C, ?_⟩⟩
    intro j hj hX
    have hjM : j + 2 ≤ M := ((strict_X B).id_le (j+2)).trans (hX.trans hn.2)
    have hjN : j < N := Nat.lt_succ_of_le ((Nat.le_add_right j 2).trans hjM)
    exact not_not.mp (hC j (mem_Ico.mpr ⟨hj, hjN⟩))
  obtain ⟨D, hD⟩ := exists_set_forall_ge_of_local_finite_approx P 0 hloc hfin
  refine ⟨D, (hD 0 (by decide)).1, ?_⟩
  intro ε hε
  filter_upwards [eventually_ge_atTop J, he.eventually (gt_mem_nhds hε)] with j hj hsmall
  exact stageGood_mono ((hD _ (Nat.zero_le (X B (j+2)))).2 j hj le_rfl)
    (le_of_lt hsmall) (X_pos B (j+1))

end Experiment

private theorem conv_eq_sumRep (D : Set ℕ) (n : ℕ) :
    conv (memWeight D) (memWeight D) n = (sumRep D n : ℝ) := by
  have h (x : ℕ) : (indicatorOne D x : ℝ) = memWeight D x := by
    by_cases hx : x ∈ D <;> simp [indicatorOne, memWeight, hx]
  simp only [sumRep, sumConv, conv, Nat.cast_sum, Nat.cast_mul, h]

/-- The analytic implication uses set tests only. -/
theorem prescribed_of_finite_digit (hf : Digit.FiniteInput) (c : ℝ) (hc : 0 < c) :
    ∃ D : Set ℕ, 0 ∉ D ∧ Tendsto (fun n : ℕ ↦ (sumRep D n : ℝ) / log n) atTop (𝓝 c) := by
  obtain ⟨B, A, ht, hA⟩ := schedule_exists hf c
  obtain ⟨D, h0, h⟩ := Experiment.choose_good hc ht hA
  refine ⟨D, h0, ?_⟩
  have hd : Tendsto (fun n : ℕ ↦ (conv (memWeight D) (memWeight D) n - ideal c n) /
      log n) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε he
    have he' : 0 < ε/20 := by positivity
    filter_upwards [tail_estimate hc (strict_X B) (gap_X B) he' (h _ he'),
      tendsto_log_nat.eventually (eventually_gt_atTop 0)] with n hn hn'
    rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hn', div_lt_iff₀ hn']
    exact hn.trans_lt (by linarith [mul_pos he hn'])
  have hi : Tendsto (fun n : ℕ ↦ ideal c n / log n) atTop (𝓝 c) :=
    weightedConvTendsto c hc (weight c)
      ⟨weight_zero c, fun x _ ↦ by rw [weight, add_comm (x : ℝ) 2]⟩
  have h' := hd.add hi
  rw [zero_add] at h'
  refine h'.congr fun n ↦ ?_
  rw [sub_div, sub_add_cancel, conv_eq_sumRep]

end Fang

/-- Every positive real occurs, even with zero excluded from the set. -/
theorem prescribed_sumRep_limit (c : ℝ) (hc : 0 < c) :
    ∃ D : Set ℕ, 0 ∉ D ∧ Tendsto (fun n : ℕ ↦ (sumRep D n : ℝ) / log n) atTop (𝓝 c) :=
  Fang.prescribed_of_finite_digit Oracle.finite_digit c hc

end Erdos66

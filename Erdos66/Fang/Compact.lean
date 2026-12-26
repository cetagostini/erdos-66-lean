/- Adapted from MathLab erdos-66-limit-v1.0.0, lean/Erdos66/Compact.lean.
   Copyright (c) 2026 Chengyi Fang. MIT; see LICENSE. -/
module

public import Erdos66.Fang.FullTail
public import Erdos66.Fang.Bernoulli
public import Mathlib.Analysis.SpecificLimits.Basic

/-! Uniform choice of accuracies, stage locality and a finite simultaneous witness. -/

@[expose] public section
noncomputable section
open Finset Filter Real
open scoped Topology Classical
namespace Erdos66.Fang

theorem choose_slow {P : ℕ → ℕ → Prop} (h : ∀ k, ∀ᶠ j in atTop, P k j) :
    ∃ a : ℕ → ℕ, Tendsto a atTop atTop ∧ ∀ᶠ j in atTop, P (a j) j := by
  refine ⟨fun j ↦ Nat.findGreatest (fun k ↦ P k j) j, tendsto_atTop.2 ?_, ?_⟩
  · intro k
    filter_upwards [h k, eventually_ge_atTop k] with j hj hkj
    exact Nat.le_findGreatest (P := fun k ↦ P k j) hkj hj
  · filter_upwards [h 0] with j hj
    exact Nat.findGreatest_spec (P := fun k ↦ P k j) (Nat.zero_le j) hj

theorem cut_eq_on_prefix {A B : Set ℕ} {a b m : ℕ} (hb : b ≤ m)
    (h : ∀ x < m, x ∈ A ↔ x ∈ B) :
    cut (memWeight A) a b = cut (memWeight B) a b := by
  funext x
  unfold cut
  split_ifs with hx
  · simp only [memWeight, h x (hx.2.trans_le hb)]
  · exact rfl

theorem stageGood_local {c : ℝ} {X : ℕ → ℕ} (hX : StrictMono X)
    {A B : Set ℕ} {j : ℕ} {ε : ℝ} (h : ∀ x < X (j+2), x ∈ A ↔ x ∈ B) :
    StageGood c X A j ε ↔ StageGood c X B j ε := by
  unfold StageGood
  dsimp only
  rw [cut_eq_on_prefix le_rfl h, cut_eq_on_prefix (hX.monotone (by omega : j+1 ≤ j+2)) h,
    cut_eq_on_prefix (hX.monotone (by omega : j ≤ j+2)) h]

theorem exists_avoiding {Ω : Type*} {s : Finset Ω} {w : Ω → ℝ} (hs : ∑ x ∈ s, w x = 1)
    {E : Ω → Prop} (h : eventMass s w E < 1) : ∃ x ∈ s, ¬ E x := by
  by_contra! hh
  rw [eventMass, filter_true_of_mem hh, hs] at h
  exact (lt_irrefl _ h)

theorem exists_finite_horizon {Ω : Type*} {s : Finset Ω} {w : Ω → ℝ}
    (hw : ∀ x ∈ s, 0 ≤ w x) (hs : ∑ x ∈ s, w x = 1)
    {E : ℕ → Ω → Prop} {J N : ℕ}
    (h : ∀ j ∈ Ico J N, eventMass s w (E j) ≤ (1/4 : ℝ) * (1/2)^j) :
    ∃ x ∈ s, ∀ j ∈ Ico J N, ¬ E j x := by
  have h₁ : eventMass s w (fun x ↦ ∃ j ∈ Ico J N, E j x) < 1 := by
    refine (eventMass_union_bound hw (Ico J N) E).trans_lt ((sum_le_sum h).trans_lt ?_)
    rw [← mul_sum]
    have h₂ : (∑ j ∈ Ico J N, (1 / 2 : ℝ)^j) ≤ ∑ j ∈ range N, (1 / 2 : ℝ)^j :=
      sum_le_sum_of_subset_of_nonneg (fun _ hm ↦ mem_range.mpr (mem_Ico.mp hm).2)
        fun _ _ _ ↦ by positivity
    linarith [sum_geometric_two_le N]
  obtain ⟨x,hx,hx'⟩ := exists_avoiding hs h₁
  exact ⟨x,hx,fun j hj h' ↦ hx' ⟨j,hj,h'⟩⟩

end Erdos66.Fang

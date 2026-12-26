/- Adapted from MathLab erdos-66-limit-v1.0.0, lean/Erdos66/ExperimentLimit.lean.
   Copyright (c) 2026 Chengyi Fang. MIT; see LICENSE. -/
module

public import Erdos66.Fang.StageErrors

/-! A summable failure bound on all ordered targets, uniform in the finite horizon. -/

@[expose] public section
noncomputable section
open Finset Filter Real
open scoped Classical Topology
namespace Erdos66.Fang.Experiment
open Grid

variable {B : ℕ → ℕ} {A : Library} {c η : ℝ}

theorem all_errors (hc : 0 < c) (ht : Timing c B) (hA : Prepared B A) (hf : Far c B A)
    (he : 0 < η) :
    ∀ᶠ j : ℕ in atTop, ∀ N > j,
      eventMass (S B (N+1)).powerset (bernoulliWeight (S B (N+1)) (p c B A))
        (fun C ↦ ¬StageGood c (X B) (selected B A C) j η) ≤ (1/4:ℝ)*(1/2)^j := by
  obtain ⟨γ,hγ,htail⟩ := near hc ht hA he
  obtain ⟨J,hJ⟩ := eventually_atTop.mp htail
  filter_upwards [eventually_ge_atTop J,exponential B hγ,inverse_sq B,hf η he]
    with j hj hγ' hu hfar
  intro N hN
  have h₁ := (hJ (j+1) (by omega) _ (neighbors_refl _) (N+1) (by omega)).trans hγ'
  have h₂ := (hJ j hj _ (neighbors_succ _) (N+1) (by omega)).trans hγ'
  have h₃ := (hfar (N+1) (by omega)).trans hu
  have hw := (bernoulli_law _ _ (prob hc ht hA (N+1))).nonneg
  refine (eventMass_mono hw (fun C _ h ↦ union C h)).trans ((eventMass_or hw _ _).trans ?_)
  refine (add_le_add ((eventMass_or hw _ _).trans (add_le_add h₁ h₂)) h₃).trans ?_
  linarith [pow_nonneg (by norm_num : (0:ℝ) ≤ 1/2) j]

end Erdos66.Fang.Experiment

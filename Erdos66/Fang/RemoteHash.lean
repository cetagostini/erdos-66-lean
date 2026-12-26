/- Adapted from MathLab erdos-66-limit-v1.0.0, lean/Erdos66/RemoteHash.lean.
   Copyright (c) 2026 Chengyi Fang. MIT; see LICENSE. -/
module

public import Erdos66.Fang.RemoteCyclic

/-! A site determines the complementary summand uniquely. -/

@[expose] public section

open Finset Real
open scoped Classical
noncomputable section

namespace Erdos66.Fang.Remote

variable {q : ℕ} {P : Finset ℕ}

def hit (q : ℕ) (P : Finset ℕ) (v x : ℕ) : Prop :=
  ∃ y ∈ P, (y+x) % q = v

theorem cyclic_card_hit (hp : ∀ y ∈ P, y < q) (D : Finset ℕ) (v : ℕ) :
    (cyclicPairs q P D v).card = (D.filter (hit q P v)).card := by
  refine card_bij (fun z _ ↦ z.2) ?_ ?_ ?_
  · intro z hz
    obtain ⟨⟨hy,hx⟩,h⟩ := mem_cyclicPairs.mp hz
    exact mem_filter.mpr ⟨hx,z.1,hy,h⟩
  · rintro ⟨y,x⟩ hz ⟨y',x'⟩ hz' hxx
    change x = x' at hxx
    subst x'
    obtain ⟨⟨hy,_⟩,he⟩ := mem_cyclicPairs.mp hz
    obtain ⟨⟨hy',_⟩,he'⟩ := mem_cyclicPairs.mp hz'
    have h : y + x ≡ y' + x [MOD q] := he.trans he'.symm
    exact Prod.ext ((Nat.ModEq.add_right_cancel' x h).eq_of_lt_of_lt (hp y hy) (hp y' hy')) rfl
  · intro x hx
    obtain ⟨hx',y,hy,h⟩ := mem_filter.mp hx
    exact ⟨(y,x),mem_cyclicPairs.mpr ⟨⟨hy,hx'⟩,h⟩,rfl⟩

end Erdos66.Fang.Remote

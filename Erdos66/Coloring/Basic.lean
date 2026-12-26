module

public import Mathlib

/-! # Signs and fields of odd characteristic -/

@[expose] public section

namespace Erdos66

/-- Converts a Boolean value into the integer sign 1 for true and -1 for false. -/
noncomputable def boolSign : Bool → ℤ := fun (b : Bool) => cond b (1 : ℤ) (-(1 : ℤ))

/-- For every odd prime p, the element 2 is nonzero in ZMod p. -/
theorem zmod_two_ne_zero_of_odd_prime : ∀ (p : ℕ), Nat.Prime p → p ≠ 2 → (2 : ZMod p) ≠ 0 := by
  intro p hp hp2 hzero
  -- Translate 2 = 0 in ZMod p into the divisibility relation p ∣ 2.
  have hdvd : p ∣ 2 := by
    have hcast : ((2 : ℕ) : ZMod p) = 0 := by
      simpa using hzero
    exact (ZMod.natCast_eq_zero_iff 2 p).mp hcast
  -- Every prime dividing 2 must equal 2.
  have hle : p ≤ 2 := Nat.le_of_dvd Nat.zero_lt_two hdvd
  have hge : 2 ≤ p := Nat.Prime.two_le hp
  exact hp2 (Nat.le_antisymm hle hge)

end Erdos66

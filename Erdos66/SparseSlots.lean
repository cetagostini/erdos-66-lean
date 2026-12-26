module

public import Erdos66.SparseChanges

/-! # Sparse Slots -/

@[expose] public section

namespace Erdos66

/-- The start of the slot of length `k + 1`. -/
def slot (k : ℕ) : ℕ := 2 ^ ((k + 1) ^ 3)

/-- The union of the slots on which membership may be prescribed. -/
def slotMask : Set ℕ := {x | ∃ k : ℕ, slot k ≤ x ∧ x ≤ slot k + k}

private theorem lt_slot (k : ℕ) : k < slot k := by
  have hk : k ≤ (k + 1) ^ 3 := calc
    k ≤ k + 1 := Nat.le_succ k
    _ = (k + 1) ^ 1 := (pow_one _).symm
    _ ≤ (k + 1) ^ 3 := Nat.pow_le_pow_right (Nat.succ_pos k) (by decide)
  exact Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hk)

private theorem slot_end_lt_next (k : ℕ) : slot k + k < slot (k + 1) := by
  have he : (k + 1) ^ 3 < (k + 1 + 1) ^ 3 :=
    Nat.pow_lt_pow_left (Nat.lt_succ_self (k + 1)) (by decide)
  calc
    slot k + k < slot k + slot k := Nat.add_lt_add_left (lt_slot k) _
    _ = (2 : ℕ) ^ ((k + 1) ^ 3 + 1) := by
      simpa only [slot, Nat.mul_two] using (pow_succ (2 : ℕ) ((k + 1) ^ 3)).symm
    _ ≤ slot (k + 1) := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (Nat.succ_le_of_lt he)

private theorem slot_strictMono : StrictMono slot :=
  strictMono_nat_of_lt_succ fun k => by
    have h := slot_end_lt_next k
    omega

private theorem exists_slot_bracket {n : ℕ} (hn : slot 0 ≤ n) :
    ∃ k : ℕ, slot k ≤ n ∧ n < slot (k + 1) := by
  have he : ∃ k : ℕ, n < slot (k + 1) :=
    ⟨n, (Nat.lt_succ_self n).trans (lt_slot (n + 1))⟩
  refine ⟨Nat.find he, ?_, Nat.find_spec he⟩
  cases h : Nat.find he with
  | zero => exact hn
  | succ k =>
    exact le_of_not_gt (Nat.find_min he (show k < Nat.find he by omega))

private theorem prefixCount_slotMask_le {n k : ℕ} (hn : n < slot (k + 1)) :
    prefixCount slotMask n ≤ (k + 1) ^ 2 := by
  classical
  let F := (Finset.range (n + 1)).filter (fun x => x ∈ slotMask)
  let R := Finset.range (k + 1)
  let f : ℕ × ℕ → ℕ := fun p => slot p.1 + p.2
  have hsub : F ⊆ (R ×ˢ R).image f := by
    intro x hx
    change x ∈ (Finset.range (n + 1)).filter (fun x => x ∈ slotMask) at hx
    obtain ⟨hxR, hxM⟩ := Finset.mem_filter.mp hx
    have hxn := Finset.mem_range.mp hxR
    change ∃ i : ℕ, slot i ≤ x ∧ x ≤ slot i + i at hxM
    obtain ⟨i, hi, hxi⟩ := hxM
    have hik : i ≤ k := by
      by_contra! hki
      have hle : slot (k + 1) ≤ slot i := slot_strictMono.monotone (by omega)
      omega
    refine Finset.mem_image.mpr ⟨(i, x - slot i), Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
    · exact Finset.mem_range.mpr (by omega)
    · exact Finset.mem_range.mpr (by omega)
    · change slot i + (x - slot i) = x
      omega
  calc
    prefixCount slotMask n = F.card := prefixCount_eq_card_filter _ _
    _ ≤ ((R ×ˢ R).image f).card := Finset.card_le_card hsub
    _ ≤ (R ×ˢ R).card := Finset.card_image_le
    _ = (k + 1) ^ 2 := by simp [R, pow_two]

/-- The slots contain `o(log n)` natural numbers up to `n`. -/
theorem slotMask_sparse :
    Filter.Tendsto (fun n : ℕ => (prefixCount slotMask n : ℝ) / Real.log n)
      Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hεlog : 0 < ε * Real.log 2 := mul_pos hε hlog2
  obtain ⟨K, hK⟩ := exists_nat_gt (1 / (ε * Real.log 2))
  refine ⟨slot K, ?_⟩
  intro n hn
  obtain ⟨k, hk, hnext⟩ :=
    exists_slot_bracket ((slot_strictMono.monotone (Nat.zero_le K)).trans hn)
  have hKk : K ≤ k := by
    by_contra! h
    have hle : slot (k + 1) ≤ slot K := slot_strictMono.monotone (by omega)
    omega
  let t : ℝ := ((k + 1 : ℕ) : ℝ)
  have ht : 0 < t := by dsimp only [t]; positivity
  have hKt : (K : ℝ) ≤ t := by
    dsimp only [t]
    exact_mod_cast (hKk.trans (Nat.le_succ k))
  have htε : 1 < t * (ε * Real.log 2) :=
    (div_lt_iff₀ hεlog).mp (hK.trans_le hKt)
  have hlog : t ^ 3 * Real.log 2 ≤ Real.log (n : ℝ) := by
    have hp : 0 < (slot k : ℝ) := by
      exact_mod_cast ((Nat.zero_le k).trans_lt (lt_slot k))
    have hn' : (slot k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk
    simpa only [slot, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, t] using
      Real.log_le_log hp hn'
  have hlogpos : 0 < Real.log (n : ℝ) := (mul_pos (pow_pos ht _) hlog2).trans_le hlog
  have hcount : (prefixCount slotMask n : ℝ) ≤ t ^ 2 := by
    dsimp only [t]
    exact_mod_cast (prefixCount_slotMask_le hnext)
  have hsmall : (prefixCount slotMask n : ℝ) < ε * Real.log (n : ℝ) := calc
    (prefixCount slotMask n : ℝ) ≤ t ^ 2 := hcount
    _ = t ^ 2 * 1 := (mul_one _).symm
    _ < t ^ 2 * (t * (ε * Real.log 2)) := mul_lt_mul_of_pos_left htε (pow_pos ht _)
    _ = ε * (t ^ 3 * Real.log 2) := by ring
    _ ≤ ε * Real.log (n : ℝ) := mul_le_mul_of_nonneg_left hlog hε.le
  have hnonneg : 0 ≤ (prefixCount slotMask n : ℝ) / Real.log (n : ℝ) :=
    div_nonneg (Nat.cast_nonneg _) hlogpos.le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
  exact (div_lt_iff₀ hlogpos).2 hsmall

private theorem slot_add_mem_slotMask {k i : ℕ} (hi : i ≤ k) : slot k + i ∈ slotMask :=
  ⟨k, by omega, by omega⟩

private theorem slot_offset_inj {k i l j : ℕ} (hi : i ≤ k) (hj : j ≤ l)
    (h : slot k + i = slot l + j) : k = l ∧ i = j := by
  have index_le (a b s t : ℕ) (hs : s ≤ a) (hab : slot a + s = slot b + t) : b ≤ a := by
    by_contra! hlt
    have hle : slot (a + 1) ≤ slot b := slot_strictMono.monotone (by omega)
    have hgap := slot_end_lt_next a
    omega
  have hkl := le_antisymm (index_le l k j i hj h.symm) (index_le k l i j hi h)
  subst l
  exact ⟨rfl, by omega⟩

/-- Prescribing all slot entries in one set preserves the representation limit,
membership outside the mask, and membership of zero. -/
theorem exists_sumRep_tendsto_with_slots {A : Set ℕ} {c : ℝ} (P : ℕ → ℕ → Prop)
    (hA : Filter.Tendsto (fun n : ℕ => (sumRep A n : ℝ) / Real.log n)
      Filter.atTop (nhds c)) :
    ∃ B : Set ℕ,
      Filter.Tendsto (fun n : ℕ => (sumRep B n : ℝ) / Real.log n) Filter.atTop (nhds c) ∧
      (∀ x, x ∉ slotMask → (x ∈ A ↔ x ∈ B)) ∧
      (0 ∈ A ↔ 0 ∈ B) ∧
      (∀ k i : ℕ, i ≤ k → (slot k + i ∈ B ↔ P k i)) := by
  let B : Set ℕ := {x | (x ∈ A ∧ x ∉ slotMask) ∨ ∃ k i : ℕ, i ≤ k ∧ x = slot k + i ∧ P k i}
  have hagree (x : ℕ) (hx : x ∉ slotMask) : x ∈ A ↔ x ∈ B := by
    refine ⟨fun h => Or.inl ⟨h, hx⟩, ?_⟩
    rintro (⟨h, _⟩ | ⟨k, i, hi, rfl, _⟩)
    · exact h
    · exact (hx (slot_add_mem_slotMask hi)).elim
  have hzero : (0 : ℕ) ∉ slotMask := by
    rintro ⟨k, hk, _⟩
    have h := lt_slot k
    omega
  refine ⟨B, sumRep_tendsto_of_sparse_change hagree slotMask_sparse hA, hagree,
    hagree 0 hzero, ?_⟩
  intro k i hi
  refine ⟨?_, fun hp => Or.inr ⟨k, i, hi, rfl, hp⟩⟩
  rintro (⟨_, hx⟩ | ⟨l, j, hj, h, hp⟩)
  · exact (hx (slot_add_mem_slotMask hi)).elim
  · obtain ⟨hkl, hij⟩ := slot_offset_inj hi hj h
    subst l
    subst j
    exact hp

end Erdos66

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

private theorem slot_end_lt_triple (k : ℕ) : slot k + k < 3 * slot k := by
  have h := lt_slot k
  omega

private theorem triple_slot_lt_next (k : ℕ) : 3 * slot k < slot (k + 1) := by
  have he : (k + 1) ^ 3 + 2 ≤ (k + 1 + 1) ^ 3 := by
    nlinarith [Nat.zero_le k, Nat.zero_le (k ^ 2)]
  calc
    3 * slot k < 4 * slot k := by
      have h := lt_slot k
      omega
    _ = (2 : ℕ) ^ ((k + 1) ^ 3 + 2) := by
      rw [pow_add, slot]
      exact Nat.mul_comm 4 _
    _ ≤ slot (k + 1) := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) he

private theorem slot_end_lt_next (k : ℕ) : slot k + k < slot (k + 1) :=
  (slot_end_lt_triple k).trans (triple_slot_lt_next k)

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

private def slotCodeMask : Set ℕ := Set.range fun k : ℕ => 3 * slot k

private theorem slot_add_not_mem_slotCodeMask {k i : ℕ} (hi : i ≤ k) :
    slot k + i ∉ slotCodeMask := by
  rintro ⟨l, hl⟩
  change 3 * slot l = slot k + i at hl
  rcases lt_or_ge l k with hlk | hkl
  · have h := (triple_slot_lt_next l).trans_le
      (slot_strictMono.monotone (Nat.succ_le_of_lt hlk))
    omega
  · have h := slot_strictMono.monotone hkl
    have hg := slot_end_lt_triple k
    omega

private theorem prefixCount_slotCodeMask_le (n : ℕ) :
    prefixCount slotCodeMask n ≤ prefixCount slotMask n := by
  classical
  have hdiv (k : ℕ) : 3 * slot k / 3 = slot k := Nat.mul_div_cancel_left _ (by decide)
  simp only [prefixCount_eq_card_filter]
  refine Finset.card_le_card_of_injOn (fun x : ℕ => x / 3) ?_ ?_
  · intro x hx
    obtain ⟨hxR, ⟨k, rfl⟩⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hx)
    have hxn : 3 * slot k < n + 1 := Finset.mem_range.mp hxR
    change 3 * slot k / 3 ∈ (Finset.range (n + 1)).filter (· ∈ slotMask)
    rw [hdiv]
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ⟨k, le_rfl, by omega⟩⟩
  · intro x hx y hy hxy
    obtain ⟨_, ⟨k, rfl⟩⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hx)
    obtain ⟨_, ⟨l, rfl⟩⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hy)
    change 3 * slot k / 3 = 3 * slot l / 3 at hxy
    simp only [hdiv] at hxy
    exact congrArg (3 * ·) hxy

private theorem slotCodeMask_sparse :
    Filter.Tendsto (fun n : ℕ => (prefixCount slotCodeMask n : ℝ) / Real.log n)
      Filter.atTop (nhds 0) := by
  refine squeeze_zero (fun n => div_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg n))
    ?_ slotMask_sparse
  intro n
  exact div_le_div_of_nonneg_right (by exact_mod_cast prefixCount_slotCodeMask_le n)
    (Real.log_natCast_nonneg n)

/-- At any realized limit, all slot words may be fixed while the values at
`3 * slot k` independently encode the indexing set. -/
theorem sumRep_word_family_of_limit {c : ℝ} {D : Set ℕ} (h0 : 0 ∉ D)
    (hD : Filter.Tendsto (fun n : ℕ => (sumRep D n : ℝ) / Real.log n)
      Filter.atTop (nhds c)) (P : ℕ → ℕ → Prop) :
    ∃ F : Set ℕ ↪ Set ℕ, ∀ T : Set ℕ, 0 ∉ F T ∧
      Filter.Tendsto (fun n : ℕ => (sumRep (F T) n : ℝ) / Real.log n)
        Filter.atTop (nhds c) ∧
      (∀ k i : ℕ, i ≤ k → (slot k + i ∈ F T ↔ P k i)) ∧
      ∀ k : ℕ, 3 * slot k ∈ F T ↔ k ∈ T := by
  obtain ⟨B, hB, _, hzB, hP⟩ := exists_sumRep_tendsto_with_slots P hD
  let f (T : Set ℕ) : Set ℕ := (B \ slotCodeMask) ∪ (fun k : ℕ => 3 * slot k) '' T
  have hagree (T : Set ℕ) (x : ℕ) (hx : x ∉ slotCodeMask) : x ∈ B ↔ x ∈ f T := by
    refine ⟨fun h => Or.inl ⟨h, hx⟩, ?_⟩
    rintro (⟨h, _⟩ | ⟨k, _, rfl⟩)
    · exact h
    · exact (hx ⟨k, rfl⟩).elim
  have hdecode (T : Set ℕ) (k : ℕ) : 3 * slot k ∈ f T ↔ k ∈ T := by
    refine ⟨?_, fun hk => Or.inr ⟨k, hk, rfl⟩⟩
    rintro (⟨_, hx⟩ | ⟨l, hl, h⟩)
    · exact (hx ⟨k, rfl⟩).elim
    · change 3 * slot l = 3 * slot k at h
      have hlk : l = k := slot_strictMono.injective (by omega)
      subst l
      exact hl
  have hinj : Function.Injective f := by
    intro S T h
    ext k
    rw [← hdecode S k, h, hdecode T k]
  refine ⟨⟨f, hinj⟩, fun T => ⟨?_, sumRep_tendsto_of_sparse_change (hagree T)
    slotCodeMask_sparse hB, ?_, hdecode T⟩⟩
  · have hzero : (0 : ℕ) ∉ slotCodeMask := by
      rintro ⟨k, hk⟩
      change 3 * slot k = 0 at hk
      have h := lt_slot k
      omega
    exact mt (hzB.trans (hagree T 0 hzero)).mpr h0
  · intro k i hi
    exact (hagree T _ (slot_add_not_mem_slotCodeMask hi)).symm.trans (hP k i hi)

end Erdos66

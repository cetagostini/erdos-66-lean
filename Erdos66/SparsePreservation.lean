module

public import Erdos66.LogPeak
public import Erdos66.SparseChanges

/-! # The sharp threshold for preserving actual limits

The full-set extremizer in `sumRep_sparse_change_iff` has an infinite normalized
representation count. To test preservation of *finite* limits we instead use
separated reflected copies of prefixes of the mask. If the mask has limit zero,
these copies attain twice its normalized prefix limsup, even when it is infinite.
-/

@[expose] public section

namespace Erdos66
open Filter Finset Real
open scoped Classical

/-- Arbitrary changes on a mask cost at most twice its logarithmic prefix limsup. -/
theorem sumRep_limsup_bound (S A B : Set ℕ) (h : ∀ x, x ∉ S → (x ∈ A ↔ x ∈ B)) :
    logPeak (fun n => |(sumRep A n : ℝ) - (sumRep B n : ℝ)|) ≤
      2 * logPeak (fun n => (prefixCount S n : ℝ)) := by
  refine logPeak_le_double (e := fun _ => 0) (by simp) fun n => ?_
  rw [add_zero]
  exact (abs_sumRep_sub_le_sparse_change h n).trans (sub_le_self _ (Nat.cast_nonneg _))

namespace Reflections

/-- Reflect the first `q + 1` positions in the target `2*q`. -/
private def block (S : Set ℕ) (q : ℕ) : Set ℕ :=
  {x | q ≤ x ∧ x ≤ 2*q ∧ 2*q-x ∈ S}

private noncomputable def starts (A : Set ℕ) (n : ℕ) :=
  (range (n+1)).filter fun x => x ∈ A ∧ n-x ∈ A

private theorem rep_card (A : Set ℕ) (n : ℕ) : sumRep A n = (starts A n).card := by
  have he : sumRep A n = ∑ x ∈ range (n+1), indicatorOne A x * indicatorOne A (n-x) :=
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun x y => indicatorOne A x * indicatorOne A y) n
  rw [he, starts, card_filter]
  refine sum_congr rfl fun x _ => ?_
  by_cases hx : x ∈ A <;> by_cases hy : n-x ∈ A <;> simp [indicatorOne, hx, hy]

private theorem rep_block_le (S : Set ℕ) (q n : ℕ) :
    sumRep (block S q) n ≤ sumRep S (4*q-n) := by
  rw [rep_card, rep_card]
  have facts {x} (hx : x ∈ starts (block S q) n) :
      x ≤ n ∧ x ≤ 2*q ∧ n-x ≤ 2*q ∧ 2*q-x ∈ S ∧ 2*q-(n-x) ∈ S := by
    obtain ⟨hr, h, h'⟩ := mem_filter.mp hx
    exact ⟨Nat.le_of_lt_succ (mem_range.mp hr), h.2.1, h'.2.1, h.2.2, h'.2.2⟩
  refine card_le_card_of_injOn (fun x => 2*q-x) ?_ ?_
  · intro x hx
    obtain ⟨h1,h2,h3,h4,h5⟩ := facts hx
    change 2*q-x ∈ starts S (4*q-n)
    refine mem_filter.mpr ⟨mem_range.mpr (by omega), h4, ?_⟩
    rwa [show 4*q-n-(2*q-x) = 2*q-(n-x) by omega]
  · intro x hx y hy hxy
    change 2*q-x = 2*q-y at hxy
    have hxq := (facts hx).2.1
    have hyq := (facts hy).2.1
    omega

/-- Count both orders. The two sets of first coordinates can meet only at `q`. -/
private theorem spike {S R : Set ℕ} {q : ℕ} (h : block S q ⊆ R) :
    2 * prefixCount S q ≤ sumRep (R ∪ S) (2*q) + 1 := by
  rw [prefixCount_eq_card_filter, rep_card]
  let P := (range (q+1)).filter (· ∈ S)
  let mirror (x : ℕ) := 2*q-x
  have small {x : ℕ} (hx : x ∈ P) : x ≤ q :=
    Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hx).1)
  have both {x : ℕ} (hx : x ∈ P) :
      x ∈ starts (R ∪ S) (2*q) ∧ mirror x ∈ starts (R ∪ S) (2*q) := by
    have hq := small hx
    have hs : x ∈ S := (mem_filter.mp hx).2
    have back : 2*q-(2*q-x) = x := by omega
    have hr : 2*q-x ∈ R := h ⟨by omega, by omega, back.symm ▸ hs⟩
    simp only [starts, mirror, mem_filter, mem_range, back]
    exact ⟨⟨by omega, Or.inr hs, Or.inl hr⟩, ⟨by omega, Or.inl hr, Or.inr hs⟩⟩
  have hsub : P ∪ P.image mirror ⊆ starts (R ∪ S) (2*q) := by
    intro x hx
    rcases mem_union.mp hx with hx | hx
    · exact (both hx).1
    · obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
      exact (both hy).2
  have hdiag : (P ∩ P.image mirror).card ≤ 1 := by
    refine card_le_one_iff_subset_singleton.mpr ⟨q, ?_⟩
    intro x hx
    obtain ⟨hx, him⟩ := mem_inter.mp hx
    obtain ⟨y, hy, rfl⟩ := mem_image.mp him
    have h₁ := small hx
    have h₂ := small hy
    rw [mem_singleton]
    unfold mirror at h₁ ⊢
    omega
  have hinj : Set.InjOn mirror P := by
    intro x hx y hy he
    have h₁ := small hx
    have h₂ := small hy
    unfold mirror at he
    omega
  have hcount := card_union_add_card_inter P (P.image mirror)
  rw [card_image_of_injOn hinj] at hcount
  change 2 * P.card ≤ _
  rw [two_mul, ← hcount]
  exact Nat.add_le_add (card_le_card hsub) hdiag

private theorem log_grows : Tendsto (fun n : ℕ => log (n : ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

private theorem log_box {m q : ℕ} (hq : 4 ≤ q) (hm : 0 < m) (hmq : m ≤ 4*q) :
    log (m : ℝ) ≤ 2 * log (q : ℝ) := by
  have h : m ≤ q^2 := hmq.trans (by rw [sq]; exact Nat.mul_le_mul_right q hq)
  simpa only [Real.log_pow, Nat.cast_ofNat] using
    Real.log_le_log (Nat.cast_pos.mpr hm) (show (m : ℝ) ≤ (q : ℝ)^2 by exact_mod_cast h)

/-- Control even small reflected sums; their arguments need not tend to infinity. -/
private theorem uniform_small {S : Set ℕ}
    (hz : Tendsto (fun n : ℕ => (sumRep S n : ℝ) / log n) atTop (nhds 0))
    {t : ℝ} (ht : 0 < t) :
    ∀ᶠ q : ℕ in atTop, ∀ m ≤ 4*q, (sumRep S m : ℝ) ≤ t * log q := by
  obtain ⟨M,hM⟩ := eventually_atTop.mp
    ((eventually_ge_atTop (2 : ℕ)).and (hz.eventually (gt_mem_nhds (half_pos ht))))
  filter_upwards [eventually_ge_atTop (4 : ℕ), log_grows.eventually_ge_atTop ((M : ℝ) / t)]
    with q hq hlog
  intro m hm
  by_cases h : M ≤ m
  · obtain ⟨hm2,hs⟩ := hM m h
    have hp : 0 < log (m : ℝ) := log_pos (by exact_mod_cast (show 1 < m by omega))
    have hb := (div_lt_iff₀ hp).mp hs
    nlinarith only [hb, mul_le_mul_of_nonneg_left (log_box hq (by omega) hm) ht.le]
  · have hb : sumRep S m ≤ M := by
      rw [rep_card, starts]
      exact (card_filter_le _ _).trans (by rw [card_range]; omega)
    exact (Nat.cast_le.mpr hb).trans ((div_le_iff₀' ht).mp hlog)

/-- In a gap before the next block, only the previous prefix can add pairs
besides those entirely inside the most recent block. -/
private theorem gap_bound {S : Set ℕ} {u : ℕ → ℕ} (hu : StrictMono u) {k n : ℕ}
    (hhi : n < u (k+2)) :
    (sumRep {x | ∃ j, x ∈ block S (u j)} n : ℝ) ≤
      sumRep S (4*u (k+1)-n) + 2 * ((2*u k+1 : ℕ) : ℝ) := by
  let E : Set ℕ := {x | x ≤ 2*u k ∨ n < x}
  have agree : ∀ x, x ∉ E → ((∃ j, x ∈ block S (u j)) ↔ x ∈ block S (u (k+1))) := by
    intro x hx
    refine ⟨?_, fun h => ⟨_, h⟩⟩
    rintro ⟨j,hj⟩
    have hjk : j = k+1 := by
      have hx1 : ¬ x ≤ 2*u k := fun h => hx (Or.inl h)
      have hx2 : ¬ n < x := fun h => hx (Or.inr h)
      have h1 := hj.1
      have h2 := hj.2.1
      by_cases h : j ≤ k
      · have := hu.monotone h; omega
      by_cases h' : k+2 ≤ j
      · have := hu.monotone h'; omega
      omega
    rwa [hjk] at hj
  have hcount : prefixCount E n ≤ 2*u k+1 := by
    rw [prefixCount_eq_card_filter, ← card_range (2*u k+1)]
    refine card_le_card fun x hx => ?_
    simp only [mem_filter, mem_range, E, Set.mem_ofPred_eq] at hx
    exact mem_range.mpr (by omega)
  have hchange := abs_sumRep_sub_le_sparse_change
    (A := {x | ∃ j, x ∈ block S (u j)}) (B := block S (u (k+1))) (S := E) agree n
  have hblock : (sumRep (block S (u (k+1))) n : ℝ) ≤ sumRep S (4*u (k+1)-n) :=
    Nat.cast_le.mpr (rep_block_le _ _ _)
  have hc : (prefixCount E n : ℝ) ≤ ((2*u k+1 : ℕ) : ℝ) := Nat.cast_le.mpr hcount
  linarith only [le_trans (le_abs_self _) hchange, hblock, hc, Nat.cast_nonneg (α := ℝ) (sumRep E n)]

/-- Thin any sequence tending to infinity so that its reflected blocks have
zero limit. The seed `u 0 = 4` need not belong to the sequence. -/
private theorem reflected_subsequence {S : Set ℕ}
    (hz : Tendsto (fun n : ℕ => (sumRep S n : ℝ) / log n) atTop (nhds 0))
    {v : ℕ → ℕ} (hv : Tendsto v atTop atTop) :
    ∃ (R : Set ℕ) (w : ℕ → ℕ),
      Tendsto (fun n : ℕ => (sumRep R n : ℝ) / log n) atTop (nhds 0) ∧
      Tendsto w atTop atTop ∧
      ∀ k, 2 * prefixCount S (v (w k)) ≤ sumRep (R ∪ S) (2*v (w k)) + 1 := by
  let t (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)
  have ht (k : ℕ) : 0 < t k := by unfold t; positivity
  have step (k m : ℕ) : ∃ i : ℕ, k ≤ i ∧ m < v i ∧ 4 ≤ v i ∧
      2 * ((2*m+1 : ℕ) : ℝ) ≤ t k * log (v i) ∧
      ∀ a ≤ 4*v i, (sumRep S a : ℝ) ≤ t k * log (v i) := by
    obtain ⟨i, hi, hm, h4, hlog, hs⟩ := ((eventually_ge_atTop k).and (hv.eventually
      ((eventually_gt_atTop m).and ((eventually_ge_atTop 4).and
        ((log_grows.eventually_ge_atTop (2 * ((2*m+1 : ℕ) : ℝ) / t k)).and
          (uniform_small hz (ht k))))))).exists
    exact ⟨i, hi, hm, h4, (div_le_iff₀' (ht k)).mp hlog, hs⟩
  choose pick hpick using step
  let u : ℕ → ℕ := Nat.rec (motive := fun _ => ℕ) 4 (fun k m => v (pick k m))
  let w (k : ℕ) := pick k (u k)
  have hnext (k : ℕ) : k ≤ w k ∧ u k < u (k+1) ∧ 4 ≤ u (k+1) ∧
      2 * ((2*u k+1 : ℕ) : ℝ) ≤ t k * log (u (k+1)) ∧
      ∀ a ≤ 4*u (k+1), (sumRep S a : ℝ) ≤ t k * log (u (k+1)) :=
    hpick k (u k)
  have hu : StrictMono u := strictMono_nat_of_lt_succ fun k => (hnext k).2.1
  let R : Set ℕ := {x | ∃ j, x ∈ block S (u j)}
  have hR : Tendsto (fun n : ℕ => (sumRep R n : ℝ) / log n) atTop (nhds 0) := by
    have ht0 : Tendsto (fun k => 2 * t k) atTop (nhds 0) := by
      simpa only [mul_zero] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2 : ℝ)
    refine Metric.tendsto_nhds.mpr fun η hη => ?_
    obtain ⟨K,hK⟩ := eventually_atTop.mp (ht0.eventually (gt_mem_nhds hη))
    filter_upwards [eventually_ge_atTop (u (K+1))] with n hn
    have hex : ∃ j, n < u (j+1) := ⟨n, (Nat.lt_succ_self n).trans_le (hu.id_le _)⟩
    have hupp := Nat.find_spec hex
    have hfirst : K < Nat.find hex := by
      by_contra! h
      exact hupp.not_ge ((hu.monotone (Nat.succ_le_succ h)).trans hn)
    let k := Nat.find hex - 1
    have hk : K ≤ k := by omega
    have hlo : u (k+1) ≤ n := le_of_not_gt (Nat.find_min hex (show k < Nat.find hex by omega))
    have hhi : n < u (k+2) := by rwa [show k+2 = Nat.find hex + 1 by omega]
    obtain ⟨_, _, hq, hold, hnow⟩ := hnext k
    have hp : 0 < log (n : ℝ) := log_pos (by exact_mod_cast (show 1 < n by omega))
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hp.le)]
    refine lt_of_le_of_lt ?_ (hK k hk)
    apply (div_le_iff₀ hp).mpr
    have hlog := Real.log_le_log (by positivity : (0 : ℝ) < u (k+1)) (Nat.cast_le.mpr hlo)
    refine le_trans (gap_bound (S := S) hu hhi) ?_
    calc
      _ ≤ t k * log (u (k+1)) + t k * log (u (k+1)) :=
        add_le_add (hnow _ (Nat.sub_le _ _)) hold
      _ = 2 * t k * log (u (k+1)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hlog (by have := ht k; positivity)
  refine ⟨R, w, hR, tendsto_atTop_mono (fun k => (hnext k).1) tendsto_id, fun k => ?_⟩
  exact spike (q := u (k+1)) (R := R) (S := S) (fun _ hx => ⟨k+1, hx⟩)

/-- The factor two is attained starting from a set with finite limit zero.
The use of `ENNReal` includes masks with unbounded normalized prefix counts. -/
theorem limsup_attained (S : Set ℕ)
    (hz : Tendsto (fun n : ℕ => (sumRep S n : ℝ) / log n) atTop (nhds 0)) :
    ∃ R : Set ℕ, Tendsto (fun n : ℕ => (sumRep R n : ℝ) / log n) atTop (nhds 0) ∧
      logPeak (fun n => (sumRep (R ∪ S) n : ℝ)) =
        2 * logPeak (fun n => (prefixCount S n : ℝ)) := by
  let f (n : ℕ) := ENNReal.ofReal ((prefixCount S n : ℝ) / log n)
  obtain ⟨v, hpeak, hv⟩ := exists_seq_tendsto_limsup (f := atTop) (u := f)
  obtain ⟨R, w, hR, hw, hspike⟩ := reflected_subsequence hz hv
  refine ⟨R, hR, le_antisymm ?_ ?_⟩
  · refine logPeak_le_double (e := fun n => (sumRep R n : ℝ)) hR fun n => ?_
    have hb := abs_sumRep_sub_le_sparse_change (A := R ∪ S) (B := R) (S := S)
      (fun x hx => by simp [hx]) n
    linarith only [le_trans (le_abs_self _) hb, Nat.cast_nonneg (α := ℝ) (sumRep S n)]
  · refine double_logPeak_le_of_spikes (v := v ∘ w) (hv.comp hw) (hpeak.comp hw) fun k => ?_
    simp only [Function.comp_apply]
    exact_mod_cast hspike k

/-- Adjoining the mask to the empty set and then to an extremizer suffices. -/
theorem sparse_of_zero_union (S : Set ℕ)
    (preserve : ∀ A : Set ℕ, Tendsto (fun n : ℕ => (sumRep A n : ℝ) / log n) atTop (nhds 0) →
        Tendsto (fun n : ℕ => (sumRep (A ∪ S) n : ℝ) / log n) atTop (nhds 0)) :
    Tendsto (fun n : ℕ => (prefixCount S n : ℝ) / log n) atTop (nhds 0) := by
  have hz : Tendsto (fun n : ℕ => (sumRep S n : ℝ) / log n) atTop (nhds 0) := by
    rw [← Set.empty_union S]
    apply preserve
    simp only [sumRep, sumConv, indicatorOne, Set.indicator_empty, zero_mul, sum_const_zero,
      Nat.cast_zero, zero_div]
    exact tendsto_const_nhds
  obtain ⟨R, hR, hpeak⟩ := limsup_attained S hz
  have hzero := (logPeak_eq_zero_iff (f := fun n => (sumRep (R ∪ S) n : ℝ))
    (fun _ => Nat.cast_nonneg _)).2 (preserve R hR)
  rw [hpeak] at hzero
  apply (logPeak_eq_zero_iff (f := fun n => (prefixCount S n : ℝ)) (fun _ => Nat.cast_nonneg _)).1
  exact (mul_eq_zero.mp hzero).resolve_left (by norm_num)

end Reflections

/-- The sublogarithmic condition is necessary even if stability is required only
for sets with a finite limit, not for normalized differences of arbitrary sets. -/
theorem sumRep_preserves_limits_iff (S : Set ℕ) :
    (∀ (A B : Set ℕ) (c : ℝ), (∀ x, x ∉ S → (x ∈ A ↔ x ∈ B)) →
      Tendsto (fun n : ℕ => (sumRep A n : ℝ) / Real.log n) atTop (nhds c) →
      Tendsto (fun n : ℕ => (sumRep B n : ℝ) / Real.log n) atTop (nhds c)) ↔
    Tendsto (fun n : ℕ => (prefixCount S n : ℝ) / Real.log n) atTop (nhds 0) := by
  constructor
  · intro h
    exact Reflections.sparse_of_zero_union S fun A => h A (A ∪ S) 0 (fun x hx => by simp [hx])
  · exact fun hS _ _ _ h => sumRep_tendsto_of_sparse_change h hS

end Erdos66

module

public import Erdos66.SparseChanges

/-! # The sharp threshold for preserving actual limits

The full-set extremizer in `sumRep_sparse_change_iff` has an infinite normalized
representation count. To test preservation of *finite* limits we instead use
separated reflected copies of prefixes of the mask. Only the limit zero is needed.
-/

@[expose] public section

namespace Erdos66
open Filter Finset Real
open scoped Classical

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

private theorem spike {S R : Set ℕ} {q : ℕ} (h : block S q ⊆ R) :
    prefixCount S q ≤ sumRep (R ∪ S) (2*q) := by
  rw [prefixCount_eq_card_filter, rep_card]
  apply card_le_card
  intro x hx
  obtain ⟨hr, hx⟩ := mem_filter.mp hx
  have := mem_range.mp hr
  simp only [starts, mem_filter, mem_range]
  exact ⟨by omega, Or.inr hx,
    Or.inl (h ⟨by omega, by omega, by rwa [show 2*q-(2*q-x) = x by omega]⟩)⟩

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

/-- If adding `S` always preserves the zero limit, even the prefix count of `S`
must be sublogarithmic. A non-sparse mask would pair with a reflected copy at
infinitely many targets, although the union of the copies has zero limit. -/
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
  by_contra hn
  rw [Metric.tendsto_nhds] at hn
  obtain ⟨ε, hε'⟩ := not_forall.mp hn
  obtain ⟨hε, hfail⟩ := not_imp.mp hε'
  have freq : ∃ᶠ q : ℕ in atTop, ¬ dist ((prefixCount S q : ℝ) / log q) 0 < ε := by
    simpa only [Filter.Frequently, not_not] using hfail
  let t (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)
  have ht (k : ℕ) : 0 < t k := by unfold t; positivity
  have step (k m : ℕ) : ∃ q : ℕ, m < q ∧ 4 ≤ q ∧ ε * log q ≤ (prefixCount S q : ℝ) ∧
      2 * ((2*m+1 : ℕ) : ℝ) ≤ t k * log q ∧
      ∀ a ≤ 4*q, (sumRep S a : ℝ) ≤ t k * log q := by
    obtain ⟨q, hbad, hq, h4, hlog, hu⟩ := (freq.and_eventually
      ((eventually_gt_atTop m).and ((eventually_ge_atTop 4).and
        ((log_grows.eventually_ge_atTop (2 * ((2*m+1 : ℕ) : ℝ) / t k)).and
          (uniform_small hz (ht k)))))).exists
    have hp : 0 < log (q : ℝ) := log_pos (by exact_mod_cast (show 1 < q by omega))
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hp.le)] at hbad
    exact ⟨q, hq, h4, (le_div_iff₀ hp).mp (le_of_not_gt hbad),
      (div_le_iff₀' (ht k)).mp hlog, hu⟩
  choose next hnext using step
  let u : ℕ → ℕ := Nat.rec (motive := fun _ => ℕ) 4 next
  have hu : StrictMono u := strictMono_nat_of_lt_succ fun k => (hnext k (u k)).1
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
    obtain ⟨_, hq, _, hold, hnow⟩ := hnext k (u k)
    change 4 ≤ u (k+1) at hq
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
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((preserve R hR).eventually (gt_mem_nhds (half_pos hε)))
  let q := u (N+1)
  have h4 : 4 ≤ q := (hnext N (u N)).2.1
  have hq : N ≤ q := (Nat.le_succ N).trans (hu.id_le (N+1))
  have hp : 0 < log ((2*q : ℕ) : ℝ) := log_pos (by exact_mod_cast (show 1 < 2*q by omega))
  have hlo : ε * log q ≤ (prefixCount S q : ℝ) := (hnext N (u N)).2.2.1
  have hspike : (prefixCount S q : ℝ) ≤ sumRep (R ∪ S) (2*q) :=
    Nat.cast_le.mpr (spike (fun _ hx => ⟨N+1, hx⟩))
  have hupper := (div_lt_iff₀ hp).mp (hN (2*q) (by omega))
  have hlog := mul_le_mul_of_nonneg_left (log_box h4 (by omega : 0 < 2*q) (by omega)) hε.le
  linarith only [hlo, hspike, hupper, hlog]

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

module

public import Erdos66.Digits.Buffers
public import Erdos66.Digits.Periodic
public import Erdos66.Planes.Collisions

/-! # Counting label records and repeated pairs in a whole block -/

@[expose] public section

namespace Erdos66

/-- The shifted base modulus B_d - 1 for the 48-digit class-buffered block, equal to p - 1 on the 32
vector coordinates d < 32 and m_{d - 32} - 1 on the 16 class coordinates 32 ≤ d < 48. -/
noncomputable def block48BasePred : ℕ → (Fin 16 → ℕ) → ℕ → ℕ :=
  fun (p : ℕ) (m : Fin 16 → ℕ) (d : ℕ) =>
    cond (Nat.blt d 32) (p - 1) (m (Fin.ofNat 16 (d - 32)) - 1)

/-- For any additive bijection U on V = Fin 16 → (ZMod p)², prefix-dependent translation family
f_tr, and per-plane pair predicates Pred_i whose modular sum over s + s' ≡ h (mod m_i) is uniformly
bounded by B_i ≥ 0, the number of modular pairs ((u_x, σ_x), (u_y, σ_y)) with prescribed sums u_x +
u_y = w_vec and σ_x + σ_y ≡ h_vec satisfying Pred_i at all 16 twisted planes is at most ∏_i B_i. -/
theorem block48_prefix_count_bound :
    ∀ (p : ℕ), Nat.Prime p → ∀ (m : Fin 16 → ℕ), (∀ (i : Fin 16), 2 ≤ m i) → ∀ (U : (Fin 16 →
      Prod (ZMod p) (ZMod p)) → (Fin 16 → Prod (ZMod p) (ZMod p))), Function.Bijective U →
      (∀ (v₁ : Fin 16 → Prod (ZMod p) (ZMod p)), ∀ (v₂ : Fin 16 →
      Prod (ZMod p) (ZMod p)), U (v₁ + v₂) = U v₁ + U v₂) → ∀ (f_tr : Fin 16 → (Fin 16 →
      Prod (ZMod p) (ZMod p)) → Prod (ZMod p) (ZMod p)), (∀ (i : Fin 16), ∀ (x : Fin 16 →
      Prod (ZMod p) (ZMod p)), ∀ (y : Fin 16 → Prod (ZMod p) (ZMod p)), (∀ (j : Fin 16),
      Fin.val j < Fin.val i → x j = y j) → f_tr i x = f_tr i y) →
      ∀ (Pred : ∀ (i : Fin 16), Prod (ZMod p) (ZMod p) → Prod (ZMod p) (ZMod p) → Fin (m i) →
      Fin (m i) → Prop), ∀ (B : Fin 16 → ℝ), (∀ (i : Fin 16), (0 : ℝ) ≤ B i) → (∀ (i : Fin 16),
      ∀ (a : ZMod p), ∀ (b₀ : ZMod p), ∀ (h : ZMod (m i)),
      ((Finset.sum (Finset.filter (fun (st : Prod (Fin (m i)) (Fin (m i))) =>
      ((Fin.val (Prod.fst st) + Fin.val (Prod.snd st) : ℕ) : ZMod (m i)) =
      h) (Finset.univ : Finset (Prod (Fin (m i)) (Fin (m i))))) (fun (st : Prod (Fin (m i)) (Fin
      (m i))) => Set.ncard (Set.ofPred (fun (r : Prod (Prod (ZMod p) (ZMod p)) (Prod (ZMod p)
      (ZMod p))) => Pred i (Prod.fst r) (Prod.snd r) (Prod.fst st) (Prod.snd st) ∧
      Prod.fst r + Prod.snd r = Prod.mk a b₀))) : ℕ) : ℝ) ≤ B i) → ∀ (w_vec : Fin 16 →
      Prod (ZMod p) (ZMod p)), ∀ (h_vec : ∀ (i : Fin 16), ZMod (m i)),
      (Set.ncard (Set.ofPred (fun (xy : Prod (Prod (Fin 16 →
      Prod (ZMod p) (ZMod p)) (∀ (i : Fin 16), Fin (m i))) (Prod (Fin 16 →
      Prod (ZMod p) (ZMod p)) (∀ (i : Fin 16), Fin (m i)))) =>
      Prod.fst (Prod.fst xy) + Prod.fst (Prod.snd xy) = w_vec ∧
      (∀ (i : Fin 16), ((Fin.val (Prod.snd (Prod.fst xy) i) + Fin.val (Prod.snd
      (Prod.snd xy) i) : ℕ) : ZMod (m i)) = h_vec i) ∧ ∀ (i : Fin 16),
      Pred i ((U (Prod.fst (Prod.fst xy))) i - f_tr i (U (Prod.fst (Prod.fst xy)))) ((U (Prod.fst
      (Prod.snd xy))) i - f_tr i (U (Prod.fst (Prod.snd xy)))) (Prod.snd (Prod.fst xy) i) (Prod.snd
      (Prod.snd xy) i))) : ℝ) ≤ Finset.prod (Finset.univ : Finset (Fin 16)) B := by
  intro p hp m hm U hU_bij hU_add f_tr hf_tr Pred B hB_nn hPred_ub w_vec h_vec
  have : NeZero p := ⟨hp.ne_zero⟩
  have hm0 : ∀ i, NeZero (m i) := fun i => ⟨by have := hm i; omega⟩
  classical
  let s2 (i : Fin 16) (s : Fin (m i)) : Fin (m i) := haveI := hm0 i; ⟨ZMod.val (h_vec i - (s.val : ZMod (m i))), ZMod.val_lt _⟩
  have hs2_mod : ∀ i s, ((s.val + (s2 i s).val : ℕ) : ZMod (m i)) = h_vec i := fun i s => by
    have := hm0 i; dsimp only [s2]; simp only [Nat.cast_add, ZMod.natCast_zmod_val]; ring
  have hs2_uniq : ∀ i s t, ((s.val + t.val : ℕ) : ZMod (m i)) = h_vec i → t = s2 i s := fun i s t hmod => by
    have := hm0 i; apply Fin.ext; dsimp only [s2]
    rw [← eq_sub_of_add_eq' (by simpa [Nat.cast_add] using hmod : (s.val : ZMod (m i)) + t.val = h_vec i), ZMod.val_natCast_of_lt t.isLt]
  set wT := U w_vec
  let zSig : ∀ i, Fin (m i) := fun i => ⟨0, by have := hm i; omega⟩
  -- Prefix sets of partial solutions on coordinates < d (canonical zero padding on ≥ d).
  let Pref (d : ℕ) : Finset ((Fin 16 → ZMod p × ZMod p) × (∀ i, Fin (m i))) := Finset.univ.filter fun uσ =>
    (∀ j : Fin 16, d ≤ j.val → uσ.1 j = 0 ∧ uσ.2 j = zSig j) ∧
    (∀ i : Fin 16, i.val < d → Pred i (uσ.1 i - f_tr i uσ.1) ((wT - uσ.1) i - f_tr i (wT - uσ.1)) (uσ.2 i) (s2 i (uσ.2 i)))
  have hind : ∀ d ≤ 16, ((Pref d).card : ℝ) ≤ (Finset.univ.filter fun i : Fin 16 => i.val < d).prod B := by
    intro d; induction d with
    | zero =>
      intro _
      have hsub : Pref 0 ⊆ {(0, zSig)} := fun uσ hu => by
        have hm' := (Finset.mem_filter.mp hu).2.1
        exact Finset.mem_singleton.mpr (Prod.ext (funext fun j => (hm' j (Nat.zero_le _)).1) (funext fun j => (hm' j (Nat.zero_le _)).2))
      rw [show (Finset.univ.filter fun i : Fin 16 => i.val < 0) = ∅ by ext; simp, Finset.prod_empty]
      exact_mod_cast le_trans (Finset.card_le_card hsub) (by simp)
    | succ d ih =>
      intro hd16; set i₀ : Fin 16 := ⟨d, by omega⟩
      let trunc (uσ : (Fin 16 → ZMod p × ZMod p) × (∀ i, Fin (m i))) : (Fin 16 → ZMod p × ZMod p) × (∀ i, Fin (m i)) :=
        (fun j => if j = i₀ then 0 else uσ.1 j, fun j => if j = i₀ then zSig j else uσ.2 j)
      have htm : ∀ uσ ∈ Pref (d + 1), trunc uσ ∈ Pref d := fun uσ hu => by
        have hp' := (Finset.mem_filter.mp hu).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j hj => ?_, fun i hi => ?_⟩
        · by_cases hji : j = i₀
          · simp [trunc, hji]
          · simp only [trunc, hji, ite_false]; exact hp'.1 j (by have : j.val ≠ d := fun h => hji (Fin.ext h); omega)
        · have hne : i ≠ i₀ := fun h => by have := congrArg Fin.val h; dsimp only [i₀] at this; omega
          have hjn : ∀ j : Fin 16, j.val < i.val → j ≠ i₀ := fun j hj h => by have := congrArg Fin.val h; dsimp only [i₀] at this; omega
          have hf1 := hf_tr i (trunc uσ).1 uσ.1 (fun j hj => by simp [trunc, hjn j hj])
          have hf2 := hf_tr i (wT - (trunc uσ).1) (wT - uσ.1) (fun j hj => by simp [trunc, hjn j hj])
          rw [hf1, hf2]; simpa [trunc, hne] using hp'.2 i (Nat.lt_succ_of_lt hi)
      have hfib_ub : ∀ pref ∈ Pref d, (((Pref (d + 1)).filter fun uσ => trunc uσ = pref).card : ℝ) ≤ B i₀ := fun pref _ => by
        set t1 := f_tr i₀ pref.1; set t2 := f_tr i₀ (wT - pref.1); set tgt := wT i₀ - t1 - t2
        set S_i : Finset (Fin (m i₀) × Fin (m i₀)) := Finset.univ.filter fun st => ((st.1.val + st.2.val : ℕ) : ZMod (m i₀)) = h_vec i₀
        set Fib := (Pref (d + 1)).filter fun uσ => trunc uσ = pref
        have hle : Fib.card ≤ S_i.sum fun st => (Set.ofPred fun r : (ZMod p × ZMod p) × (ZMod p × ZMod p) => Pred i₀ r.1 r.2 st.1 st.2 ∧ r.1 + r.2 = tgt).ncard := by
          rw [Finset.card_eq_sum_card_fiberwise (f := fun uσ => (uσ.2 i₀, s2 i₀ (uσ.2 i₀))) (s := Fib) (t := S_i)
            fun uσ _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs2_mod i₀ _⟩]
          refine Finset.sum_le_sum fun st _ => ?_; rw [← Set.ncard_coe_finset]
          refine Set.ncard_le_ncard_of_injOn (fun uσ => (uσ.1 i₀ - t1, (wT - uσ.1) i₀ - t2)) (fun uσ hu => ?_) (fun u1 h1 u2 h2 heq => ?_)
          · have hm1 := Finset.mem_filter.mp hu; have hm2 := Finset.mem_filter.mp hm1.1
            have hpr := (Finset.mem_filter.mp hm2.1).2.2 i₀ (Nat.lt_succ_self d)
            have hjn : ∀ j : Fin 16, j.val < d → uσ.1 j = pref.1 j := fun j hj => by
              have hne : j ≠ i₀ := fun h => by have := congrArg Fin.val h; dsimp only [i₀] at this; omega
              simpa [trunc, hne] using congrFun (congrArg Prod.fst hm2.2) j
            rw [hf_tr i₀ uσ.1 pref.1 hjn, hf_tr i₀ (wT - uσ.1) (wT - pref.1) (fun j hj => by simp only [Pi.sub_apply, hjn j hj])] at hpr
            have h1 : uσ.2 i₀ = st.1 := congrArg Prod.fst hm1.2; have h2 : s2 i₀ (uσ.2 i₀) = st.2 := congrArg Prod.snd hm1.2
            rw [h1] at h2; rw [h1, h2] at hpr
            exact ⟨hpr, by dsimp only [tgt]; simp only [Pi.sub_apply]; abel⟩
          · have hm1 := Finset.mem_filter.mp h1; have hm2 := Finset.mem_filter.mp h2
            have ht := (Finset.mem_filter.mp hm1.1).2.trans (Finset.mem_filter.mp hm2.1).2.symm
            refine Prod.ext (funext fun j => ?_) (funext fun j => ?_)
            · by_cases hji : j = i₀; · subst hji; exact sub_left_inj.mp (congrArg Prod.fst heq)
              · simpa [trunc, hji] using congrFun (congrArg Prod.fst ht) j
            · by_cases hji : j = i₀; · subst hji; exact (congrArg Prod.fst hm1.2).trans (congrArg Prod.fst hm2.2).symm
              · simpa [trunc, hji] using congrFun (congrArg Prod.snd ht) j
        exact le_trans (by exact_mod_cast hle) (hPred_ub i₀ tgt.1 tgt.2 (h_vec i₀))
      have hfs : (Finset.univ.filter fun i : Fin 16 => i.val < d + 1) = insert i₀ (Finset.univ.filter fun i : Fin 16 => i.val < d) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · intro hi; exact if h : i.val = d then Or.inl (Fin.ext h) else Or.inr (by omega)
        · rintro (rfl | hi)
          · dsimp only [i₀]; omega
          · omega
      rw [hfs, Finset.prod_insert (by simp [i₀]), Finset.card_eq_sum_card_fiberwise (f := trunc) (s := Pref (d + 1)) (t := Pref d) htm, Nat.cast_sum]
      calc (Pref d).sum (fun pref => (((Pref (d + 1)).filter fun uσ => trunc uσ = pref).card : ℝ))
          ≤ (Pref d).sum (fun _ => B i₀) := Finset.sum_le_sum hfib_ub
        _ = ((Pref d).card : ℝ) * B i₀ := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ _ := by rw [mul_comm]; exact mul_le_mul_of_nonneg_left (ih (by omega)) (hB_nn i₀)
  -- Inject modular solution pairs into Pref 16 via (xy ↦ (U xy.1.1, xy.1.2)).
  have hnc : (Set.ofPred fun xy : ((Fin 16 → ZMod p × ZMod p) × (∀ i, Fin (m i))) × ((Fin 16 → ZMod p × ZMod p) × (∀ i, Fin (m i))) =>
      xy.1.1 + xy.2.1 = w_vec ∧ (∀ i, (((xy.1.2 i).val + (xy.2.2 i).val : ℕ) : ZMod (m i)) = h_vec i) ∧
      ∀ i, Pred i ((U xy.1.1) i - f_tr i (U xy.1.1)) ((U xy.2.1) i - f_tr i (U xy.2.1)) (xy.1.2 i) (xy.2.2 i)).ncard ≤ (Pref 16).card := by
    rw [← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard_of_injOn (fun xy => (U xy.1.1, xy.1.2)) (fun xy ⟨hsum, hmod, hpred⟩ => ?_) (fun x1 h1 x2 h2 heq => ?_)
    · have hU2 : U xy.2.1 = wT - U xy.1.1 := eq_sub_of_add_eq' (by rw [← hU_add, hsum])
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j hj => by have := j.isLt; omega, fun i _ => by rw [← hU2, ← hs2_uniq i _ _ (hmod i)]; exact hpred i⟩
    · have hu1 := hU_bij.1 (congrArg Prod.fst heq); have hs1 : x1.1.2 = x2.1.2 := congrArg (fun z => z.2) heq
      have hu2 : x1.2.1 = x2.2.1 := by have h := h1.1.trans h2.1.symm; rw [hu1] at h; exact add_left_cancel h
      exact Prod.ext (Prod.ext hu1 hs1) (Prod.ext hu2
        (funext fun i => by rw [hs2_uniq i _ _ (h1.2.1 i), hs2_uniq i _ _ (h2.2.1 i), hs1]))
  have h16 := hind 16 (le_refl 16); rw [show (Finset.univ.filter fun i : Fin 16 => i.val < 16) = Finset.univ by ext; simp] at h16
  exact le_trans (by exact_mod_cast hnc) h16

/-- Identifies the 48-digit heterogeneous mixed-radix place values, total modulus q = (p * f)^32 *
∏_i (m_i * f), residue digits, and filler digits for radices R_d = (block48BasePred p m d + 1) * f
with the explicit vector/class digit extractors u_dig, j_vec, σ_dig, j_cls. -/
theorem block48_radix_identities :
    ∀ (p : ℕ), 2 ≤ p → ∀ (m : Fin 16 → ℕ), (∀ (i : Fin 16), 2 ≤ m i) → ∀ (f : ℕ), 2 ≤ f → ∀ (R : ℕ →
      ℕ), (∀ (d : ℕ), R d = (block48BasePred p m d + 1) * f) → (∀ (d : ℕ), d < 48 →
      1 ≤ block48BasePred p m d ∧ 2 ≤ R d) ∧ (∀ (r : Fin 32), block48BasePred p m (Fin.val r) + 1 = p ∧
      R (Fin.val r) = p * f ∧ mixedRadixPlace R (Fin.val r) = (p * f) ^ (Fin.val r)) ∧
      (∀ (i : Fin 16), block48BasePred p m (32 + Fin.val i) + 1 = m i ∧ R (32 + Fin.val i) = m i * f ∧
      mixedRadixPlace R (32 + Fin.val i) = (p * f) ^ (32 : ℕ) * Finset.prod (Finset.filter (fun
      (j : Fin 16) => Fin.val j < Fin.val i) (Finset.univ : Finset (Fin 16))) (fun (j : Fin 16) =>
      m j * f)) ∧ mixedRadixPlace R 48 = (p * f) ^ (32 : ℕ) * Finset.prod (Finset.univ : Finset
      (Fin 16)) (fun (i : Fin 16) => m i * f) := by
  intro p hp m hm f hf R hR
  have hB_lt32 : ∀ (d : ℕ), d < 32 → block48BasePred p m d + 1 = p := fun d hd => by
    unfold block48BasePred
    have hb : Nat.blt d 32 = Bool.true := Nat.blt_eq.mpr hd
    rw [hb]; simp only [Bool.cond_true]; omega
  have hB_ge32 : ∀ (i : Fin 16), block48BasePred p m (32 + i.val) + 1 = m i := fun i => by
    unfold block48BasePred
    have hnot : ¬ (32 + i.val < 32) := by omega
    have hb : Nat.blt (32 + i.val) 32 = Bool.false := by
      cases h : Nat.blt (32 + i.val) 32
      · rfl
      · exact False.elim (hnot (Nat.blt_eq.mp h))
    have hsub : 32 + i.val - 32 = i.val := by omega
    have hof : Fin.ofNat 16 i.val = i := Fin.ext (by simp)
    rw [hb, hsub, hof]; simp only [Bool.cond_false]
    have := hm i; omega
  have hR_lt32 : ∀ (d : ℕ), d < 32 → R d = p * f := fun d hd => by rw [hR d, hB_lt32 d hd]
  have hR_ge32 : ∀ (i : Fin 16), R (32 + i.val) = m i * f := fun i => by rw [hR (32 + i.val), hB_ge32 i]
  have hP_le32 : ∀ (d : ℕ), d ≤ 32 → mixedRadixPlace R d = (p * f) ^ d := by
    intro d hd
    unfold mixedRadixPlace
    have hcongr : Finset.prod (Finset.range d) R = Finset.prod (Finset.range d) (fun _ => p * f) :=
      Finset.prod_congr rfl (fun j hj => hR_lt32 j (lt_of_lt_of_le (Finset.mem_range.mp hj) hd))
    rw [hcongr, Finset.prod_const, Finset.card_range]
  have hP_tail : ∀ (n : ℕ), n ≤ 16 →
      mixedRadixPlace R (32 + n) = (p * f) ^ (32 : ℕ) *
        Finset.prod (Finset.filter (fun (j : Fin 16) => j.val < n) (Finset.univ : Finset (Fin 16))) (fun (j : Fin 16) => m j * f) := by
    intro n
    induction n with
    | zero =>
      intro _
      have hemp : Finset.filter (fun (j : Fin 16) => j.val < 0) (Finset.univ : Finset (Fin 16)) = ∅ := by
        ext j; simp
      rw [add_zero, hP_le32 32 (le_refl 32), hemp, Finset.prod_empty, mul_one]
    | succ n ih =>
      intro hn16
      have hsucc : mixedRadixPlace R (32 + (n + 1)) = mixedRadixPlace R (32 + n) * R (32 + n) := by
        unfold mixedRadixPlace; rw [show 32 + (n + 1) = (32 + n) + 1 by omega, Finset.prod_range_succ]
      set i₀ : Fin 16 := Fin.mk n (by omega)
      have hfilt : Finset.filter (fun (j : Fin 16) => j.val < n + 1) (Finset.univ : Finset (Fin 16)) =
          insert i₀ (Finset.filter (fun (j : Fin 16) => j.val < n) (Finset.univ : Finset (Fin 16))) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · intro hj
          by_cases h : j.val = n
          · left; exact Fin.ext h
          · right; omega
        · rintro (rfl | hj)
          · dsimp only [i₀]; omega
          · omega
      have hnotMem : i₀ ∉ Finset.filter (fun (j : Fin 16) => j.val < n) (Finset.univ : Finset (Fin 16)) := by
        simp [i₀]
      rw [hsucc, ih (by omega), hR_ge32 i₀, hfilt, Finset.prod_insert hnotMem]
      ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d hd
    by_cases h32 : d < 32
    · have h1 := hB_lt32 d h32; have h2 := hR_lt32 d h32; exact ⟨by omega, by nlinarith⟩
    · set i : Fin 16 := Fin.mk (d - 32) (by omega)
      have hd_eq : 32 + i.val = d := by dsimp only [i]; omega
      have h1 := hB_ge32 i; have h2 := hR_ge32 i; rw [hd_eq] at h1 h2
      have hmi := hm i
      exact ⟨by omega, by nlinarith⟩
  · intro r
    exact ⟨hB_lt32 r.val r.isLt, hR_lt32 r.val r.isLt, hP_le32 r.val r.isLt.le⟩
  · intro i
    exact ⟨hB_ge32 i, hR_ge32 i, hP_tail i.val i.isLt.le⟩
  · have hall : Finset.filter (fun (j : Fin 16) => j.val < 16) (Finset.univ : Finset (Fin 16)) = Finset.univ := by
      ext j; simp
    have h48 := hP_tail 16 (le_refl 16)
    rw [hall] at h48
    exact h48

/-- Given a prime p, 16 planes of patched classes with fanout bound ≤ 2 m_i per modular target (a,
b₀, h), prefix-dependent translations f_tr, and target maps wTil and hCls indexed by (v, γ),
constructs a depth-d fixed-fanout tree evaluator satisfying prefix locality, step-by-step soundness
with intermediate depth-(i + 1) agreement, and global completeness and path uniqueness at depth 16.
-/
theorem block48_treeEval_exists :
    ∀ (p : ℕ), Nat.Prime p → ∀ (m : Fin 16 → ℕ), (∀ (i : Fin 16), 2 ≤ m i) → ∀ (t : Fin 16 → ℕ),
      ∀ (f_tr : Fin 16 → (Fin 16 → Prod (ZMod p) (ZMod p)) → Prod (ZMod p) (ZMod p)), (∀ (i : Fin 16),
      ∀ (x : Fin 16 → Prod (ZMod p) (ZMod p)), ∀ (y : Fin 16 →
      Prod (ZMod p) (ZMod p)), (∀ (j : Fin 16), Fin.val j < Fin.val i → x j = y j) →
      f_tr i x = f_tr i y) → ∀ (z : ∀ (i : Fin 16), Fin (m i) → Fin (m i) → ZMod p), (∀ (i : Fin 16),
      ∀ (a : ZMod p), ∀ (b₀ : ZMod p), ∀ (h : ZMod (m i)),
      Finset.sum (Finset.filter (fun (st : Prod (Fin (m i)) (Fin (m i))) =>
      ((Fin.val (Prod.fst st) + Fin.val (Prod.snd st) : ℕ) : ZMod (m i)) =
      h) (Finset.univ : Finset (Prod (Fin (m i)) (Fin (m i))))) (fun (st : Prod (Fin (m i)) (Fin
      (m i))) => Set.ncard (Set.ofPred (fun (r : Prod (Prod (ZMod p) (ZMod p)) (Prod (ZMod p)
      (ZMod p))) => Prod.fst r ∈ patchedClass (m i) p ((t i : ℕ) : ZMod p) (z i) (Prod.fst st) ∧
      Prod.snd r ∈ patchedClass (m i) p ((t i : ℕ) : ZMod p) (z i) (Prod.snd st) ∧
      Prod.fst r + Prod.snd r = Prod.mk a b₀))) ≤ 2 * m i) → ∀ (wTil : ℕ → Prod (Fin 2) (Fin 48 →
      Bool) → Fin 16 → Prod (ZMod p) (ZMod p)), ∀ (hCls : ℕ → Prod (Fin 2) (Fin 48 → Bool) →
      ∀ (i : Fin 16), ZMod (m i)), ∃ (evalTree : ℕ → Prod (Fin 2) (Fin 48 → Bool) →
      (∀ (j : Fin 16), Fin (2 * m j)) → ℕ → Option (Prod (Fin 16 →
      Prod (ZMod p) (ZMod p)) (Prod (Fin 16 → Prod (ZMod p) (ZMod p)) (Prod (∀ (i : Fin 16),
      Fin (m i)) (∀ (i : Fin 16), Fin (m i)))))), (∀ (v : ℕ), ∀ (γ : Prod (Fin 2) (Fin 48 → Bool)),
      ∀ (p1 : ∀ (j : Fin 16), Fin (2 * m j)), ∀ (p2 : ∀ (j : Fin 16), Fin (2 * m j)),
      ∀ (d : ℕ), (∀ (j : Fin 16), Fin.val j < d → p1 j = p2 j) →
      evalTree v γ p1 d = evalTree v γ p2 d) ∧ (∀ (v : ℕ), ∀ (γ : Prod (Fin 2) (Fin 48 → Bool)),
      ∀ (path : ∀ (j : Fin 16), Fin (2 * m j)), ∀ (d : ℕ), d ≤ 16 → ∀ (st : Prod (Fin 16 →
      Prod (ZMod p) (ZMod p)) (Prod (Fin 16 → Prod (ZMod p) (ZMod p)) (Prod (∀ (i : Fin 16),
      Fin (m i)) (∀ (i : Fin 16), Fin (m i))))), evalTree v γ path d = Option.some st →
      (∀ (i : Fin 16), Fin.val i < d → Prod.fst st i + Prod.fst (Prod.snd st) i = wTil v γ i ∧
      Prod.fst st i - f_tr i (Prod.fst st) ∈ patchedClass (m i) p ((t i : ℕ) : ZMod p) (z i) (Prod.fst
      (Prod.snd (Prod.snd st)) i) ∧ Prod.fst (Prod.snd st) i - f_tr i (Prod.fst
      (Prod.snd st)) ∈ patchedClass (m i) p ((t i : ℕ) : ZMod p) (z i) (Prod.snd (Prod.snd
      (Prod.snd st)) i) ∧ ((Fin.val (Prod.fst (Prod.snd (Prod.snd st)) i) + Fin.val (Prod.snd (Prod.snd
      (Prod.snd st)) i) : ℕ) : ZMod (m i)) = hCls v γ i) ∧ (∀ (i : Fin 16), Fin.val i < d →
      ∃ (st_i : Prod (Fin 16 → Prod (ZMod p) (ZMod p)) (Prod (Fin 16 →
      Prod (ZMod p) (ZMod p)) (Prod (∀ (i : Fin 16), Fin (m i)) (∀ (i : Fin 16), Fin (m i))))),
      evalTree v γ path (Fin.val i + 1) = Option.some st_i ∧ (∀ (j : Fin 16), Fin.val j ≤ Fin.val i →
      Prod.fst st_i j = Prod.fst st j ∧ Prod.fst (Prod.snd st_i) j = Prod.fst (Prod.snd st) j ∧
      Prod.fst (Prod.snd (Prod.snd st_i)) j = Prod.fst (Prod.snd (Prod.snd st)) j ∧
      Prod.snd (Prod.snd (Prod.snd st_i)) j = Prod.snd (Prod.snd (Prod.snd st)) j))) ∧ (∀ (v : ℕ),
      ∀ (γ : Prod (Fin 2) (Fin 48 → Bool)), ∀ (st : Prod (Fin 16 →
      Prod (ZMod p) (ZMod p)) (Prod (Fin 16 → Prod (ZMod p) (ZMod p)) (Prod (∀ (i : Fin 16),
      Fin (m i)) (∀ (i : Fin 16), Fin (m i))))), (∀ (i : Fin 16),
      Prod.fst st i + Prod.fst (Prod.snd st) i = wTil v γ i ∧
      Prod.fst st i - f_tr i (Prod.fst st) ∈ patchedClass (m i) p ((t i : ℕ) : ZMod p) (z i) (Prod.fst
      (Prod.snd (Prod.snd st)) i) ∧ Prod.fst (Prod.snd st) i - f_tr i (Prod.fst
      (Prod.snd st)) ∈ patchedClass (m i) p ((t i : ℕ) : ZMod p) (z i) (Prod.snd (Prod.snd
      (Prod.snd st)) i) ∧ ((Fin.val (Prod.fst (Prod.snd (Prod.snd st)) i) + Fin.val (Prod.snd (Prod.snd
      (Prod.snd st)) i) : ℕ) : ZMod (m i)) = hCls v γ i) →
      ∃ (path : ∀ (j : Fin 16), Fin (2 * m j)), evalTree v γ path 16 = Option.some st ∧
      ∀ (path' : ∀ (j : Fin 16), Fin (2 * m j)), evalTree v γ path' 16 = Option.some st →
      path' = path) := by
  intro p hp m hm t f_tr hf_tr z hfan wTil hCls
  have : NeZero p := ⟨hp.ne_zero⟩; have : ∀ i, NeZero (m i) := fun i => ⟨by have := hm i; omega⟩
  classical
  -- Child Finset at plane i, bounded in cardinality by 2 * m i.
  let ChildFin (i : Fin 16) (tgt : ZMod p × ZMod p) (hi : ZMod (m i)) :=
    (Finset.univ : Finset ((Fin (m i) × Fin (m i)) × ((ZMod p × ZMod p) × (ZMod p × ZMod p)))).filter fun sr =>
      ((sr.1.1.val + sr.1.2.val : ℕ) : ZMod (m i)) = hi ∧
      sr.2.1 ∈ patchedClass (m i) p (t i : ZMod p) (z i) sr.1.1 ∧
      sr.2.2 ∈ patchedClass (m i) p (t i : ZMod p) (z i) sr.1.2 ∧ sr.2.1 + sr.2.2 = tgt
  have hChild_le : ∀ i tgt hi, (ChildFin i tgt hi).card ≤ 2 * m i := fun i tgt hi => by
    set S_i : Finset (Fin (m i) × Fin (m i)) := Finset.univ.filter fun st => ((st.1.val + st.2.val : ℕ) : ZMod (m i)) = hi
    rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (s := ChildFin i tgt hi) (t := S_i)
      fun sr hsr => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hsr).2.1⟩]
    have hfib : ∀ st ∈ S_i, ((ChildFin i tgt hi).filter fun sr => sr.1 = st).card =
        (Set.ofPred fun r : (ZMod p × ZMod p) × (ZMod p × ZMod p) => r.1 ∈ patchedClass (m i) p (t i : ZMod p) (z i) st.1 ∧
          r.2 ∈ patchedClass (m i) p (t i : ZMod p) (z i) st.2 ∧ r.1 + r.2 = (tgt.1, tgt.2)).ncard := fun st hst => by
      rw [← Set.ncard_coe_finset]
      refine Set.ncard_congr (fun sr _ => sr.2) (fun sr hsr => by
          have h1 := Finset.mem_filter.mp hsr; have h2 := (Finset.mem_filter.mp h1.1).2; rw [← h1.2]
          exact ⟨h2.2.1, h2.2.2.1, h2.2.2.2.trans Prod.mk.eta.symm⟩)
        (fun _ _ ha hb heq => Prod.ext ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm) heq)
        (fun r hr => ⟨(st, r), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hst).2, hr.1, hr.2.1, hr.2.2.trans Prod.mk.eta⟩, rfl⟩, rfl⟩)
    rw [Finset.sum_congr rfl hfib]; exact hfan i tgt.1 tgt.2 hi
  let TS : Type := (Fin 16 → ZMod p × ZMod p) × (Fin 16 → ZMod p × ZMod p) × (∀ i, Fin (m i)) × (∀ i, Fin (m i))
  let initS : TS := (0, 0, fun i => ⟨0, by have := hm i; omega⟩, fun i => ⟨0, by have := hm i; omega⟩)
  let stepAt (v : ℕ) (γ : Fin 2 × (Fin 48 → Bool)) (path : ∀ j, Fin (2 * m j)) (i : Fin 16) (st : TS) (f1 f2 : ZMod p × ZMod p) : Option TS :=
    let Ch := ChildFin i (wTil v γ i - f1 - f2) (hCls v γ i)
    if hlt : (path i).val < Ch.card then
      let sr := ((Fintype.equivFinOfCardEq (Fintype.card_coe Ch)).symm ⟨(path i).val, hlt⟩).val
      some (Function.update st.1 i (sr.2.1 + f1), Function.update st.2.1 i (sr.2.2 + f2),
        Function.update st.2.2.1 i sr.1.1, Function.update st.2.2.2 i sr.1.2)
    else none
  let stepT (v : ℕ) (γ : Fin 2 × (Fin 48 → Bool)) (path : ∀ j, Fin (2 * m j)) (d : ℕ) (opt : Option TS) : Option TS :=
    if hd : d < 16 then match opt with | none => none | some st => stepAt v γ path ⟨d, hd⟩ st (f_tr ⟨d, hd⟩ st.1) (f_tr ⟨d, hd⟩ st.2.1) else opt
  obtain ⟨ev, hev0, hevs⟩ : ∃ ev : ℕ → Fin 2 × (Fin 48 → Bool) → (∀ j, Fin (2 * m j)) → ℕ → Option TS,
      (∀ v γ path, ev v γ path 0 = some initS) ∧ (∀ v γ path n, ev v γ path (n + 1) = stepT v γ path n (ev v γ path n)) :=
    ⟨fun v γ path d => Nat.rec (some initS) (fun n acc => stepT v γ path n acc) d, fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩
  -- 1. Prefix locality.
  have hloc : ∀ v γ p1 p2 d, (∀ j : Fin 16, j.val < d → p1 j = p2 j) → ev v γ p1 d = ev v γ p2 d := by
    intro v γ p1 p2 d; induction d with
    | zero => intro _; rw [hev0, hev0]
    | succ n ih =>
      intro hag; rw [hevs, hevs, ih fun j hj => hag j (Nat.lt_succ_of_lt hj)]; dsimp only [stepT]
      split_ifs with hn; · cases ev v γ p2 n with | none => rfl | some st => dsimp only [stepAt]; rw [hag ⟨n, hn⟩ (Nat.lt_succ_self n)]
      · rfl
  -- 2. Soundness across depths d ≤ 16.
  have hsnd : ∀ v γ path d, d ≤ 16 → ∀ st, ev v γ path d = some st →
      (∀ i : Fin 16, i.val < d → st.1 i + st.2.1 i = wTil v γ i ∧
        st.1 i - f_tr i st.1 ∈ patchedClass (m i) p (t i : ZMod p) (z i) (st.2.2.1 i) ∧
        st.2.1 i - f_tr i st.2.1 ∈ patchedClass (m i) p (t i : ZMod p) (z i) (st.2.2.2 i) ∧
        (((st.2.2.1 i).val + (st.2.2.2 i).val : ℕ) : ZMod (m i)) = hCls v γ i) ∧
      (∀ i : Fin 16, i.val < d → ∃ st_i, ev v γ path (i.val + 1) = some st_i ∧
        ∀ j : Fin 16, j.val ≤ i.val → st_i.1 j = st.1 j ∧ st_i.2.1 j = st.2.1 j ∧ st_i.2.2.1 j = st.2.2.1 j ∧ st_i.2.2.2 j = st.2.2.2 j) := by
    intro v γ path d; induction d with
    | zero => intro _ _ _; exact ⟨fun _ hi => by omega, fun _ hi => by omega⟩
    | succ n ih =>
      intro hn16 st hsome; have hev_s := hsome; have hn : n < 16 := by omega
      rw [hevs] at hsome; dsimp only [stepT] at hsome; simp only [hn, dite_true] at hsome
      cases hp0 : ev v γ path n with
      | none => rw [hp0] at hsome; simp at hsome
      | some st0 =>
        rw [hp0] at hsome; dsimp only [stepAt] at hsome; set i₀ : Fin 16 := ⟨n, hn⟩
        set Ch := ChildFin i₀ (wTil v γ i₀ - f_tr i₀ st0.1 - f_tr i₀ st0.2.1) (hCls v γ i₀)
        split_ifs at hsome with hlt; have hst_eq := Option.some.inj hsome
        set sr_s := (Fintype.equivFinOfCardEq (Fintype.card_coe Ch)).symm ⟨(path i₀).val, hlt⟩
        have hsr := (Finset.mem_filter.mp sr_s.property).2; have hih := ih (by omega) st0 hp0
        have hag : ∀ j : Fin 16, j.val < n → st.1 j = st0.1 j ∧ st.2.1 j = st0.2.1 j ∧ st.2.2.1 j = st0.2.2.1 j ∧ st.2.2.2 j = st0.2.2.2 j := fun j hj => by
          have hne : j ≠ i₀ := fun h => by have := congrArg Fin.val h; dsimp only [i₀] at this; omega
          rw [← hst_eq]; simp [Function.update, hne]
        refine ⟨fun i hi => ?_, fun i hi => ?_⟩
        · by_cases hln : i.val < n
          · have hf1 := hf_tr i st.1 st0.1 fun j hj => (hag j (lt_trans hj hln)).1
            have hf2 := hf_tr i st.2.1 st0.2.1 fun j hj => (hag j (lt_trans hj hln)).2.1
            have hja := hag i hln; rw [hja.1, hja.2.1, hja.2.2.1, hja.2.2.2, hf1, hf2]; exact hih.1 i hln
          · have hi0 : i = i₀ := Fin.ext (by dsimp only [i₀]; omega); subst hi0
            have hf1 := hf_tr i₀ st.1 st0.1 fun j hj => (hag j hj).1
            have hf2 := hf_tr i₀ st.2.1 st0.2.1 fun j hj => (hag j hj).2.1
            have hu : st.1 i₀ = sr_s.val.2.1 + f_tr i₀ st0.1 := by rw [← hst_eq]; simp [sr_s, Ch]
            have hv : st.2.1 i₀ = sr_s.val.2.2 + f_tr i₀ st0.2.1 := by rw [← hst_eq]; simp [sr_s, Ch]
            have hs1 : st.2.2.1 i₀ = sr_s.val.1.1 := by rw [← hst_eq]; simp [sr_s, Ch]
            have hs2 : st.2.2.2 i₀ = sr_s.val.1.2 := by rw [← hst_eq]; simp [sr_s, Ch]
            rw [hf1, hf2, hu, hv, hs1, hs2]
            refine ⟨?_, by simpa using hsr.2.1, by simpa using hsr.2.2.1, hsr.1⟩
            have : (sr_s.val.2.1 + f_tr i₀ st0.1) + (sr_s.val.2.2 + f_tr i₀ st0.2.1) = (sr_s.val.2.1 + sr_s.val.2.2) + f_tr i₀ st0.1 + f_tr i₀ st0.2.1 := by abel
            rw [this, hsr.2.2.2]; abel
        · by_cases hln : i.val < n
          · rcases hih.2 i hln with ⟨st_i, hevi, hagi⟩
            exact ⟨st_i, hevi, fun j hj => by have h1 := hagi j hj; have h2 := hag j (lt_of_le_of_lt hj hln); exact ⟨h1.1.trans h2.1.symm, h1.2.1.trans h2.2.1.symm, h1.2.2.1.trans h2.2.2.1.symm, h1.2.2.2.trans h2.2.2.2.symm⟩⟩
          · exact ⟨st, by rw [show i.val = n by omega]; exact hev_s, fun _ _ => ⟨rfl, rfl, rfl, rfl⟩⟩
  -- 3. Completeness and path uniqueness at depth 16.
  have hcomp : ∀ v γ (st : TS), (∀ i : Fin 16, st.1 i + st.2.1 i = wTil v γ i ∧
        st.1 i - f_tr i st.1 ∈ patchedClass (m i) p (t i : ZMod p) (z i) (st.2.2.1 i) ∧
        st.2.1 i - f_tr i st.2.1 ∈ patchedClass (m i) p (t i : ZMod p) (z i) (st.2.2.2 i) ∧
        (((st.2.2.1 i).val + (st.2.2.2 i).val : ℕ) : ZMod (m i)) = hCls v γ i) →
      ∃ path, ev v γ path 16 = some st ∧ ∀ path', ev v γ path' 16 = some st → path' = path := by
    intro v γ st hst
    have hmem_st : ∀ i : Fin 16, ((st.2.2.1 i, st.2.2.2 i), (st.1 i - f_tr i st.1, st.2.1 i - f_tr i st.2.1)) ∈
        ChildFin i (wTil v γ i - f_tr i st.1 - f_tr i st.2.1) (hCls v γ i) := fun i =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hst i).2.2.2, (hst i).2.1, (hst i).2.2.1, by
        simp only [← (hst i).1, sub_eq_add_neg, add_assoc, add_comm, add_left_comm]⟩
    let path (i : Fin 16) : Fin (2 * m i) :=
      Fin.castLE (hChild_le i _ _) ((Fintype.equivFinOfCardEq (Fintype.card_coe (ChildFin i (wTil v γ i - f_tr i st.1 - f_tr i st.2.1) (hCls v γ i)))) ⟨_, hmem_st i⟩)
    have hrun : ∀ d ≤ 16, ∃ st_d, ev v γ path d = some st_d ∧
        ∀ j : Fin 16, j.val < d → st_d.1 j = st.1 j ∧ st_d.2.1 j = st.2.1 j ∧ st_d.2.2.1 j = st.2.2.1 j ∧ st_d.2.2.2 j = st.2.2.2 j := by
      intro d; induction d with
      | zero => intro _; exact ⟨initS, hev0 v γ path, fun _ hj => by omega⟩
      | succ n ih =>
        intro hn16; have hn : n < 16 := by omega
        rcases ih (by omega) with ⟨st0, hprev, hag0⟩
        set i₀ : Fin 16 := ⟨n, hn⟩
        have hf1 := hf_tr i₀ st0.1 st.1 fun j hj => (hag0 j hj).1
        have hf2 := hf_tr i₀ st0.2.1 st.2.1 fun j hj => (hag0 j hj).2.1
        set Ch := ChildFin i₀ (wTil v γ i₀ - f_tr i₀ st.1 - f_tr i₀ st.2.1) (hCls v γ i₀)
        have hlt : (path i₀).val < Ch.card := ((Fintype.equivFinOfCardEq (Fintype.card_coe Ch)) _).isLt
        have hsr_eq : ((Fintype.equivFinOfCardEq (Fintype.card_coe Ch)).symm ⟨(path i₀).val, hlt⟩).val =
            ((st.2.2.1 i₀, st.2.2.2 i₀), (st.1 i₀ - f_tr i₀ st.1, st.2.1 i₀ - f_tr i₀ st.2.1)) := by
          have hfin : (⟨(path i₀).val, hlt⟩ : Fin Ch.card) = (Fintype.equivFinOfCardEq (Fintype.card_coe Ch)) ⟨_, hmem_st i₀⟩ := Fin.ext rfl
          rw [hfin]; exact congrArg Subtype.val ((Fintype.equivFinOfCardEq (Fintype.card_coe Ch)).symm_apply_apply _)
        refine ⟨(Function.update st0.1 i₀ (st.1 i₀), Function.update st0.2.1 i₀ (st.2.1 i₀),
          Function.update st0.2.2.1 i₀ (st.2.2.1 i₀), Function.update st0.2.2.2 i₀ (st.2.2.2 i₀)), ?_, ?_⟩
        · rw [hevs]; dsimp only [stepT]; simp only [hn, hprev, dite_true]
          change stepAt v γ path i₀ st0 (f_tr i₀ st0.1) (f_tr i₀ st0.2.1) = _
          rw [hf1, hf2]; dsimp only [stepAt]
          change (if h : (path i₀).val < Ch.card then some (Function.update st0.1 i₀ (((Fintype.equivFinOfCardEq (Fintype.card_coe Ch)).symm ⟨(path i₀).val, h⟩).val.2.1 + f_tr i₀ st.1),
            Function.update st0.2.1 i₀ (((Fintype.equivFinOfCardEq (Fintype.card_coe Ch)).symm ⟨(path i₀).val, h⟩).val.2.2 + f_tr i₀ st.2.1),
            Function.update st0.2.2.1 i₀ ((Fintype.equivFinOfCardEq (Fintype.card_coe Ch)).symm ⟨(path i₀).val, h⟩).val.1.1,
            Function.update st0.2.2.2 i₀ ((Fintype.equivFinOfCardEq (Fintype.card_coe Ch)).symm ⟨(path i₀).val, h⟩).val.1.2) else none) = _
          simp only [hlt, dite_true, hsr_eq, sub_add_cancel]
        · intro j hj; by_cases hji : j = i₀; · subst hji; simp [Function.update]
          · simp only [Function.update, hji, dite_false]; exact hag0 j (by have : j.val ≠ n := fun h => hji (Fin.ext h); omega)
    rcases hrun 16 (le_refl 16) with ⟨st16, hev16, hag16⟩
    rw [show st16 = st from Prod.ext (funext fun j => (hag16 j j.isLt).1) (Prod.ext (funext fun j => (hag16 j j.isLt).2.1)
      (Prod.ext (funext fun j => (hag16 j j.isLt).2.2.1) (funext fun j => (hag16 j j.isLt).2.2.2)))] at hev16
    refine ⟨path, hev16, fun path' hev' => funext fun i => ?_⟩
    rcases (hsnd v γ path' 16 (le_refl 16) st hev').2 i i.isLt with ⟨st_i, hevi, hagi⟩
    rw [hevs] at hevi; dsimp only [stepT] at hevi; simp only [i.isLt, dite_true] at hevi
    cases hp0 : ev v γ path' i.val with
    | none => rw [hp0] at hevi; simp at hevi
    | some st0 =>
      rw [hp0] at hevi
      have hst0_ag : ∀ j : Fin 16, j.val < i.val → st0.1 j = st.1 j ∧ st0.2.1 j = st.2.1 j := fun j hj => by
        rcases (hsnd v γ path' i.val i.isLt.le st0 hp0).2 j hj with ⟨sj, hsj, h1⟩
        rcases (hsnd v γ path' 16 (le_refl 16) st hev').2 j j.isLt with ⟨sj', hsj', h2⟩
        have hsje := Option.some.inj (hsj.symm.trans hsj'); subst hsje
        exact ⟨(h1 j (le_refl _)).1.symm.trans (h2 j (le_refl _)).1, (h1 j (le_refl _)).2.1.symm.trans (h2 j (le_refl _)).2.1⟩
      change stepAt v γ path' i st0 (f_tr i st0.1) (f_tr i st0.2.1) = some st_i at hevi
      rw [hf_tr i _ _ (fun j hj => (hst0_ag j hj).1), hf_tr i _ _ (fun j hj => (hst0_ag j hj).2)] at hevi
      set Ch := ChildFin i (wTil v γ i - f_tr i st.1 - f_tr i st.2.1) (hCls v γ i)
      dsimp only [stepAt] at hevi; split_ifs at hevi with hlt'; have hsti := Option.some.inj hevi
      set sr_s := (Fintype.equivFinOfCardEq (Fintype.card_coe Ch)).symm ⟨(path' i).val, hlt'⟩
      have hs := hagi i (le_refl _)
      have hsr_val : sr_s.val = ((st.2.2.1 i, st.2.2.2 i), (st.1 i - f_tr i st.1, st.2.1 i - f_tr i st.2.1)) :=
        Prod.ext (Prod.ext ((by rw [← hsti]; simp [sr_s, Ch] : st_i.2.2.1 i = sr_s.val.1.1).symm.trans hs.2.2.1)
          ((by rw [← hsti]; simp [sr_s, Ch] : st_i.2.2.2 i = sr_s.val.1.2).symm.trans hs.2.2.2))
          (Prod.ext (eq_sub_of_add_eq ((by rw [← hsti]; simp [sr_s, Ch] : st_i.1 i = sr_s.val.2.1 + f_tr i st.1).symm.trans hs.1))
            (eq_sub_of_add_eq ((by rw [← hsti]; simp [sr_s, Ch] : st_i.2.1 i = sr_s.val.2.2 + f_tr i st.2.1).symm.trans hs.2.1)))
      have heq_idx : (⟨(path' i).val, hlt'⟩ : Fin Ch.card) = (Fintype.equivFinOfCardEq (Fintype.card_coe Ch)) ⟨_, hmem_st i⟩ :=
        ((Fintype.equivFinOfCardEq (Fintype.card_coe Ch)).apply_symm_apply _).symm.trans
          (congrArg (Fintype.equivFinOfCardEq (Fintype.card_coe Ch)) (Subtype.ext hsr_val))
      exact Fin.ext (congrArg (fun x : Fin Ch.card => x.val) heq_idx)
  exact ⟨ev, hloc, hsnd, hcomp⟩

/-- On the 48-digit class-buffered periodic lift D of modulus Q, if every plane i and fixed class
pair (s, s') with s + s' ≡ h (mod m_i) admits at most 6 representations of any (a, b₀) ∈ (ZMod p)²,
then for every v < Q and every base label ℓ ∈ Fin T₀, the total cyclic multiplicity ∑_{ℓ', e} L₀ v ℓ
ℓ' e is at most 2^49 * 6^16. -/
theorem block48_label_multiplicity :
    ∀ (p : ℕ), Nat.Prime p → ∀ (m : Fin 16 → ℕ), (∀ (i : Fin 16), 2 ≤ m i) → ∀ (t : Fin 16 → ℕ),
      ∀ (f : ℕ), 2 ≤ f → ∀ (q : ℕ), q = (p * f) ^ (32 : ℕ) * Finset.prod (Finset.univ : Finset (Fin 16))
      (fun (i : Fin 16) => m i * f) → ∀ (Q : ℕ), 1 ≤ Q → ∀ (U : (Fin 16 → Prod (ZMod p) (ZMod p)) →
      (Fin 16 → Prod (ZMod p) (ZMod p))), Function.Bijective U → (∀ (v₁ : Fin 16 →
      Prod (ZMod p) (ZMod p)), ∀ (v₂ : Fin 16 → Prod (ZMod p) (ZMod p)), U (v₁ + v₂) = U v₁ + U v₂) →
      ∀ (f_tr : Fin 16 → (Fin 16 → Prod (ZMod p) (ZMod p)) → Prod (ZMod p) (ZMod p)), (∀ (i : Fin 16),
      ∀ (x : Fin 16 → Prod (ZMod p) (ZMod p)), ∀ (y : Fin 16 →
      Prod (ZMod p) (ZMod p)), (∀ (j : Fin 16), Fin.val j < Fin.val i → x j = y j) →
      f_tr i x = f_tr i y) → ∀ (u_dig : ℕ → Fin 16 → Prod (ZMod p) (ZMod p)), (∀ (a : ℕ),
      ∀ (i : Fin 16), u_dig a i = Prod.mk (((a / (p * f) ^ (2 * Fin.val i)) % p : ℕ) : ZMod p) (((a /
      (p * f) ^ (2 * Fin.val i + 1)) % p : ℕ) : ZMod p)) → ∀ (j_vec : ℕ → Fin 32 → ℕ), (∀ (a : ℕ),
      ∀ (r : Fin 32), j_vec a r = ((a / (p * f) ^ (Fin.val r)) % (p * f)) / p) → ∀ (σ_dig : ℕ →
      ∀ (i : Fin 16), Fin (m i)), (∀ (a : ℕ), ∀ (i : Fin 16), Fin.val (σ_dig a i) =
      ((a / ((p * f) ^ (32 : ℕ) * Finset.prod (Finset.filter (fun (j : Fin 16) =>
      Fin.val j < Fin.val i) (Finset.univ : Finset (Fin 16))) (fun (j : Fin 16) =>
      m j * f))) % (m i * f)) % m i) → ∀ (j_cls : ℕ → Fin 16 → ℕ), (∀ (a : ℕ),
      ∀ (i : Fin 16), j_cls a i = ((a / ((p * f) ^ (32 : ℕ) * Finset.prod (Finset.filter (fun
      (j : Fin 16) => Fin.val j < Fin.val i) (Finset.univ : Finset (Fin 16))) (fun (j : Fin 16) =>
      m j * f))) % (m i * f)) / m i) → ∀ (z : ∀ (i : Fin 16), Fin (m i) → Fin (m i) →
      ZMod p), (∀ (i : Fin 16), ∀ (a : ZMod p), ∀ (b₀ : ZMod p), ∀ (h : ZMod (m i)), ∀ (s : Fin (m i)),
      ∀ (s' : Fin (m i)), ((Fin.val s + Fin.val s' : ℕ) : ZMod (m i)) = h →
      Set.ncard (Set.ofPred (fun (r : Prod (Prod (ZMod p) (ZMod p)) (Prod (ZMod p) (ZMod p))) =>
      Prod.fst r ∈ patchedClass (m i) p ((t i : ℕ) : ZMod p) (z i) s ∧
      Prod.snd r ∈ patchedClass (m i) p ((t i : ℕ) : ZMod p) (z i) s' ∧
      Prod.fst r + Prod.snd r = Prod.mk a b₀)) ≤ 6) → ∀ (D0 : Set ℕ), (∀ (a : ℕ), a ∈ D0 ↔ a < q ∧
      ∀ (i : Fin 16), (U (u_dig a)) i - f_tr i (U (u_dig a)) ∈ patchedClass (m i) p ((t i : ℕ) : ZMod p)
      (z i) (σ_dig a i)) → ∀ (D : Set ℕ), (∀ (x : ℕ), x ∈ D ↔ x < Q ∧ x % q ∈ D0) → ∀ (T₀ : ℕ),
      ∀ (τ₀ : ℕ → Fin T₀), (∀ (x : ℕ), x < Q → ∀ (y : ℕ), y < Q → τ₀ x = τ₀ y → x / q = y / q ∧
      (∀ (r : Fin 32), j_vec (x % q) r = j_vec (y % q) r) ∧
      (∀ (i : Fin 16), j_cls (x % q) i = j_cls (y % q) i) ∧
      (∀ (i : Fin 16), σ_dig (x % q) i = σ_dig (y % q) i)) → ∀ (L₀ : ℕ → Fin T₀ → Fin T₀ → Fin 2 →
      ℕ), (∀ (v : ℕ), ∀ (ℓ₁ : Fin T₀), ∀ (ℓ₂ : Fin T₀), ∀ (e : Fin 2), L₀ v ℓ₁ ℓ₂ e =
      Set.ncard (Set.ofPred (fun (xy : Prod ℕ ℕ) => Prod.fst xy ∈ D ∧ Prod.snd xy ∈ D ∧
      Prod.fst xy + Prod.snd xy = v + Fin.val e * Q ∧ τ₀ (Prod.fst xy) = ℓ₁ ∧ τ₀ (Prod.snd xy) = ℓ₂))) →
      ∀ (v : ℕ), v < Q → ∀ (ℓ : Fin T₀), Finset.sum (Finset.univ : Finset (Fin T₀)) (fun
      (ℓ' : Fin T₀) => Finset.sum (Finset.univ : Finset (Fin 2)) (fun (e : Fin 2) => L₀ v ℓ ℓ' e)) ≤
      (2 : ℕ) ^ (49 : ℕ) * (6 : ℕ) ^ (16 : ℕ) := by
  intro p hp m hm t f hf q hq Q hQ U hU_bij hU_add f_tr hf_tr u_dig hu_dig j_vec hj_vec σ_dig hσ_dig j_cls hj_cls z hrep6 D0 hD0 D hD T₀ τ₀ hτ_fib L₀ hL₀ v hv ℓ
  have : NeZero p := ⟨hp.ne_zero⟩; have hm0 : ∀ i, NeZero (m i) := fun i => ⟨by have := hm i; omega⟩
  classical
  set R : ℕ → ℕ := fun d => (block48BasePred p m d + 1) * f
  have hrad := block48_radix_identities p hp.two_le m hm f hf R (fun _ => rfl)
  have hq_eq : q = mixedRadixPlace R 48 := hq.trans hrad.2.2.2.symm
  have hq_pos : 0 < q := by rw [hq_eq]; exact Finset.prod_pos fun d hd => Nat.lt_of_lt_of_le (by norm_num) (hrad.1 d (Finset.mem_range.mp hd)).2
  have hMR := mixedRadix_digits_and_carry 48 R (fun d hd => (hrad.1 d hd).2)
  -- Express ∑_{ℓ', e} L₀ v ℓ ℓ' e as the cardinality of matching triples T_fin.
  set T_fin := ((Finset.range Q ×ˢ Finset.range Q) ×ˢ (Finset.univ : Finset (Fin 2))).filter fun xye =>
    xye.1.1 ∈ D ∧ xye.1.2 ∈ D ∧ xye.1.1 + xye.1.2 = v + xye.2.val * Q ∧ τ₀ xye.1.1 = ℓ
  have hsum_T : Finset.univ.sum (fun ℓ' => Finset.univ.sum fun e => L₀ v ℓ ℓ' e) = T_fin.card := by
    rw [← Finset.sum_product']
    have hfib : ∀ p0 : Fin T₀ × Fin 2, L₀ v ℓ p0.1 p0.2 = (T_fin.filter fun xye => (τ₀ xye.1.2, xye.2) = p0).card := fun p0 => by
      rw [hL₀ v ℓ p0.1 p0.2, ← Set.ncard_coe_finset]
      refine Set.ncard_congr (fun xy _ => (xy, p0.2))
        (fun xy hxy => Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr ((hD _).mp hxy.1).1, Finset.mem_range.mpr ((hD _).mp hxy.2.1).1⟩, Finset.mem_univ _⟩, hxy.1, hxy.2.1, hxy.2.2.1, hxy.2.2.2.1⟩, Prod.ext hxy.2.2.2.2 rfl⟩)
        (fun _ _ _ _ heq => congrArg Prod.fst heq) fun xye hxye => ?_
      have hf1 := Finset.mem_filter.mp hxye; have hf2 := (Finset.mem_filter.mp hf1.1).2
      have he2 : xye.2 = p0.2 := congrArg Prod.snd hf1.2; rw [he2] at hf2
      exact ⟨xye.1, ⟨hf2.1, hf2.2.1, hf2.2.2.1, hf2.2.2.2, congrArg Prod.fst hf1.2⟩, Prod.ext rfl he2.symm⟩
    rw [Finset.sum_congr rfl fun p0 _ => hfib p0]; symm
    exact Finset.card_eq_sum_card_fiberwise (f := fun xye => (τ₀ xye.1.2, xye.2)) (s := T_fin) (t := Finset.univ ×ˢ Finset.univ)
      fun _ _ => Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩
  rw [hsum_T]
  -- Extract carry sequence η for each triple xye ∈ T_fin.
  have hcarry : ∀ xye ∈ T_fin, ∃ η : Fin 49 → ℕ, η 0 = 0 ∧ η (Fin.last 48) = (xye.1.1 % q + xye.1.2 % q) / q ∧
      ∀ d : Fin 48, η d.succ ≤ 1 ∧ (xye.1.1 % q / mixedRadixPlace R d.val) % R d.val + (xye.1.2 % q / mixedRadixPlace R d.val) % R d.val + η d.castSucc =
        ((v + xye.2.val * Q) % q / mixedRadixPlace R d.val) % R d.val + η d.succ * R d.val := by
    intro xye hxye; have hm' := (Finset.mem_filter.mp hxye).2
    have hlt : ∀ a, a % q < mixedRadixPlace R 48 := fun a => by rw [← hq_eq]; exact Nat.mod_lt _ hq_pos
    set ct := (xye.1.1 % q + xye.1.2 % q) / q
    have hct : ct ≤ 1 := by have := Nat.mod_lt xye.1.1 hq_pos; have := Nat.mod_lt xye.1.2 hq_pos; have := Nat.div_lt_of_lt_mul (by omega : xye.1.1 % q + xye.1.2 % q < q * 2); omega
    have hsum_m : xye.1.1 % q + xye.1.2 % q + 0 = (v + xye.2.val * Q) % q + ct * mixedRadixPlace R 48 := by
      rw [← hq_eq, add_zero]; have hdm := Nat.div_add_mod (xye.1.1 % q + xye.1.2 % q) q
      rw [← Nat.add_mod, hm'.2.2.1] at hdm; dsimp only [ct]; linarith
    exact (hMR.2.2.2 _ (hlt _) _ (hlt _) _ (hlt _) 0 (Nat.zero_le 1) ct hct).1.mp hsum_m
  let RepFin (i : Fin 16) (tgt : ZMod p × ZMod p) (s1 s2 : Fin (m i)) :=
    (Finset.univ : Finset ((ZMod p × ZMod p) × (ZMod p × ZMod p))).filter fun r =>
      r.1 ∈ patchedClass (m i) p (t i : ZMod p) (z i) s1 ∧ r.2 ∈ patchedClass (m i) p (t i : ZMod p) (z i) s2 ∧ r.1 + r.2 = tgt
  have hRep6 : ∀ i tgt s1 s2, (RepFin i tgt s1 s2).card ≤ 6 := fun i tgt s1 s2 => by
    rw [← Set.ncard_coe_finset]
    have hset : ((RepFin i tgt s1 s2 : Finset _) : Set _) = Set.ofPred fun r : (ZMod p × ZMod p) × (ZMod p × ZMod p) =>
        r.1 ∈ patchedClass (m i) p (t i : ZMod p) (z i) s1 ∧ r.2 ∈ patchedClass (m i) p (t i : ZMod p) (z i) s2 ∧ r.1 + r.2 = (tgt.1, tgt.2) := by
      ext r; simp only [RepFin, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred, Prod.mk.eta]
    rw [hset]; exact hrep6 i tgt.1 tgt.2 ((s1.val + s2.val : ℕ) : ZMod (m i)) s1 s2 rfl
  -- Inject T_fin into (Fin 2 × (Fin 48 → Bool)) × (Fin 16 → Fin 6).
  let cVec (xye : (ℕ × ℕ) × Fin 2) (d : Fin 48) : Bool :=
    if h : xye ∈ T_fin then decide (Classical.choose (hcarry xye h) d.succ = 1) else false
  let pIdx (xye : (ℕ × ℕ) × Fin 2) (i : Fin 16) : Fin 6 :=
    if h : xye ∈ T_fin then
      let rx := xye.1.1 % q; let ry := xye.1.2 % q
      let p1 := U (u_dig rx) i - f_tr i (U (u_dig rx)); let p2 := U (u_dig ry) i - f_tr i (U (u_dig ry))
      let S_r := RepFin i (p1 + p2) (σ_dig rx i) (σ_dig ry i)
      have hm : (p1, p2) ∈ S_r := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        ((hD0 rx).mp ((hD xye.1.1).mp (Finset.mem_filter.mp h).2.1).2).2 i,
        ((hD0 ry).mp ((hD xye.1.2).mp (Finset.mem_filter.mp h).2.2.1).2).2 i, rfl⟩
      Fin.castLE (hRep6 i (p1 + p2) (σ_dig rx i) (σ_dig ry i)) ((Fintype.equivFinOfCardEq (Fintype.card_coe S_r)) ⟨(p1, p2), hm⟩)
    else ⟨0, by omega⟩
  have hle : T_fin.card ≤ Fintype.card ((Fin 2 × (Fin 48 → Bool)) × (Fin 16 → Fin 6)) := by
    rw [← Fintype.card_coe T_fin]
    refine Fintype.card_le_of_injective (fun xye : T_fin => ((xye.val.2, cVec xye.val), pIdx xye.val)) fun x1s x2s heq => Subtype.ext ?_
    set x1 := x1s.val; have hx1 : x1 ∈ T_fin := x1s.property; set x2 := x2s.val; have hx2 : x2 ∈ T_fin := x2s.property
    have he_eq : x1.2 = x2.2 := congrArg (fun z => z.1.1) heq
    have hβ_eq : cVec x1 = cVec x2 := congrArg (fun z => z.1.2) heq
    have hidx_eq : pIdx x1 = pIdx x2 := congrArg Prod.snd heq
    have hm1 := (Finset.mem_filter.mp hx1).2; have hm2 := (Finset.mem_filter.mp hx2).2
    have hfib := hτ_fib x1.1.1 ((hD _).mp hm1.1).1 x2.1.1 ((hD _).mp hm2.1).1 (hm1.2.2.2.trans hm2.2.2.2.symm)
    set η1 := Classical.choose (hcarry x1 hx1); set η2 := Classical.choose (hcarry x2 hx2)
    have hη1 := Classical.choose_spec (hcarry x1 hx1); have hη2 := Classical.choose_spec (hcarry x2 hx2)
    have hη_eq : η1 = η2 := funext (Fin.cases (hη1.1.trans hη2.1.symm) fun d => by
      have hbd := congrFun hβ_eq d; dsimp only [cVec] at hbd; simp only [hx1, hx2, dite_true] at hbd
      have hiff := decide_eq_decide.mp (show decide (η1 d.succ = 1) = decide (η2 d.succ = 1) from hbd)
      have := (hη1.2.2 d).1; have := (hη2.2.2 d).1; dsimp only [η1, η2] at hiff ⊢; omega)
    -- Equal carries and e force equal modular sums u_dig and σ_dig.
    have hu_sum : u_dig (x1.1.1 % q) + u_dig (x1.1.2 % q) = u_dig (x2.1.1 % q) + u_dig (x2.1.2 % q) := by
      have hc : ∀ r : Fin 32, (((x1.1.1 % q / (p * f) ^ r.val) % p : ℕ) : ZMod p) + (((x1.1.2 % q / (p * f) ^ r.val) % p : ℕ) : ZMod p) =
          (((x2.1.1 % q / (p * f) ^ r.val) % p : ℕ) : ZMod p) + (((x2.1.2 % q / (p * f) ^ r.val) % p : ℕ) : ZMod p) := fun r => by
        set d : Fin 48 := ⟨r.val, by have := r.isLt; omega⟩
        have h1 := (hη1.2.2 d).2; have h2 := (hη2.2.2 d).2; rw [(hrad.2.1 r).2.2, (hrad.2.1 r).2.1] at h1 h2
        have hc1 := congrArg (Nat.cast (R := ZMod p)) h1; have hc2 := congrArg (Nat.cast (R := ZMod p)) h2
        simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, mul_zero, add_zero] at hc1 hc2
        have hmd : ∀ a, (((a / (p * f) ^ r.val) % (p * f) : ℕ) : ZMod p) = (((a / (p * f) ^ r.val) % p : ℕ) : ZMod p) := fun a => by
          rw [← ZMod.natCast_mod, Nat.mod_mul_right_mod, ZMod.natCast_mod]
        rw [hmd, hmd, hmd] at hc1 hc2; dsimp only [η1, η2] at hη_eq; rw [hη_eq, he_eq] at hc1; exact add_right_cancel (hc1.trans hc2.symm)
      funext i; apply Prod.ext
      · simp only [Pi.add_apply, Prod.fst_add, hu_dig]; exact hc ⟨2 * i.val, by have := i.isLt; omega⟩
      · simp only [Pi.add_apply, Prod.snd_add, hu_dig]; exact hc ⟨2 * i.val + 1, by have := i.isLt; omega⟩
    have hσy : ∀ i : Fin 16, σ_dig (x1.1.2 % q) i = σ_dig (x2.1.2 % q) i := fun i => by
      have := hm0 i; set d : Fin 48 := ⟨32 + i.val, by have := i.isLt; omega⟩
      have h1 := (hη1.2.2 d).2; have h2 := (hη2.2.2 d).2; rw [(hrad.2.2.1 i).2.2, (hrad.2.2.1 i).2.1] at h1 h2
      have hc1 := congrArg (Nat.cast (R := ZMod (m i))) h1; have hc2 := congrArg (Nat.cast (R := ZMod (m i))) h2
      simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, mul_zero, add_zero] at hc1 hc2
      have hmd : ∀ a, (((a / ((p * f) ^ 32 * (Finset.univ.filter fun j : Fin 16 => j.val < i.val).prod fun j => m j * f)) % (m i * f) : ℕ) : ZMod (m i)) = ((σ_dig a i).val : ZMod (m i)) := fun a => by
        rw [← ZMod.natCast_mod, ← hσ_dig a i]
      rw [hmd, hmd, hmd] at hc1 hc2; dsimp only [η1, η2] at hη_eq; rw [hη_eq, he_eq] at hc1
      have hsm := add_right_cancel (hc1.trans hc2.symm); rw [hfib.2.2.2 i] at hsm
      have hv' := congrArg ZMod.val (add_left_cancel hsm)
      rw [ZMod.val_natCast_of_lt (σ_dig _ i).isLt, ZMod.val_natCast_of_lt (σ_dig _ i).isLt] at hv'; exact Fin.ext hv'
    -- Plane-by-plane induction shows U(u_dig(x1.1.1 % q)) = U(u_dig(x2.1.1 % q)).
    set u1' := U (u_dig (x1.1.1 % q)); set v1' := U (u_dig (x1.1.2 % q))
    set u2' := U (u_dig (x2.1.1 % q)); set v2' := U (u_dig (x2.1.2 % q))
    have hU_sum : u1' + v1' = u2' + v2' := by dsimp only [u1', v1', u2', v2']; rw [← hU_add, ← hU_add, hu_sum]
    have huv : ∀ d ≤ 16, ∀ i : Fin 16, i.val < d → u1' i = u2' i ∧ v1' i = v2' i := by
      intro d; induction d with
      | zero => intro _ i hi; omega
      | succ d ih =>
        intro hd16 i hi; by_cases hlt : i.val < d; · exact ih (by omega) i hlt
        · have hf1 := hf_tr i u1' u2' fun j hj => (ih (by omega) j (by omega)).1
          have hf2 := hf_tr i v1' v2' fun j hj => (ih (by omega) j (by omega)).2
          set p1_1 := u1' i - f_tr i u1'; set p2_1 := v1' i - f_tr i v1'
          set p1_2 := u2' i - f_tr i u2'; set p2_2 := v2' i - f_tr i v2'
          have htgt : p1_1 + p2_1 = p1_2 + p2_2 := by
            have hs := congrFun hU_sum i; simp only [Pi.add_apply] at hs; dsimp only [p1_1, p2_1, p1_2, p2_2]; rw [hf1, hf2]
            have hsa : ∀ a b c d : ZMod p × ZMod p, (a - c) + (b - d) = (a + b) - (c + d) := fun _ _ _ _ => by abel
            rw [hsa, hsa, hs]
          have hidx_i := congrFun hidx_eq i; dsimp only [pIdx] at hidx_i; simp only [hx1, hx2, dite_true] at hidx_i
          have hsame : ∀ tA tB, tA = tB → ∀ (sA1 sB1 sA2 sB2 : Fin (m i)), sA1 = sB1 → sA2 = sB2 →
              ∀ (rA : RepFin i tA sA1 sA2) (rB : RepFin i tB sB1 sB2),
              ((Fintype.equivFinOfCardEq (Fintype.card_coe (RepFin i tA sA1 sA2))) rA).val =
              ((Fintype.equivFinOfCardEq (Fintype.card_coe (RepFin i tB sB1 sB2))) rB).val → rA.val = rB.val := by
            rintro tA _ rfl sA1 _ sA2 _ rfl rfl rA rB hv'
            exact congrArg Subtype.val ((Fintype.equivFinOfCardEq (Fintype.card_coe (RepFin i tA sA1 sA2))).injective (Fin.ext hv'))
          have hp12 : (p1_1, p2_1) = (p1_2, p2_2) := hsame _ _ htgt _ _ _ _ (hfib.2.2.2 i) (hσy i)
            ⟨(p1_1, p2_1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((hD0 _).mp ((hD _).mp hm1.1).2).2 i, ((hD0 _).mp ((hD _).mp hm1.2.1).2).2 i, rfl⟩⟩
            ⟨(p1_2, p2_2), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((hD0 _).mp ((hD _).mp hm2.1).2).2 i, ((hD0 _).mp ((hD _).mp hm2.2.1).2).2 i, rfl⟩⟩
            (congrArg Fin.val hidx_i)
          have h1 := congrArg Prod.fst hp12; have h2 := congrArg Prod.snd hp12
          dsimp only [p1_1, p1_2, p2_1, p2_2] at h1 h2; rw [hf1] at h1; rw [hf2] at h2
          exact ⟨sub_left_inj.mp h1, sub_left_inj.mp h2⟩
    have hu_eq : u_dig (x1.1.1 % q) = u_dig (x2.1.1 % q) := hU_bij.1 (funext fun i => (huv 16 (le_refl 16) i i.isLt).1)
    have hrx : x1.1.1 % q = x2.1.1 % q := hMR.1 _ (by rw [← hq_eq]; exact Nat.mod_lt _ hq_pos) _ (by rw [← hq_eq]; exact Nat.mod_lt _ hq_pos) fun d => by
      by_cases hd32 : d.val < 32
      · set r : Fin 32 := ⟨d.val, hd32⟩; rw [(hrad.2.1 r).2.2, (hrad.2.1 r).2.1]
        have hdiv := hfib.2.1 r; rw [hj_vec, hj_vec] at hdiv
        have hmod : ((x1.1.1 % q / (p * f) ^ r.val) % (p * f)) % p = ((x2.1.1 % q / (p * f) ^ r.val) % (p * f)) % p := by
          rw [Nat.mod_mul_right_mod, Nat.mod_mul_right_mod]
          set i : Fin 16 := ⟨r.val / 2, by omega⟩; have hui := congrFun hu_eq i; rw [hu_dig, hu_dig] at hui
          rcases Nat.even_or_odd' r.val with ⟨k0, hk0 | hk0⟩
          · have hfst := congrArg Prod.fst hui; rw [show 2 * i.val = r.val by dsimp only [i]; omega] at hfst
            have hv' := congrArg ZMod.val hfst; rwa [ZMod.val_natCast_of_lt (Nat.mod_lt _ hp.pos), ZMod.val_natCast_of_lt (Nat.mod_lt _ hp.pos)] at hv'
          · have hsnd := congrArg Prod.snd hui; rw [show 2 * i.val + 1 = r.val by dsimp only [i]; omega] at hsnd
            have hv' := congrArg ZMod.val hsnd; rwa [ZMod.val_natCast_of_lt (Nat.mod_lt _ hp.pos), ZMod.val_natCast_of_lt (Nat.mod_lt _ hp.pos)] at hv'
        have hd1 := Nat.div_add_mod ((x1.1.1 % q / (p * f) ^ r.val) % (p * f)) p; rw [hdiv, hmod] at hd1
        exact hd1.symm.trans (Nat.div_add_mod _ p)
      · set i : Fin 16 := ⟨d.val - 32, by have := d.isLt; omega⟩; rw [show d.val = 32 + i.val by dsimp only [i]; omega, (hrad.2.2.1 i).2.2, (hrad.2.2.1 i).2.1]
        have hdiv := hfib.2.2.1 i; rw [hj_cls, hj_cls] at hdiv
        have hmod : ((x1.1.1 % q / ((p * f) ^ 32 * (Finset.univ.filter fun j : Fin 16 => j.val < i.val).prod fun j => m j * f)) % (m i * f)) % m i =
            ((x2.1.1 % q / ((p * f) ^ 32 * (Finset.univ.filter fun j : Fin 16 => j.val < i.val).prod fun j => m j * f)) % (m i * f)) % m i := by
          rw [← hσ_dig (x1.1.1 % q) i, ← hσ_dig (x2.1.1 % q) i, hfib.2.2.2 i]
        have hd1 := Nat.div_add_mod ((x1.1.1 % q / ((p * f) ^ 32 * (Finset.univ.filter fun j : Fin 16 => j.val < i.val).prod fun j => m j * f)) % (m i * f)) (m i)
        rw [hdiv, hmod] at hd1; exact hd1.symm.trans (Nat.div_add_mod _ (m i))
    have hx_eq : x1.1.1 = x2.1.1 := by have h1 := Nat.div_add_mod x1.1.1 q; rw [hfib.1, hrx] at h1; linarith [Nat.div_add_mod x2.1.1 q]
    exact Prod.ext (Prod.ext hx_eq (by have h1 := hm1.2.2.1; have h2 := hm2.2.2.1; rw [hx_eq, he_eq] at h1; omega)) he_eq
  simpa [Fintype.card_prod, Fintype.card_pi, Fintype.card_fin, Fintype.card_bool] using hle

/-- Given a depth-16 fixed-fanout tree evaluator satisfying prefix locality, soundness, and
completeness with path uniqueness, if two targets v₁, v₂ < Q share the same quotient and filler
header, depth-i slot labels (active flag, classes, and colors), and leaf tags (low carry bit and
ternary residue comparisons against Q % q and ⌈Q / 2⌉ % q), then every carry-split label-list entry
satisfies L₀ v₁ ℓ₁ ℓ₂ e ≤ L₀ v₂ ℓ₁ ℓ₂ e. -/
theorem block48_labeledTree_transport :
    ∀ (p : ℕ), Nat.Prime p → ∀ (m : Fin 16 → ℕ), (∀ (i : Fin 16), 2 ≤ m i) → ∀ (t : Fin 16 → ℕ),
      ∀ (f : ℕ), 2 ≤ f → ∀ (q : ℕ), q = (p * f) ^ (32 : ℕ) * Finset.prod (Finset.univ : Finset (Fin 16))
      (fun (i : Fin 16) => m i * f) → ∀ (Q : ℕ), 1 ≤ Q → ∀ (U : (Fin 16 → Prod (ZMod p) (ZMod p)) →
      (Fin 16 → Prod (ZMod p) (ZMod p))), Function.Bijective U → (∀ (v₁ : Fin 16 →
      Prod (ZMod p) (ZMod p)), ∀ (v₂ : Fin 16 → Prod (ZMod p) (ZMod p)), U (v₁ + v₂) = U v₁ + U v₂) →
      ∀ (Uinv : (Fin 16 → Prod (ZMod p) (ZMod p)) → (Fin 16 → Prod (ZMod p) (ZMod p))), (∀ (x : Fin 16 →
      Prod (ZMod p) (ZMod p)), Uinv (U x) = x) → (∀ (y : Fin 16 →
      Prod (ZMod p) (ZMod p)), U (Uinv y) = y) → ∀ (f_tr : Fin 16 → (Fin 16 → Prod (ZMod p) (ZMod p)) →
      Prod (ZMod p) (ZMod p)), (∀ (i : Fin 16), ∀ (x : Fin 16 → Prod (ZMod p) (ZMod p)), ∀ (y : Fin 16 →
      Prod (ZMod p) (ZMod p)), (∀ (j : Fin 16), Fin.val j < Fin.val i → x j = y j) →
      f_tr i x = f_tr i y) → ∀ (u_dig : ℕ → Fin 16 → Prod (ZMod p) (ZMod p)), (∀ (a : ℕ),
      ∀ (i : Fin 16), u_dig a i = Prod.mk (((a / (p * f) ^ (2 * Fin.val i)) % p : ℕ) : ZMod p) (((a /
      (p * f) ^ (2 * Fin.val i + 1)) % p : ℕ) : ZMod p)) → ∀ (j_vec : ℕ → Fin 32 → ℕ), (∀ (a : ℕ),
      ∀ (r : Fin 32), j_vec a r = ((a / (p * f) ^ (Fin.val r)) % (p * f)) / p) → ∀ (σ_dig : ℕ →
      ∀ (i : Fin 16), Fin (m i)), (∀ (a : ℕ), ∀ (i : Fin 16), Fin.val (σ_dig a i) =
      ((a / ((p * f) ^ (32 : ℕ) * Finset.prod (Finset.filter (fun (j : Fin 16) =>
      Fin.val j < Fin.val i) (Finset.univ : Finset (Fin 16))) (fun (j : Fin 16) =>
      m j * f))) % (m i * f)) % m i) → ∀ (j_cls : ℕ → Fin 16 → ℕ), (∀ (a : ℕ),
      ∀ (i : Fin 16), j_cls a i = ((a / ((p * f) ^ (32 : ℕ) * Finset.prod (Finset.filter (fun
      (j : Fin 16) => Fin.val j < Fin.val i) (Finset.univ : Finset (Fin 16))) (fun (j : Fin 16) =>
      m j * f))) % (m i * f)) / m i) → ∀ (z : ∀ (i : Fin 16), Fin (m i) → Fin (m i) → ZMod p),
      ∀ (M : Fin 16 → ℕ), ∀ (C : ∀ (i : Fin 16), ZMod p → Fin (M i)),
      ∀ (D0 : Set ℕ), (∀ (a : ℕ), a ∈ D0 ↔ a < q ∧ ∀ (i : Fin 16),
      (U (u_dig a)) i - f_tr i (U (u_dig a)) ∈ patchedClass (m i) p ((t i : ℕ) : ZMod p) (z i)
      (σ_dig a i)) → ∀ (D : Set ℕ), (∀ (x : ℕ), x ∈ D ↔ x < Q ∧ x % q ∈ D0) → ∀ (T₀ : ℕ), ∀ (τ₀ : ℕ →
      Fin T₀), (∀ (x : ℕ), x < Q → ∀ (y : ℕ), y < Q → (τ₀ x = τ₀ y ↔ x / q = y / q ∧
      decide (Q ≤ 2 * x) = decide (Q ≤ 2 * y) ∧ (∀ (r : Fin 32), j_vec (x % q) r = j_vec (y % q) r) ∧
      (∀ (i : Fin 16), j_cls (x % q) i = j_cls (y % q) i) ∧
      (∀ (i : Fin 16), σ_dig (x % q) i = σ_dig (y % q) i) ∧
      (∀ (i : Fin 16), C i (Prod.fst ((U (u_dig (x % q))) i - f_tr i (U (u_dig (x % q)))) * ZMod.inv p
      ((t i + Fin.val (σ_dig (x % q) i) : ℕ) : ZMod p)) =
      C i (Prod.fst ((U (u_dig (y % q))) i - f_tr i (U (u_dig (y % q)))) * ZMod.inv p ((t i + Fin.val
      (σ_dig (y % q) i) : ℕ) : ZMod p))))) → ∀ (L₀ : ℕ → Fin T₀ → Fin T₀ → Fin 2 → ℕ), (∀ (v : ℕ),
      ∀ (ℓ₁ : Fin T₀), ∀ (ℓ₂ : Fin T₀), ∀ (e : Fin 2), L₀ v ℓ₁ ℓ₂ e =
      Set.ncard (Set.ofPred (fun (xy : Prod ℕ ℕ) => Prod.fst xy ∈ D ∧ Prod.snd xy ∈ D ∧
      Prod.fst xy + Prod.snd xy = v + Fin.val e * Q ∧ τ₀ (Prod.fst xy) = ℓ₁ ∧ τ₀ (Prod.snd xy) = ℓ₂))) →
      ∀ (R : ℕ → ℕ), (∀ (d : ℕ), R d = (block48BasePred p m d + 1) * f) → ∀ (cinOf : (Fin 48 → Bool) →
      Fin 48 → ℕ), (∀ (β : Fin 48 → Bool), ∀ (d : Fin 48), cinOf β d =
      cond ((Fin.cons Bool.false β : Fin 49 → Bool) (Fin.castSucc d)) 1 0) → ∀ (res : ℕ → Fin 48 →
      ℕ), (∀ (a : ℕ), ∀ (d : Fin 48), res a d = ((a / mixedRadixPlace R (Fin.val d)) % R (Fin.val d)) %
      (block48BasePred p m (Fin.val d) + 1)) → ∀ (fil : ℕ → Fin 48 → ℕ), (∀ (a : ℕ),
      ∀ (d : Fin 48), fil a d = ((a / mixedRadixPlace R (Fin.val d)) % R (Fin.val d)) /
      (block48BasePred p m (Fin.val d) + 1)) → ∀ (resFromPair : (Fin 16 → Prod (ZMod p) (ZMod p)) →
      (∀ (i : Fin 16), Fin (m i)) → Fin 48 → ℕ), (∀ (a : ℕ),
      ∀ (d : Fin 48), resFromPair (u_dig a) (σ_dig a) d = res a d) → (∀ (u_v : Fin 16 →
      Prod (ZMod p) (ZMod p)), ∀ (σ_v : ∀ (i : Fin 16), Fin (m i)),
      ∀ (d : Fin 48), resFromPair u_v σ_v d < block48BasePred p m (Fin.val d) + 1) → (∀ (u_v : Fin 16 →
      Prod (ZMod p) (ZMod p)), ∀ (σ_v : ∀ (i : Fin 16), Fin (m i)), ∀ (i : Fin 16),
      ∀ (h0 : 2 * Fin.val i < 48), ∀ (h1 : 2 * Fin.val i + 1 < 48),
      ∀ (h2 : 32 + Fin.val i < 48), resFromPair u_v σ_v (Fin.mk (2 * Fin.val i) h0) =
      ZMod.val (Prod.fst (u_v i)) ∧ resFromPair u_v σ_v (Fin.mk (2 * Fin.val i + 1) h1) =
      ZMod.val (Prod.snd (u_v i)) ∧ resFromPair u_v σ_v (Fin.mk (32 + Fin.val i) h2) =
      Fin.val (σ_v i)) → ∀ (wVecOf : ℕ → Prod (Fin 2) (Fin 48 → Bool) → Fin 16 →
      Prod (ZMod p) (ZMod p)), (∀ (v : ℕ), ∀ (γ : Prod (Fin 2) (Fin 48 → Bool)), ∀ (i : Fin 16),
      ∀ (h0 : 2 * Fin.val i < 48), ∀ (h1 : 2 * Fin.val i + 1 < 48), wVecOf v γ i =
      Prod.mk (((res ((v + Fin.val (Prod.fst γ) * Q) % q) (Fin.mk (2 * Fin.val i) h0) : ℕ) : ZMod p) -
      ((cinOf (Prod.snd γ) (Fin.mk (2 * Fin.val i) h0) : ℕ) : ZMod p)) (((res ((v + Fin.val
      (Prod.fst γ) * Q) % q) (Fin.mk (2 * Fin.val i + 1) h1) : ℕ) : ZMod p) - ((cinOf (Prod.snd γ)
      (Fin.mk (2 * Fin.val i + 1) h1) : ℕ) : ZMod p))) → ∀ (hClsOf : ℕ → Prod (Fin 2) (Fin 48 → Bool) →
      ∀ (i : Fin 16), ZMod (m i)), (∀ (v : ℕ), ∀ (γ : Prod (Fin 2) (Fin 48 → Bool)), ∀ (i : Fin 16),
      ∀ (h2 : 32 + Fin.val i < 48), hClsOf v γ i = ((res ((v + Fin.val (Prod.fst γ) * Q) % q) (Fin.mk
      (32 + Fin.val i) h2) : ℕ) : ZMod (m i)) - ((cinOf (Prod.snd γ) (Fin.mk
      (32 + Fin.val i) h2) : ℕ) : ZMod (m i))) → ∀ (evalTree : ℕ → Prod (Fin 2) (Fin 48 → Bool) →
      (∀ (j : Fin 16), Fin (2 * m j)) → ℕ → Option (Prod (Fin 16 →
      Prod (ZMod p) (ZMod p)) (Prod (Fin 16 → Prod (ZMod p) (ZMod p)) (Prod (∀ (i : Fin 16),
      Fin (m i)) (∀ (i : Fin 16), Fin (m i)))))), (∀ (v : ℕ), ∀ (γ : Prod (Fin 2) (Fin 48 → Bool)),
      ∀ (path : ∀ (j : Fin 16), Fin (2 * m j)), ∀ (d : ℕ), d ≤ 16 → ∀ (st : Prod (Fin 16 →
      Prod (ZMod p) (ZMod p)) (Prod (Fin 16 → Prod (ZMod p) (ZMod p)) (Prod (∀ (i : Fin 16),
      Fin (m i)) (∀ (i : Fin 16), Fin (m i))))), evalTree v γ path d = Option.some st →
      (∀ (i : Fin 16), Fin.val i < d → Prod.fst st i + Prod.fst (Prod.snd st) i = U (wVecOf v γ) i ∧
      Prod.fst st i - f_tr i (Prod.fst st) ∈ patchedClass (m i) p ((t i : ℕ) : ZMod p) (z i) (Prod.fst
      (Prod.snd (Prod.snd st)) i) ∧ Prod.fst (Prod.snd st) i - f_tr i (Prod.fst
      (Prod.snd st)) ∈ patchedClass (m i) p ((t i : ℕ) : ZMod p) (z i) (Prod.snd (Prod.snd
      (Prod.snd st)) i) ∧ ((Fin.val (Prod.fst (Prod.snd (Prod.snd st)) i) + Fin.val (Prod.snd (Prod.snd
      (Prod.snd st)) i) : ℕ) : ZMod (m i)) = hClsOf v γ i) ∧ (∀ (i : Fin 16), Fin.val i < d →
      ∃ (st_i : Prod (Fin 16 → Prod (ZMod p) (ZMod p)) (Prod (Fin 16 →
      Prod (ZMod p) (ZMod p)) (Prod (∀ (i : Fin 16), Fin (m i)) (∀ (i : Fin 16), Fin (m i))))),
      evalTree v γ path (Fin.val i + 1) = Option.some st_i ∧ (∀ (j : Fin 16), Fin.val j ≤ Fin.val i →
      Prod.fst st_i j = Prod.fst st j ∧ Prod.fst (Prod.snd st_i) j = Prod.fst (Prod.snd st) j ∧
      Prod.fst (Prod.snd (Prod.snd st_i)) j = Prod.fst (Prod.snd (Prod.snd st)) j ∧
      Prod.snd (Prod.snd (Prod.snd st_i)) j = Prod.snd (Prod.snd (Prod.snd st)) j))) → (∀ (v : ℕ),
      ∀ (γ : Prod (Fin 2) (Fin 48 → Bool)), ∀ (st : Prod (Fin 16 →
      Prod (ZMod p) (ZMod p)) (Prod (Fin 16 → Prod (ZMod p) (ZMod p)) (Prod (∀ (i : Fin 16),
      Fin (m i)) (∀ (i : Fin 16), Fin (m i))))), (∀ (i : Fin 16),
      Prod.fst st i + Prod.fst (Prod.snd st) i = U (wVecOf v γ) i ∧
      Prod.fst st i - f_tr i (Prod.fst st) ∈ patchedClass (m i) p ((t i : ℕ) : ZMod p) (z i) (Prod.fst
      (Prod.snd (Prod.snd st)) i) ∧ Prod.fst (Prod.snd st) i - f_tr i (Prod.fst
      (Prod.snd st)) ∈ patchedClass (m i) p ((t i : ℕ) : ZMod p) (z i) (Prod.snd (Prod.snd
      (Prod.snd st)) i) ∧ ((Fin.val (Prod.fst (Prod.snd (Prod.snd st)) i) + Fin.val (Prod.snd (Prod.snd
      (Prod.snd st)) i) : ℕ) : ZMod (m i)) = hClsOf v γ i) →
      ∃ (path : ∀ (j : Fin 16), Fin (2 * m j)), evalTree v γ path 16 = Option.some st ∧
      ∀ (path' : ∀ (j : Fin 16), Fin (2 * m j)), evalTree v γ path' 16 = Option.some st →
      path' = path) → ∀ (v₁ : ℕ), v₁ < Q → ∀ (v₂ : ℕ), v₂ < Q →
      (∀ (e : Fin 2), (v₁ + Fin.val e * Q) / q = (v₂ + Fin.val e * Q) / q ∧
      ∀ (d : Fin 48), fil ((v₁ + Fin.val e * Q) % q) d = fil ((v₂ + Fin.val e * Q) % q) d) →
      (∀ (i : Fin 16), ∀ (γ : Prod (Fin 2) (Fin 48 → Bool)), ∀ (path : ∀ (j : Fin 16), Fin (2 * m j)),
      ∀ (st1 : Prod (Fin 16 → Prod (ZMod p) (ZMod p)) (Prod (Fin 16 →
      Prod (ZMod p) (ZMod p)) (Prod (∀ (i : Fin 16), Fin (m i)) (∀ (i : Fin 16), Fin (m i))))),
      evalTree v₁ γ path (Fin.val i + 1) = Option.some st1 → ∃ (st2 : Prod (Fin 16 →
      Prod (ZMod p) (ZMod p)) (Prod (Fin 16 → Prod (ZMod p) (ZMod p)) (Prod (∀ (i : Fin 16),
      Fin (m i)) (∀ (i : Fin 16), Fin (m i))))), evalTree v₂ γ path (Fin.val i + 1) = Option.some st2 ∧
      Prod.fst (Prod.snd (Prod.snd st1)) i = Prod.fst (Prod.snd (Prod.snd st2)) i ∧
      Prod.snd (Prod.snd (Prod.snd st1)) i = Prod.snd (Prod.snd (Prod.snd st2)) i ∧
      C i (Prod.fst (Prod.fst st1 i - f_tr i (Prod.fst st1)) * ZMod.inv p ((t i + Fin.val (Prod.fst
      (Prod.snd (Prod.snd st1)) i) : ℕ) : ZMod p)) = C i (Prod.fst (Prod.fst st2 i - f_tr i
      (Prod.fst st2)) * ZMod.inv p ((t i + Fin.val (Prod.fst (Prod.snd
      (Prod.snd st2)) i) : ℕ) : ZMod p)) ∧ C i (Prod.fst (Prod.fst (Prod.snd st1) i - f_tr i (Prod.fst
      (Prod.snd st1))) * ZMod.inv p ((t i + Fin.val (Prod.snd (Prod.snd
      (Prod.snd st1)) i) : ℕ) : ZMod p)) = C i (Prod.fst (Prod.fst (Prod.snd st2) i - f_tr i (Prod.fst
      (Prod.snd st2))) * ZMod.inv p ((t i + Fin.val (Prod.snd (Prod.snd
      (Prod.snd st2)) i) : ℕ) : ZMod p))) → (∀ (γ : Prod (Fin 2) (Fin 48 → Bool)),
      ∀ (path : ∀ (j : Fin 16), Fin (2 * m j)), ∀ (st1 : Prod (Fin 16 →
      Prod (ZMod p) (ZMod p)) (Prod (Fin 16 → Prod (ZMod p) (ZMod p)) (Prod (∀ (i : Fin 16),
      Fin (m i)) (∀ (i : Fin 16), Fin (m i))))), ∀ (st2 : Prod (Fin 16 →
      Prod (ZMod p) (ZMod p)) (Prod (Fin 16 → Prod (ZMod p) (ZMod p)) (Prod (∀ (i : Fin 16),
      Fin (m i)) (∀ (i : Fin 16), Fin (m i))))), evalTree v₁ γ path 16 = Option.some st1 →
      evalTree v₂ γ path 16 = Option.some st2 → ∀ (d : Fin 48),
      (resFromPair (Uinv (Prod.fst st1)) (Prod.fst (Prod.snd (Prod.snd st1))) d + resFromPair (Uinv
      (Prod.fst (Prod.snd st1))) (Prod.snd (Prod.snd (Prod.snd st1))) d + cinOf (Prod.snd γ) d) /
      (block48BasePred p m (Fin.val d) + 1) = (resFromPair (Uinv (Prod.fst st2)) (Prod.fst (Prod.snd
      (Prod.snd st2))) d + resFromPair (Uinv (Prod.fst (Prod.snd st2))) (Prod.snd (Prod.snd
      (Prod.snd st2))) d + cinOf (Prod.snd γ) d) / (block48BasePred p m (Fin.val d) + 1) ∧
      (resFromPair (Uinv (Prod.fst st1)) (Prod.fst (Prod.snd (Prod.snd st1))) d < res (Q % q) d ↔
      resFromPair (Uinv (Prod.fst st2)) (Prod.fst (Prod.snd (Prod.snd st2))) d < res (Q % q) d) ∧
      (resFromPair (Uinv (Prod.fst st1)) (Prod.fst (Prod.snd (Prod.snd st1))) d = res (Q % q) d ↔
      resFromPair (Uinv (Prod.fst st2)) (Prod.fst (Prod.snd (Prod.snd st2))) d = res (Q % q) d) ∧
      (resFromPair (Uinv (Prod.fst (Prod.snd st1))) (Prod.snd (Prod.snd (Prod.snd st1))) d < res
      (Q % q) d ↔ resFromPair (Uinv (Prod.fst (Prod.snd st2))) (Prod.snd (Prod.snd
      (Prod.snd st2))) d < res (Q % q) d) ∧ (resFromPair (Uinv (Prod.fst (Prod.snd st1))) (Prod.snd
      (Prod.snd (Prod.snd st1))) d = res (Q % q) d ↔ resFromPair (Uinv (Prod.fst (Prod.snd st2)))
      (Prod.snd (Prod.snd (Prod.snd st2))) d = res (Q % q) d) ∧
      (resFromPair (Uinv (Prod.fst st1)) (Prod.fst (Prod.snd (Prod.snd st1))) d < res
      (((Q + 1) / 2) % q) d ↔ resFromPair (Uinv (Prod.fst st2)) (Prod.fst (Prod.snd
      (Prod.snd st2))) d < res (((Q + 1) / 2) % q) d) ∧ (resFromPair (Uinv (Prod.fst st1)) (Prod.fst
      (Prod.snd (Prod.snd st1))) d = res (((Q + 1) / 2) % q) d ↔
      resFromPair (Uinv (Prod.fst st2)) (Prod.fst (Prod.snd (Prod.snd st2))) d =
      res (((Q + 1) / 2) % q) d) ∧ (resFromPair (Uinv (Prod.fst (Prod.snd st1))) (Prod.snd (Prod.snd
      (Prod.snd st1))) d < res (((Q + 1) / 2) % q) d ↔ resFromPair (Uinv (Prod.fst (Prod.snd st2)))
      (Prod.snd (Prod.snd (Prod.snd st2))) d < res (((Q + 1) / 2) % q) d) ∧
      (resFromPair (Uinv (Prod.fst (Prod.snd st1))) (Prod.snd (Prod.snd (Prod.snd st1))) d =
      res (((Q + 1) / 2) % q) d ↔ resFromPair (Uinv (Prod.fst (Prod.snd st2))) (Prod.snd (Prod.snd
      (Prod.snd st2))) d = res (((Q + 1) / 2) % q) d)) → ∀ (ℓ₁ : Fin T₀), ∀ (ℓ₂ : Fin T₀),
      ∀ (e : Fin 2), L₀ v₁ ℓ₁ ℓ₂ e ≤ L₀ v₂ ℓ₁ ℓ₂ e := by
  intro p hp m hm t f hf q hq Q hQ U hU_bij hU_add Uinv hUinv_l hUinv_r f_tr hf_tr u_dig hu_dig j_vec hj_vec σ_dig hσ_dig j_cls hj_cls z M C D0 hD0 D hD T₀ τ₀ hτ_iff L₀ hL₀ R hR cinOf hcin res hres fil hfil resFP hresFP_eq hresFP_lt hresFP_c wVecOf hwV hClsOf hhC ev hev_s hev_c v₁ hv₁ v₂ hv₂ hhead hlab hleaf ℓ₁ ℓ₂ e
  have : NeZero p := ⟨hp.ne_zero⟩; have hm0 : ∀ i, NeZero (m i) := fun i => ⟨by have := hm i; omega⟩
  classical
  set B : ℕ → ℕ := fun d => block48BasePred p m d + 1
  have hrad := block48_radix_identities p hp.two_le m hm f hf R hR
  have hq_eq : q = mixedRadixPlace R 48 := hq.trans hrad.2.2.2.symm
  have hq_pos : 0 < q := by rw [hq_eq]; exact Finset.prod_pos fun d hd => Nat.lt_of_lt_of_le (by norm_num) (hrad.1 d (Finset.mem_range.mp hd)).2
  have hMR := mixedRadix_digits_and_carry 48 R fun d hd => (hrad.1 d hd).2
  have hB_pos : ∀ d : Fin 48, 0 < B d.val := fun d => by have := (hrad.1 d.val d.isLt).1; dsimp only [B]; omega
  have hR_pos : ∀ d : Fin 48, 0 < R d.val := fun d => by have := (hrad.1 d.val d.isLt).2; omega
  let dig (a : ℕ) (d : Fin 48) : ℕ := (a / mixedRadixPlace R d.val) % R d.val
  have hfil_lt : ∀ a d, fil a d < f := fun a d => by rw [hfil]; exact Nat.div_lt_of_lt_mul (by rw [← hR d.val]; exact Nat.mod_lt _ (hR_pos d))
  have hres_lt : ∀ a d, res a d < B d.val := fun a d => by rw [hres]; exact Nat.mod_lt _ (hB_pos d)
  have hdsplit : ∀ a d, dig a d = res a d + B d.val * fil a d := fun a d => by
    rw [hres, hfil]; dsimp only [dig, B]; have := Nat.mod_add_div ((a / mixedRadixPlace R d.val) % R d.val) (block48BasePred p m d.val + 1); omega
  -- Helper: split quotient-remainder comparison a < b.
  have hdiv_lt : ∀ a b M : ℕ, 0 < M → (a < b ↔ a / M < b / M ∨ (a / M = b / M ∧ a % M < b % M)) := fun a b M hM => by
    have ha := Nat.div_add_mod a M; have hb := Nat.div_add_mod b M; have := Nat.mod_lt a hM; have := Nat.mod_lt b hM
    constructor
    · intro hlt; by_cases he : a / M = b / M; · exact Or.inr ⟨he, by rw [he] at ha; omega⟩
      · left; by_contra hge; have hm' := Nat.mul_le_mul_left M (by omega : b / M + 1 ≤ a / M); rw [Nat.mul_add, Nat.mul_one] at hm'; omega
    · rintro (hlt | ⟨he, hm⟩)
      · have hm' := Nat.mul_le_mul_left M hlt; rw [Nat.mul_succ] at hm'; omega
      · rw [he] at ha; omega
  have hlex : ∀ a b, a < q → b < q → (a < b ↔ ∃ d : Fin 48, (fil a d < fil b d ∨ (fil a d = fil b d ∧ res a d < res b d)) ∧
      ∀ j : Fin 48, d.val < j.val → fil a j = fil b j ∧ res a j = res b j) := fun a b ha hb => by
    rw [hq_eq] at ha hb; rw [hMR.2.2.1 a ha b hb]
    have hlt_d : ∀ d, dig a d < dig b d ↔ fil a d < fil b d ∨ (fil a d = fil b d ∧ res a d < res b d) := fun d => by
      rw [hfil, hfil, hres, hres]; exact hdiv_lt (dig a d) (dig b d) (B d.val) (hB_pos d)
    have heq_d : ∀ d, dig a d = dig b d ↔ fil a d = fil b d ∧ res a d = res b d := fun d =>
      ⟨fun h => by rw [hfil, hfil, hres, hres]; exact ⟨congrArg (· / _) h, congrArg (· % _) h⟩, fun ⟨h1, h2⟩ => by rw [hdsplit, hdsplit, h1, h2]⟩
    exact ⟨fun ⟨d, h1, h2⟩ => ⟨d, (hlt_d d).mp h1, fun j hj => (heq_d j).mp (h2 j hj)⟩,
           fun ⟨d, h1, h2⟩ => ⟨d, (hlt_d d).mpr h1, fun j hj => (heq_d j).mpr (h2 j hj)⟩⟩
  let TS : Type := (Fin 16 → ZMod p × ZMod p) × (Fin 16 → ZMod p × ZMod p) × (∀ i, Fin (m i)) × (∀ i, Fin (m i))
  rw [hL₀ v₁ ℓ₁ ℓ₂ e, hL₀ v₂ ℓ₁ ℓ₂ e]
  set Sol1 := Set.ofPred fun xy : ℕ × ℕ => xy.1 ∈ D ∧ xy.2 ∈ D ∧ xy.1 + xy.2 = v₁ + e.val * Q ∧ τ₀ xy.1 = ℓ₁ ∧ τ₀ xy.2 = ℓ₂
  set Sol2 := Set.ofPred fun xy : ℕ × ℕ => xy.1 ∈ D ∧ xy.2 ∈ D ∧ xy.1 + xy.2 = v₂ + e.val * Q ∧ τ₀ xy.1 = ℓ₁ ∧ τ₀ xy.2 = ℓ₂
  have hSol2_fin : Sol2.Finite := Set.Finite.subset ((Set.finite_lt_nat Q).prod (Set.finite_lt_nat Q)) fun xy hxy => ⟨((hD _).mp hxy.1).1, ((hD _).mp hxy.2.1).1⟩
  -- Helper: reconstruct (u_dig, σ_dig) from residues resFP.
  have hrec_u : ∀ a (u_v : Fin 16 → ZMod p × ZMod p) (σ_v : ∀ i, Fin (m i)), (∀ d, res a d = resFP u_v σ_v d) → u_dig a = u_v := fun a u_v σ_v hre => funext fun i => by
    rw [hu_dig]; apply Prod.ext
    · dsimp only; have hr := hrad.2.1 ⟨2 * i.val, by have := i.isLt; omega⟩; have h1 := hre ⟨2 * i.val, by have := i.isLt; omega⟩
      rw [hres, hr.2.2, hr.2.1, hr.1, Nat.mod_mul_right_mod] at h1
      rw [h1, (hresFP_c u_v σ_v i (by have := i.isLt; omega) (by have := i.isLt; omega) (by have := i.isLt; omega)).1]; exact ZMod.natCast_zmod_val _
    · dsimp only; have hr := hrad.2.1 ⟨2 * i.val + 1, by have := i.isLt; omega⟩; have h1 := hre ⟨2 * i.val + 1, by have := i.isLt; omega⟩
      rw [hres, hr.2.2, hr.2.1, hr.1, Nat.mod_mul_right_mod] at h1
      rw [h1, (hresFP_c u_v σ_v i (by have := i.isLt; omega) (by have := i.isLt; omega) (by have := i.isLt; omega)).2.1]; exact ZMod.natCast_zmod_val _
  have hrec_σ : ∀ a (u_v : Fin 16 → ZMod p × ZMod p) (σ_v : ∀ i, Fin (m i)), (∀ d, res a d = resFP u_v σ_v d) → σ_dig a = σ_v := fun a u_v σ_v hre => funext fun i => Fin.ext (by
    have hi := hrad.2.2.1 i; have h1 := hre ⟨32 + i.val, by have := i.isLt; omega⟩
    rw [hres, hi.2.2, hi.2.1, hi.1, ← hσ_dig a i] at h1
    exact h1.trans (hresFP_c u_v σ_v i (by have := i.isLt; omega) (by have := i.isLt; omega) (by have := i.isLt; omega)).2.2)
  have hltq : ∀ a, a % q < mixedRadixPlace R 48 := fun a => by rw [← hq_eq]; exact Nat.mod_lt _ hq_pos
  -- Step 1: Extract (β, path) from any solution xy at v₁.
  have hpair_leaf : ∀ xy : ℕ × ℕ, xy.1 ∈ D ∧ xy.2 ∈ D ∧ xy.1 + xy.2 = v₁ + e.val * Q →
      ∃ β path, ev v₁ (e, β) path 16 = some (U (u_dig (xy.1 % q)), U (u_dig (xy.2 % q)), σ_dig (xy.1 % q), σ_dig (xy.2 % q)) ∧
        (∀ d, dig (xy.1 % q) d + dig (xy.2 % q) d + cinOf β d = dig ((v₁ + e.val * Q) % q) d + cond (β d) 1 0 * R d.val) ∧
        xy.1 / q + xy.2 / q + cond (β (Fin.last 47)) 1 0 = (v₁ + e.val * Q) / q := by
    intro xy hxy; set w := v₁ + e.val * Q; set rx := xy.1 % q; set ry := xy.2 % q; set rwv := w % q; set ct := (rx + ry) / q
    have hct : ct ≤ 1 := Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by have := Nat.mod_lt xy.1 hq_pos; have := Nat.mod_lt xy.2 hq_pos; omega : rx + ry < q * 2))
    have hsm : rx + ry + 0 = rwv + ct * mixedRadixPlace R 48 := by
      rw [← hq_eq, add_zero]
      have hdm : q * ct + rwv = rx + ry := by dsimp only [ct, rwv]; rw [← hxy.2.2, Nat.add_mod]; exact Nat.div_add_mod (rx + ry) q
      rw [Nat.mul_comm] at hdm; linarith
    rcases (hMR.2.2.2 rx (hltq _) ry (hltq _) rwv (hltq _) 0 (Nat.zero_le 1) ct hct).1.mp hsm with ⟨η, hη0, hηl, hηs⟩
    let β : Fin 48 → Bool := fun d => decide (η d.succ = 1)
    have hη_co : ∀ d, η d.succ = cond (β d) 1 0 := fun d => by simp only [β]; rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hηs d).1 with h | h <;> simp [h]
    have hη_ci : ∀ d, η d.castSucc = cinOf β d := fun d => by rw [hcin]; cases d using Fin.cases with | zero => simp [hη0] | succ d' => simp only [Fin.castSucc_succ, Fin.cons_succ]; exact hη_co d'.castSucc
    have hstβ : ∀ d, dig rx d + dig ry d + cinOf β d = dig rwv d + cond (β d) 1 0 * R d.val := fun d => by rw [← hη_ci, ← hη_co]; exact (hηs d).2
    have htop : xy.1 / q + xy.2 / q + cond (β (Fin.last 47)) 1 0 = w / q := by
      rw [← hη_co (Fin.last 47), Fin.succ_last, hηl]
      exact Nat.eq_of_mul_eq_mul_left hq_pos (by have := Nat.div_add_mod xy.1 q; have := Nat.div_add_mod xy.2 q; have := Nat.div_add_mod w q; rw [← hq_eq, add_zero] at hsm; dsimp only [rx, ry, rwv] at hsm; linarith)
    have hu_sum : u_dig rx + u_dig ry = wVecOf v₁ (e, β) := by
      have hc : ∀ r0 : Fin 32, (((rx / (p * f) ^ r0.val) % p : ℕ) : ZMod p) + (((ry / (p * f) ^ r0.val) % p : ℕ) : ZMod p) =
          ((res rwv ⟨r0.val, by have := r0.isLt; omega⟩ : ℕ) : ZMod p) - (cinOf β ⟨r0.val, by have := r0.isLt; omega⟩ : ZMod p) := fun r0 => by
        set d : Fin 48 := ⟨r0.val, by have := r0.isLt; omega⟩; have hr := hrad.2.1 r0
        have hs := hstβ d; dsimp only [dig] at hs; rw [hr.2.2, hr.2.1] at hs
        have hct' := congrArg (Nat.cast (R := ZMod p)) hs
        simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, mul_zero, add_zero] at hct'
        have hmd : ∀ a, (((a / (p * f) ^ r0.val) % (p * f) : ℕ) : ZMod p) = (((a / (p * f) ^ r0.val) % p : ℕ) : ZMod p) := fun a => by rw [← ZMod.natCast_mod, Nat.mod_mul_right_mod, ZMod.natCast_mod]
        rw [hmd, hmd, hmd, ← show res rwv d = (rwv / (p * f) ^ r0.val) % p by rw [hres, hr.2.2, hr.2.1, hr.1, Nat.mod_mul_right_mod]] at hct'
        exact eq_sub_of_add_eq hct'
      funext i; rw [hwV v₁ (e, β) i (by have := i.isLt; omega) (by have := i.isLt; omega)]
      exact Prod.ext (by simp only [Pi.add_apply, Prod.fst_add, hu_dig]; exact hc ⟨2 * i.val, by have := i.isLt; omega⟩)
        (by simp only [Pi.add_apply, Prod.snd_add, hu_dig]; exact hc ⟨2 * i.val + 1, by have := i.isLt; omega⟩)
    have hσ_sum : ∀ i, (((σ_dig rx i).val + (σ_dig ry i).val : ℕ) : ZMod (m i)) = hClsOf v₁ (e, β) i := fun i => by
      set d : Fin 48 := ⟨32 + i.val, by have := i.isLt; omega⟩; have hi := hrad.2.2.1 i
      have hs := hstβ d; dsimp only [dig] at hs; rw [hi.2.2, hi.2.1] at hs
      have hct' := congrArg (Nat.cast (R := ZMod (m i))) hs
      simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, mul_zero, add_zero] at hct'
      have hmd : ∀ a, (((a / ((p * f) ^ 32 * (Finset.univ.filter fun j : Fin 16 => j.val < i.val).prod fun j => m j * f)) % (m i * f) : ℕ) : ZMod (m i)) =
          ((((a / ((p * f) ^ 32 * (Finset.univ.filter fun j : Fin 16 => j.val < i.val).prod fun j => m j * f)) % (m i * f)) % m i : ℕ) : ZMod (m i)) := fun a => by rw [← ZMod.natCast_mod]
      have hrv : res rwv d = ((rwv / ((p * f) ^ 32 * (Finset.univ.filter fun j : Fin 16 => j.val < i.val).prod fun j => m j * f)) % (m i * f)) % m i := by
        rw [hres, hi.2.2, hi.2.1, hi.1]
      rw [hmd rx, hmd ry, hmd rwv, ← hσ_dig rx i, ← hσ_dig ry i, ← hrv] at hct'
      rw [hhC v₁ (e, β) i (by have := i.isLt; omega), Nat.cast_add]; exact eq_sub_of_add_eq hct'
    rcases hev_c v₁ (e, β) (U (u_dig rx), U (u_dig ry), σ_dig rx, σ_dig ry) fun i =>
      ⟨by rw [← Pi.add_apply, ← hU_add, hu_sum], ((hD0 rx).mp ((hD _).mp hxy.1).2).2 i, ((hD0 ry).mp ((hD _).mp hxy.2.1).2).2 i, hσ_sum i⟩ with ⟨path, hpe, _⟩
    exact ⟨β, path, hpe, hstβ, htop⟩
  -- Step 2: Transport every xy ∈ Sol1 to a solution xy2 ∈ Sol2 sharing (β, path).
  have hex_map : ∀ xy ∈ Sol1, ∃ xy2 ∈ Sol2, ∃ β path,
      ev v₁ (e, β) path 16 = some (U (u_dig (xy.1 % q)), U (u_dig (xy.2 % q)), σ_dig (xy.1 % q), σ_dig (xy.2 % q)) ∧
      ev v₂ (e, β) path 16 = some (U (u_dig (xy2.1 % q)), U (u_dig (xy2.2 % q)), σ_dig (xy2.1 % q), σ_dig (xy2.2 % q)) ∧
      ∀ d, dig (xy2.1 % q) d + dig (xy2.2 % q) d + cinOf β d = dig ((v₂ + e.val * Q) % q) d + cond (β d) 1 0 * R d.val := by
    intro xy hxy
    rcases hpair_leaf xy ⟨hxy.1, hxy.2.1, hxy.2.2.1⟩ with ⟨β, path, hev1, hst1, htop1⟩
    rcases hlab (Fin.last 15) (e, β) path _ hev1 with ⟨st2, hev2, _⟩
    have hsnd2 := hev_s v₂ (e, β) path 16 (le_refl 16) st2 hev2
    have hmi : ∀ i, st2.2.2.1 i = σ_dig (xy.1 % q) i ∧ st2.2.2.2 i = σ_dig (xy.2 % q) i ∧
        C i ((st2.1 i - f_tr i st2.1).1 * ZMod.inv p ((t i + (st2.2.2.1 i).val : ℕ) : ZMod p)) =
          C i ((U (u_dig (xy.1 % q)) i - f_tr i (U (u_dig (xy.1 % q)))).1 * ZMod.inv p ((t i + (σ_dig (xy.1 % q) i).val : ℕ) : ZMod p)) ∧
        C i ((st2.2.1 i - f_tr i st2.2.1).1 * ZMod.inv p ((t i + (st2.2.2.2 i).val : ℕ) : ZMod p)) =
          C i ((U (u_dig (xy.2 % q)) i - f_tr i (U (u_dig (xy.2 % q)))).1 * ZMod.inv p ((t i + (σ_dig (xy.2 % q) i).val : ℕ) : ZMod p)) := fun i => by
      rcases (hev_s v₁ (e, β) path 16 (le_refl 16) _ hev1).2 i i.isLt with ⟨st1i, he1i, ha1⟩
      rcases hsnd2.2 i i.isLt with ⟨st2i, he2i, ha2⟩
      rcases hlab i (e, β) path st1i he1i with ⟨st2i', he2i', hs1, hs2, hc1, hc2⟩
      rw [Option.some.inj (he2i'.symm.trans he2i)] at hs1 hs2 hc1 hc2
      have s1 := ha1 i (le_refl _); have s2 := ha2 i (le_refl _)
      rw [s1.1, s1.2.2.1, hf_tr i _ _ (fun j hj => (ha1 j hj.le).1), s2.1, s2.2.2.1, hf_tr i _ _ (fun j hj => (ha2 j hj.le).1)] at hc1
      rw [s1.2.1, s1.2.2.2, hf_tr i _ _ (fun j hj => (ha1 j hj.le).2.1), s2.2.1, s2.2.2.2, hf_tr i _ _ (fun j hj => (ha2 j hj.le).2.1)] at hc2
      exact ⟨s2.2.2.1.symm.trans (hs1.symm.trans s1.2.2.1), s2.2.2.2.symm.trans (hs2.symm.trans s1.2.2.2), hc1.symm, hc2.symm⟩
    set rx2r := resFP (Uinv st2.1) st2.2.2.1; set ry2r := resFP (Uinv st2.2.1) st2.2.2.2
    have hdl : ∀ (r_v : Fin 48 → ℕ) (a : ℕ), (∀ d, r_v d < B d.val) → ∀ d, r_v d + B d.val * fil a d < R d.val := fun r_v a hr d => by
      have hm' := Nat.mul_le_mul_left (B d.val) (hfil_lt a d); rw [Nat.mul_succ] at hm'; rw [hR d.val]; dsimp only [B] at *; have := hr d; omega
    rcases hMR.2.1 (fun d => rx2r d + B d.val * fil (xy.1 % q) d) (hdl rx2r _ (hresFP_lt _ _)) with ⟨rx2, hrx2', hrx2d⟩
    rcases hMR.2.1 (fun d => ry2r d + B d.val * fil (xy.2 % q) d) (hdl ry2r _ (hresFP_lt _ _)) with ⟨ry2, hry2', hry2d⟩
    have hrx2_lt : rx2 < q := by rw [hq_eq]; exact hrx2'
    have hry2_lt : ry2 < q := by rw [hq_eq]; exact hry2'
    have hrx2_r : ∀ d, res rx2 d = rx2r d := fun d => by rw [hres, hrx2d]; dsimp only [B]; rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hresFP_lt _ _ d)]
    have hrx2_f : ∀ d, fil rx2 d = fil (xy.1 % q) d := fun d => by rw [hfil, hrx2d]; dsimp only [B]; rw [Nat.add_mul_div_left _ _ (hB_pos d), Nat.div_eq_of_lt (hresFP_lt _ _ d), zero_add]
    have hry2_r : ∀ d, res ry2 d = ry2r d := fun d => by rw [hres, hry2d]; dsimp only [B]; rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hresFP_lt _ _ d)]
    have hry2_f : ∀ d, fil ry2 d = fil (xy.2 % q) d := fun d => by rw [hfil, hry2d]; dsimp only [B]; rw [Nat.add_mul_div_left _ _ (hB_pos d), Nat.div_eq_of_lt (hresFP_lt _ _ d), zero_add]
    have hu_rx2 := hrec_u rx2 (Uinv st2.1) st2.2.2.1 hrx2_r
    have hu_ry2 := hrec_u ry2 (Uinv st2.2.1) st2.2.2.2 hry2_r
    have hσ_rx2 := hrec_σ rx2 (Uinv st2.1) st2.2.2.1 hrx2_r
    have hσ_ry2 := hrec_σ ry2 (Uinv st2.2.1) st2.2.2.2 hry2_r
    set x2 := xy.1 / q * q + rx2; set y2 := xy.2 / q * q + ry2
    have hx2_d : x2 / q = xy.1 / q := by dsimp only [x2]; rw [Nat.mul_comm, Nat.mul_add_div hq_pos, Nat.div_eq_of_lt hrx2_lt, add_zero]
    have hx2_m : x2 % q = rx2 := by dsimp only [x2]; rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hrx2_lt]
    have hy2_d : y2 / q = xy.2 / q := by dsimp only [y2]; rw [Nat.mul_comm, Nat.mul_add_div hq_pos, Nat.div_eq_of_lt hry2_lt, add_zero]
    have hy2_m : y2 % q = ry2 := by dsimp only [y2]; rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hry2_lt]
    have hld := hleaf (e, β) path _ st2 hev1 hev2
    -- Digit-by-digit carry equation for (rx2, ry2) at v₂ + e * Q.
    have hst2 : ∀ d, dig rx2 d + dig ry2 d + cinOf β d = dig ((v₂ + e.val * Q) % q) d + cond (β d) 1 0 * R d.val := fun d => by
      have hrm2 : (rx2r d + ry2r d + cinOf β d) % B d.val = res ((v₂ + e.val * Q) % q) d := by
        have hu2s : Uinv st2.1 + Uinv st2.2.1 = wVecOf v₂ (e, β) := hU_bij.1 (by rw [hU_add, hUinv_r, hUinv_r]; funext i; exact (hsnd2.1 i i.isLt).1)
        by_cases hd32 : d.val < 32
        · have hB : B d.val = p := (hrad.2.1 ⟨d.val, hd32⟩).1
          set i : Fin 16 := ⟨d.val / 2, by omega⟩; have hui := congrFun hu2s i
          rw [hwV v₂ (e, β) i (by have := i.isLt; omega) (by have := i.isLt; omega)] at hui
          have hzm : ((rx2r d + ry2r d + cinOf β d : ℕ) : ZMod p) = (res ((v₂ + e.val * Q) % q) d : ZMod p) := by
            rw [Nat.cast_add, Nat.cast_add]; rcases Nat.even_or_odd' d.val with ⟨k0, hk0 | hk0⟩
            · have hde : (⟨2 * i.val, by have := i.isLt; omega⟩ : Fin 48) = d := Fin.ext (by dsimp only [i]; omega)
              have hfst := congrArg Prod.fst hui; simp only [Pi.add_apply, Prod.fst_add, hde] at hfst
              have hcx := (hresFP_c (Uinv st2.1) st2.2.2.1 i (by have := i.isLt; omega) (by have := i.isLt; omega) (by have := i.isLt; omega)).1
              have hcy := (hresFP_c (Uinv st2.2.1) st2.2.2.2 i (by have := i.isLt; omega) (by have := i.isLt; omega) (by have := i.isLt; omega)).1
              rw [hde] at hcx hcy; dsimp only [rx2r, ry2r]; rw [hcx, hcy, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, hfst]; ring
            · have hde : (⟨2 * i.val + 1, by have := i.isLt; omega⟩ : Fin 48) = d := Fin.ext (by dsimp only [i]; omega)
              have hsnd := congrArg Prod.snd hui; simp only [Pi.add_apply, Prod.snd_add, hde] at hsnd
              have hcx := (hresFP_c (Uinv st2.1) st2.2.2.1 i (by have := i.isLt; omega) (by have := i.isLt; omega) (by have := i.isLt; omega)).2.1
              have hcy := (hresFP_c (Uinv st2.2.1) st2.2.2.2 i (by have := i.isLt; omega) (by have := i.isLt; omega) (by have := i.isLt; omega)).2.1
              rw [hde] at hcx hcy; dsimp only [rx2r, ry2r]; rw [hcx, hcy, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, hsnd]; ring
          have hv' := congrArg ZMod.val hzm; rw [ZMod.val_natCast, ZMod.val_natCast_of_lt (by rw [← hB]; exact hres_lt _ d)] at hv'; rw [hB]; exact hv'
        · set i : Fin 16 := ⟨d.val - 32, by have := d.isLt; omega⟩; have := hm0 i
          have hde : (⟨32 + i.val, by have := i.isLt; omega⟩ : Fin 48) = d := Fin.ext (by dsimp only [i]; omega)
          have hB : B d.val = m i := by rw [← congrArg Fin.val hde]; exact (hrad.2.2.1 i).1
          have hσ2 := (hsnd2.1 i i.isLt).2.2.2; rw [hhC v₂ (e, β) i (by have := i.isLt; omega), hde] at hσ2
          have hcx := (hresFP_c (Uinv st2.1) st2.2.2.1 i (by have := i.isLt; omega) (by have := i.isLt; omega) (by have := i.isLt; omega)).2.2
          have hcy := (hresFP_c (Uinv st2.2.1) st2.2.2.2 i (by have := i.isLt; omega) (by have := i.isLt; omega) (by have := i.isLt; omega)).2.2
          rw [hde] at hcx hcy
          have hzm : ((rx2r d + ry2r d + cinOf β d : ℕ) : ZMod (m i)) = (res ((v₂ + e.val * Q) % q) d : ZMod (m i)) := by
            dsimp only [rx2r, ry2r]; rw [hcx, hcy, Nat.cast_add, hσ2]; ring
          have hv' := congrArg ZMod.val hzm; rw [ZMod.val_natCast, ZMod.val_natCast_of_lt (by rw [← hB]; exact hres_lt _ d)] at hv'; rw [hB]; exact hv'
      have hs1 := hst1 d; rw [hdsplit (xy.1 % q) d, hdsplit (xy.2 % q) d, hdsplit ((v₁ + e.val * Q) % q) d] at hs1
      have hdm1 := Nat.div_add_mod (res (xy.1 % q) d + res (xy.2 % q) d + cinOf β d) (B d.val)
      have hdm2 := Nat.div_add_mod (rx2r d + ry2r d + cinOf β d) (B d.val)
      have hrem1 : (res (xy.1 % q) d + res (xy.2 % q) d + cinOf β d) % B d.val = res ((v₁ + e.val * Q) % q) d := by
        have hl : (res (xy.1 % q) d + B d.val * fil (xy.1 % q) d + (res (xy.2 % q) d + B d.val * fil (xy.2 % q) d) + cinOf β d) % B d.val =
            (res (xy.1 % q) d + res (xy.2 % q) d + cinOf β d) % B d.val := by
          rw [show res (xy.1 % q) d + B d.val * fil (xy.1 % q) d + (res (xy.2 % q) d + B d.val * fil (xy.2 % q) d) + cinOf β d =
            (res (xy.1 % q) d + res (xy.2 % q) d + cinOf β d) + B d.val * (fil (xy.1 % q) d + fil (xy.2 % q) d) by ring, Nat.add_mul_mod_self_left]
        have hr : (res ((v₁ + e.val * Q) % q) d + B d.val * fil ((v₁ + e.val * Q) % q) d + cond (β d) 1 0 * R d.val) % B d.val = res ((v₁ + e.val * Q) % q) d := by
          rw [hR d.val, show res ((v₁ + e.val * Q) % q) d + B d.val * fil ((v₁ + e.val * Q) % q) d + cond (β d) 1 0 * ((block48BasePred p m d.val + 1) * f) =
            res ((v₁ + e.val * Q) % q) d + B d.val * (fil ((v₁ + e.val * Q) % q) d + cond (β d) 1 0 * f) by dsimp only [B]; ring,
            Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hres_lt _ d)]
        rw [← hl, congrArg (· % B d.val) hs1, hr]
      rw [hrem1] at hdm1
      have hfe1 : fil (xy.1 % q) d + fil (xy.2 % q) d + (res (xy.1 % q) d + res (xy.2 % q) d + cinOf β d) / B d.val = fil ((v₁ + e.val * Q) % q) d + cond (β d) 1 0 * f :=
        Nat.eq_of_mul_eq_mul_left (hB_pos d) (by rw [hR d.val] at hs1; dsimp only [B] at *; linarith)
      have hΔ : (res (xy.1 % q) d + res (xy.2 % q) d + cinOf β d) / B d.val = (rx2r d + ry2r d + cinOf β d) / B d.val := by
        have h := (hld d).1; rw [hUinv_l, hUinv_l, hresFP_eq, hresFP_eq] at h; exact h
      rw [hdsplit rx2 d, hdsplit ry2 d, hdsplit ((v₂ + e.val * Q) % q) d, hrx2_r, hrx2_f, hry2_r, hry2_f, hR d.val]
      rw [hrm2] at hdm2; rw [hΔ, (hhead e).2 d] at hfe1
      have hfe2 : B d.val * (fil (xy.1 % q) d + fil (xy.2 % q) d + (rx2r d + ry2r d + cinOf β d) / B d.val) =
          B d.val * (fil ((v₂ + e.val * Q) % q) d + cond (β d) 1 0 * f) := congrArg (B d.val * ·) hfe1
      dsimp only [B] at hdm2 hfe2 ⊢; linarith
    have hsum2 : x2 + y2 = v₂ + e.val * Q := by
      let η2 : Fin 49 → ℕ := fun j => cond ((Fin.cons false β : Fin 49 → Bool) j) 1 0
      have hm2 := (hMR.2.2.2 rx2 hrx2' ry2 hry2' ((v₂ + e.val * Q) % q) (hltq _) 0 (Nat.zero_le 1) (cond (β (Fin.last 47)) 1 0) (by cases β (Fin.last 47) <;> simp)).1.mpr
        ⟨η2, by simp [η2], by dsimp only [η2]; rw [← Fin.succ_last, Fin.cons_succ], fun d =>
          ⟨by dsimp only [η2]; rw [Fin.cons_succ]; cases β d <;> simp, by dsimp only [η2]; rw [← hcin β d, Fin.cons_succ]; exact hst2 d⟩⟩
      rw [← hq_eq, add_zero] at hm2
      have := Nat.div_add_mod (v₂ + e.val * Q) q; have ht2 := htop1.trans (hhead e).1
      dsimp only [x2, y2]; linarith [congrArg (· * q) ht2]
    -- Threshold comparisons via hlex.
    have hlt_th : ∀ a1 a2 T, a1 / q = a2 / q → (∀ d, fil (a1 % q) d = fil (a2 % q) d) →
        (∀ d, (res (a1 % q) d < res (T % q) d ↔ res (a2 % q) d < res (T % q) d) ∧ (res (a1 % q) d = res (T % q) d ↔ res (a2 % q) d = res (T % q) d)) →
        (a1 < T ↔ a2 < T) := fun a1 a2 T hqe hfe hce => by
      rw [hdiv_lt a1 T q hq_pos, hdiv_lt a2 T q hq_pos, hqe, hlex _ _ (Nat.mod_lt _ hq_pos) (Nat.mod_lt _ hq_pos), hlex _ _ (Nat.mod_lt _ hq_pos) (Nat.mod_lt _ hq_pos)]
      have hr : (∃ d, (fil (a1 % q) d < fil (T % q) d ∨ fil (a1 % q) d = fil (T % q) d ∧ res (a1 % q) d < res (T % q) d) ∧ ∀ j, d.val < j.val → fil (a1 % q) j = fil (T % q) j ∧ res (a1 % q) j = res (T % q) j) ↔
          (∃ d, (fil (a2 % q) d < fil (T % q) d ∨ fil (a2 % q) d = fil (T % q) d ∧ res (a2 % q) d < res (T % q) d) ∧ ∀ j, d.val < j.val → fil (a2 % q) j = fil (T % q) j ∧ res (a2 % q) j = res (T % q) j) :=
        ⟨fun ⟨d, h1, h2⟩ => ⟨d, h1.imp (fun h => by rwa [← hfe d]) (fun ⟨a, b⟩ => ⟨(hfe d).symm.trans a, (hce d).1.mp b⟩), fun j hj => ⟨(hfe j).symm.trans (h2 j hj).1, (hce j).2.mp (h2 j hj).2⟩⟩,
         fun ⟨d, h1, h2⟩ => ⟨d, h1.imp (fun h => by rwa [hfe d]) (fun ⟨a, b⟩ => ⟨(hfe d).trans a, (hce d).1.mpr b⟩), fun j hj => ⟨(hfe j).trans (h2 j hj).1, (hce j).2.mpr (h2 j hj).2⟩⟩⟩
      rw [hr]
    have hx2_Q : x2 < Q := (hlt_th xy.1 x2 Q hx2_d.symm (fun d => by rw [hx2_m, hrx2_f]) fun d => by
      have hl := hld d; dsimp only at hl; rw [hUinv_l, hUinv_l, hresFP_eq, hresFP_eq] at hl; rw [hx2_m, hrx2_r]; exact ⟨hl.2.1, hl.2.2.1⟩).mp ((hD _).mp hxy.1).1
    have hy2_Q : y2 < Q := (hlt_th xy.2 y2 Q hy2_d.symm (fun d => by rw [hy2_m, hry2_f]) fun d => by
      have hl := hld d; dsimp only at hl; rw [hUinv_l, hUinv_l, hresFP_eq, hresFP_eq] at hl; rw [hy2_m, hry2_r]; exact ⟨hl.2.2.2.1, hl.2.2.2.2.1⟩).mp ((hD _).mp hxy.2.1).1
    have hhx : decide (Q ≤ 2 * x2) = decide (Q ≤ 2 * xy.1) := by
      have hlt_iff := hlt_th xy.1 x2 ((Q + 1) / 2) hx2_d.symm (fun d => by rw [hx2_m, hrx2_f]) fun d => by
        have hl := hld d; dsimp only at hl; rw [hUinv_l, hUinv_l, hresFP_eq, hresFP_eq] at hl; rw [hx2_m, hrx2_r]; exact ⟨hl.2.2.2.2.2.1, hl.2.2.2.2.2.2.1⟩
      simp [show Q ≤ 2 * x2 ↔ Q ≤ 2 * xy.1 by omega]
    have hhy : decide (Q ≤ 2 * y2) = decide (Q ≤ 2 * xy.2) := by
      have hlt_iff := hlt_th xy.2 y2 ((Q + 1) / 2) hy2_d.symm (fun d => by rw [hy2_m, hry2_f]) fun d => by
        have hl := hld d; dsimp only at hl; rw [hUinv_l, hUinv_l, hresFP_eq, hresFP_eq] at hl; rw [hy2_m, hry2_r]; exact ⟨hl.2.2.2.2.2.2.2.1, hl.2.2.2.2.2.2.2.2⟩
      simp [show Q ≤ 2 * y2 ↔ Q ≤ 2 * xy.2 by omega]
    have hx2_D : x2 ∈ D := (hD x2).mpr ⟨hx2_Q, (hD0 _).mpr ⟨by rw [hx2_m]; exact hrx2_lt, fun i => by rw [hx2_m, hu_rx2, hUinv_r, hσ_rx2]; exact (hsnd2.1 i i.isLt).2.1⟩⟩
    have hy2_D : y2 ∈ D := (hD y2).mpr ⟨hy2_Q, (hD0 _).mpr ⟨by rw [hy2_m]; exact hry2_lt, fun i => by rw [hy2_m, hu_ry2, hUinv_r, hσ_ry2]; exact (hsnd2.1 i i.isLt).2.2.1⟩⟩
    have hτx : τ₀ x2 = ℓ₁ := by
      rw [← hxy.2.2.2.1]; refine (hτ_iff x2 hx2_Q xy.1 ((hD _).mp hxy.1).1).mpr ⟨hx2_d, hhx, fun r0 => ?_, fun i => ?_, fun i => by rw [hx2_m, hσ_rx2]; exact (hmi i).1, fun i => by rw [hx2_m, hu_rx2, hUinv_r, hσ_rx2]; exact (hmi i).2.2.1⟩
      · have hr := hrad.2.1 r0; have hf' := hrx2_f ⟨r0.val, by have := r0.isLt; omega⟩; rw [hx2_m, hj_vec, hj_vec]; rw [hfil, hfil, hr.2.2, hr.2.1, hr.1] at hf'; exact hf'
      · have hi := hrad.2.2.1 i; have hf' := hrx2_f ⟨32 + i.val, by have := i.isLt; omega⟩; rw [hx2_m, hj_cls, hj_cls]; rw [hfil, hfil, hi.2.2, hi.2.1, hi.1] at hf'; exact hf'
    have hτy : τ₀ y2 = ℓ₂ := by
      rw [← hxy.2.2.2.2]; refine (hτ_iff y2 hy2_Q xy.2 ((hD _).mp hxy.2.1).1).mpr ⟨hy2_d, hhy, fun r0 => ?_, fun i => ?_, fun i => by rw [hy2_m, hσ_ry2]; exact (hmi i).2.1, fun i => by rw [hy2_m, hu_ry2, hUinv_r, hσ_ry2]; exact (hmi i).2.2.2⟩
      · have hr := hrad.2.1 r0; have hf' := hry2_f ⟨r0.val, by have := r0.isLt; omega⟩; rw [hy2_m, hj_vec, hj_vec]; rw [hfil, hfil, hr.2.2, hr.2.1, hr.1] at hf'; exact hf'
      · have hi := hrad.2.2.1 i; have hf' := hry2_f ⟨32 + i.val, by have := i.isLt; omega⟩; rw [hy2_m, hj_cls, hj_cls]; rw [hfil, hfil, hi.2.2, hi.2.1, hi.1] at hf'; exact hf'
    exact ⟨(x2, y2), ⟨hx2_D, hy2_D, hsum2, hτx, hτy⟩, β, path, hev1, by rw [hx2_m, hy2_m, hu_rx2, hu_ry2, hUinv_r, hUinv_r, hσ_rx2, hσ_ry2]; exact hev2, fun d => by rw [hx2_m, hy2_m]; exact hst2 d⟩
  -- Step 3: Injectivity via carry uniqueness and evalTree path uniqueness at v₂.
  refine Set.ncard_le_ncard_of_injOn (fun xy => if h : xy ∈ Sol1 then Classical.choose (hex_map xy h) else (0, 0))
    (fun xy hxy => by simp only [hxy, dite_true]; exact (Classical.choose_spec (hex_map xy hxy)).1) ?_ hSol2_fin
  intro xy1 h1 xy2 h2 heq; simp only [h1, h2, dite_true] at heq
  rcases (Classical.choose_spec (hex_map xy1 h1)).2 with ⟨β1, path1, hev1_1, hev2_1, hst2_1⟩
  rcases (Classical.choose_spec (hex_map xy2 h2)).2 with ⟨β2, path2, hev1_2, hev2_2, hst2_2⟩
  rw [← heq] at hev2_2 hst2_2; set z2 := Classical.choose (hex_map xy1 h1)
  have hβ_eq : β1 = β2 := by
    let η1 : Fin 49 → ℕ := fun j => cond ((Fin.cons false β1 : Fin 49 → Bool) j) 1 0
    let η2 : Fin 49 → ℕ := fun j => cond ((Fin.cons false β2 : Fin 49 → Bool) j) 1 0
    have hη := (hMR.2.2.2 (z2.1 % q) (hltq _) (z2.2 % q) (hltq _) ((v₂ + e.val * Q) % q) (hltq _) 0 (Nat.zero_le 1) 0 (Nat.zero_le 1)).2 η1 η2
      (by simp [η1]) (fun d => ⟨by dsimp only [η1]; rw [Fin.cons_succ]; cases β1 d <;> simp, by dsimp only [η1]; rw [← hcin β1 d, Fin.cons_succ]; exact hst2_1 d⟩)
      (by simp [η2]) (fun d => ⟨by dsimp only [η2]; rw [Fin.cons_succ]; cases β2 d <;> simp, by dsimp only [η2]; rw [← hcin β2 d, Fin.cons_succ]; exact hst2_2 d⟩)
    funext d; have hd := congrFun hη d.succ; simp only [η1, η2, Fin.cons_succ] at hd
    cases h1b : β1 d <;> cases h2b : β2 d <;> (simp only [h1b, h2b, Bool.cond_true, Bool.cond_false] at hd; first | rfl | omega)
  subst hβ_eq
  rcases hev_c v₂ (e, β1) _ (fun i => (hev_s v₂ (e, β1) path1 16 (le_refl 16) _ hev2_1).1 i i.isLt) with ⟨_, _, hpu⟩
  have hpeq : path1 = path2 := (hpu _ hev2_1).trans (hpu _ hev2_2).symm; subst hpeq
  have hst1 := Option.some.inj (hev1_1.symm.trans hev1_2)
  have hu1 := hU_bij.1 (congrArg Prod.fst hst1); have hσ1 : σ_dig (xy1.1 % q) = σ_dig (xy2.1 % q) := congrArg (fun a => a.2.2.1) hst1
  have hfib1 := (hτ_iff xy1.1 ((hD _).mp h1.1).1 xy2.1 ((hD _).mp h2.1).1).mp (h1.2.2.2.1.trans h2.2.2.2.1.symm)
  have hrx : xy1.1 % q = xy2.1 % q := hMR.1 _ (hltq _) _ (hltq _) fun d => by
    change dig (xy1.1 % q) d = dig (xy2.1 % q) d
    rw [hdsplit, hdsplit, show res (xy1.1 % q) d = res (xy2.1 % q) d by rw [← hresFP_eq, ← hresFP_eq, hu1, hσ1]]
    congr 2; by_cases hd32 : d.val < 32
    · have hr := hrad.2.1 ⟨d.val, hd32⟩; rw [hfil, hfil, hr.2.2, hr.2.1, hr.1, ← hj_vec, ← hj_vec]; exact hfib1.2.2.1 ⟨d.val, hd32⟩
    · set i : Fin 16 := ⟨d.val - 32, by have := d.isLt; omega⟩; have hi := hrad.2.2.1 i
      rw [hfil, hfil, show d.val = 32 + i.val by dsimp only [i]; omega, hi.2.2, hi.2.1, hi.1, ← hj_cls, ← hj_cls]; exact hfib1.2.2.2.1 i
  have hx : xy1.1 = xy2.1 := by have ha := Nat.div_add_mod xy1.1 q; rw [hfib1.1, hrx] at ha; linarith [Nat.div_add_mod xy2.1 q]
  exact Prod.ext hx (by have := h1.2.2.1; have := h2.2.2.1; rw [hx] at *; omega)

/-- On the 48-digit class-buffered periodic lift D of modulus Q (with Q / q ≤ K_max), encodes each
target v < Q into a depth-16 fixed-fanout labeled tree signature with ternary threshold comparisons
against Q % q and ⌈Q / 2⌉ % q, proving that equal signatures force identical carry-split label-list
functions L₀ v and bounding #{L₀ v : v < Q} by the exact product signature cardinality. -/
theorem block48_labeledTree_list_count :
    ∀ (p : ℕ), Nat.Prime p → ∀ (m : Fin 16 → ℕ), (∀ (i : Fin 16), 2 ≤ m i) → ∀ (t : Fin 16 → ℕ),
      ∀ (f : ℕ), 2 ≤ f → ∀ (K_max : ℕ), ∀ (q : ℕ), q = (p * f) ^ (32 : ℕ) * Finset.prod
      (Finset.univ : Finset (Fin 16)) (fun (i : Fin 16) => m i * f) → ∀ (Q : ℕ), 1 ≤ Q → Q / q ≤ K_max →
      ∀ (U : (Fin 16 → Prod (ZMod p) (ZMod p)) → (Fin 16 →
      Prod (ZMod p) (ZMod p))), Function.Bijective U → (∀ (v₁ : Fin 16 → Prod (ZMod p) (ZMod p)),
      ∀ (v₂ : Fin 16 → Prod (ZMod p) (ZMod p)), U (v₁ + v₂) = U v₁ + U v₂) → ∀ (f_tr : Fin 16 →
      (Fin 16 → Prod (ZMod p) (ZMod p)) → Prod (ZMod p) (ZMod p)), (∀ (i : Fin 16), ∀ (x : Fin 16 →
      Prod (ZMod p) (ZMod p)), ∀ (y : Fin 16 → Prod (ZMod p) (ZMod p)), (∀ (j : Fin 16),
      Fin.val j < Fin.val i → x j = y j) → f_tr i x = f_tr i y) → ∀ (u_dig : ℕ → Fin 16 →
      Prod (ZMod p) (ZMod p)), (∀ (a : ℕ), ∀ (i : Fin 16), u_dig a i =
      Prod.mk (((a / (p * f) ^ (2 * Fin.val i)) % p : ℕ) : ZMod p) (((a / (p * f) ^
      (2 * Fin.val i + 1)) % p : ℕ) : ZMod p)) → ∀ (j_vec : ℕ → Fin 32 → ℕ), (∀ (a : ℕ),
      ∀ (r : Fin 32), j_vec a r = ((a / (p * f) ^ (Fin.val r)) % (p * f)) / p) → ∀ (σ_dig : ℕ →
      ∀ (i : Fin 16), Fin (m i)), (∀ (a : ℕ), ∀ (i : Fin 16), Fin.val (σ_dig a i) =
      ((a / ((p * f) ^ (32 : ℕ) * Finset.prod (Finset.filter (fun (j : Fin 16) =>
      Fin.val j < Fin.val i) (Finset.univ : Finset (Fin 16))) (fun (j : Fin 16) =>
      m j * f))) % (m i * f)) % m i) → ∀ (j_cls : ℕ → Fin 16 → ℕ), (∀ (a : ℕ),
      ∀ (i : Fin 16), j_cls a i = ((a / ((p * f) ^ (32 : ℕ) * Finset.prod (Finset.filter (fun
      (j : Fin 16) => Fin.val j < Fin.val i) (Finset.univ : Finset (Fin 16))) (fun (j : Fin 16) =>
      m j * f))) % (m i * f)) / m i) → ∀ (z : ∀ (i : Fin 16), Fin (m i) → Fin (m i) → ZMod p),
      ∀ (M : Fin 16 → ℕ), (∀ (i : Fin 16), 1 ≤ M i) → ∀ (C : ∀ (i : Fin 16), ZMod p →
      Fin (M i)), (∀ (i : Fin 16), ∀ (a : ZMod p), ∀ (b₀ : ZMod p),
      ∀ (h : ZMod (m i)), Finset.sum (Finset.filter (fun (st : Prod (Fin (m i)) (Fin (m i))) =>
      ((Fin.val (Prod.fst st) + Fin.val (Prod.snd st) : ℕ) : ZMod (m i)) =
      h) (Finset.univ : Finset (Prod (Fin (m i)) (Fin (m i))))) (fun (st : Prod (Fin (m i)) (Fin
      (m i))) => Set.ncard (Set.ofPred (fun (r : Prod (Prod (ZMod p) (ZMod p)) (Prod (ZMod p)
      (ZMod p))) => Prod.fst r ∈ patchedClass (m i) p ((t i : ℕ) : ZMod p) (z i) (Prod.fst st) ∧
      Prod.snd r ∈ patchedClass (m i) p ((t i : ℕ) : ZMod p) (z i) (Prod.snd st) ∧
      Prod.fst r + Prod.snd r = Prod.mk a b₀))) ≤ 2 * m i) → ∀ (D0 : Set ℕ), (∀ (a : ℕ), a ∈ D0 ↔
      a < q ∧ ∀ (i : Fin 16), (U (u_dig a)) i - f_tr i (U (u_dig a)) ∈ patchedClass (m i) p
      ((t i : ℕ) : ZMod p) (z i) (σ_dig a i)) → ∀ (D : Set ℕ), (∀ (x : ℕ), x ∈ D ↔ x < Q ∧ x % q ∈ D0) →
      ∀ (T₀ : ℕ), ∀ (τ₀ : ℕ → Fin T₀), (∀ (x : ℕ), x < Q → ∀ (y : ℕ), y < Q → (τ₀ x = τ₀ y ↔
      x / q = y / q ∧ decide (Q ≤ 2 * x) = decide (Q ≤ 2 * y) ∧
      (∀ (r : Fin 32), j_vec (x % q) r = j_vec (y % q) r) ∧
      (∀ (i : Fin 16), j_cls (x % q) i = j_cls (y % q) i) ∧
      (∀ (i : Fin 16), σ_dig (x % q) i = σ_dig (y % q) i) ∧
      (∀ (i : Fin 16), C i (Prod.fst ((U (u_dig (x % q))) i - f_tr i (U (u_dig (x % q)))) * ZMod.inv p
      ((t i + Fin.val (σ_dig (x % q) i) : ℕ) : ZMod p)) =
      C i (Prod.fst ((U (u_dig (y % q))) i - f_tr i (U (u_dig (y % q)))) * ZMod.inv p ((t i + Fin.val
      (σ_dig (y % q) i) : ℕ) : ZMod p))))) → ∀ (L₀ : ℕ → Fin T₀ → Fin T₀ → Fin 2 → ℕ), (∀ (v : ℕ),
      ∀ (ℓ₁ : Fin T₀), ∀ (ℓ₂ : Fin T₀), ∀ (e : Fin 2), L₀ v ℓ₁ ℓ₂ e =
      Set.ncard (Set.ofPred (fun (xy : Prod ℕ ℕ) => Prod.fst xy ∈ D ∧ Prod.snd xy ∈ D ∧
      Prod.fst xy + Prod.snd xy = v + Fin.val e * Q ∧ τ₀ (Prod.fst xy) = ℓ₁ ∧ τ₀ (Prod.snd xy) = ℓ₂))) →
      ∀ (N_nd : Fin 16 → ℕ), (∀ (i : Fin 16), N_nd i = (2 : ℕ) ^ (50 : ℕ) * Finset.prod (Finset.filter
      (fun (j : Fin 16) => Fin.val j ≤ Fin.val i) (Finset.univ : Finset (Fin 16))) (fun (j : Fin 16) =>
      (2 : ℕ) * m j)) → Set.ncard (Set.ofPred (fun (g : Fin T₀ → Fin T₀ → Fin 2 →
      ℕ) => ∃ (v : ℕ), v < Q ∧ g = L₀ v)) ≤ (2 * K_max + 2) ^ (2 : ℕ) * f ^ (96 : ℕ) * ((2 : ℕ) ^
      (48 : ℕ) * (3 : ℕ) ^ (192 : ℕ)) ^ (N_nd (Fin.last 15) / 2) * Finset.prod (Finset.univ : Finset
      (Fin 16)) (fun (i : Fin 16) => (2 * (m i) ^ (2 : ℕ)) ^ (N_nd i / 2) * (M i) ^ (N_nd i)) := by
  intro p hp m hm t f hf K_max q hq Q hQ hQ_div U hU_bij hU_add f_tr hf_tr u_dig hu_dig j_vec hj_vec σ_dig hσ_dig j_cls hj_cls z M hM_ge C hfan D0 hD0 D hD T₀ τ₀ hτ_iff L₀ hL₀ N_nd hN_nd
  have : NeZero p := ⟨hp.ne_zero⟩; have : ∀ i, NeZero (m i) := fun i => ⟨by have := hm i; omega⟩
  classical
  set B : ℕ → ℕ := fun d => block48BasePred p m d + 1; set R : ℕ → ℕ := fun d => B d * f
  have hrad := block48_radix_identities p hp.two_le m hm f hf R (fun _ => rfl)
  have hq_eq : q = mixedRadixPlace R 48 := hq.trans hrad.2.2.2.symm
  have hq_pos : 0 < q := by rw [hq_eq]; exact Finset.prod_pos fun d hd => Nat.lt_of_lt_of_le (by norm_num) (hrad.1 d (Finset.mem_range.mp hd)).2
  have hB_pos : ∀ d : Fin 48, 0 < B d.val := fun d => by have := (hrad.1 d.val d.isLt).1; dsimp only [B]; omega
  let res (a : ℕ) (d : Fin 48) : ℕ := ((a / mixedRadixPlace R d.val) % R d.val) % B d.val
  let fil (a : ℕ) (d : Fin 48) : ℕ := ((a / mixedRadixPlace R d.val) % R d.val) / B d.val
  have hfil_lt : ∀ a d, fil a d < f := fun a d => Nat.div_lt_of_lt_mul (Nat.mod_lt _ (by have := (hrad.1 d.val d.isLt).2; omega))
  let cinOf (β : Fin 48 → Bool) (d : Fin 48) : ℕ := cond ((Fin.cons false β : Fin 49 → Bool) d.castSucc) 1 0
  let resFP (u_v : Fin 16 → ZMod p × ZMod p) (σ_v : ∀ i, Fin (m i)) (d : Fin 48) : ℕ :=
    if h32 : d.val < 32 then if d.val % 2 = 0 then (u_v ⟨d.val / 2, by omega⟩).1.val else (u_v ⟨d.val / 2, by omega⟩).2.val
    else (σ_v ⟨d.val - 32, by have := d.isLt; omega⟩).val
  have hresFP_lt : ∀ u_v σ_v d, resFP u_v σ_v d < B d.val := fun u_v σ_v d => by
    dsimp only [resFP]; split_ifs with h32 _
    · rw [show B d.val = p from (hrad.2.1 ⟨d.val, h32⟩).1]; exact ZMod.val_lt _
    · rw [show B d.val = p from (hrad.2.1 ⟨d.val, h32⟩).1]; exact ZMod.val_lt _
    · set i : Fin 16 := ⟨d.val - 32, by have := d.isLt; omega⟩
      rw [show B d.val = m i by rw [show d.val = 32 + i.val by dsimp only [i]; omega]; exact (hrad.2.2.1 i).1]; exact (σ_v i).isLt
  have hresFP_eq : ∀ a d, resFP (u_dig a) (σ_dig a) d = res a d := fun a d => by
    dsimp only [resFP, res]; split_ifs with h32 hev
    · have hr := hrad.2.1 ⟨d.val, h32⟩; set i : Fin 16 := ⟨d.val / 2, by omega⟩
      dsimp only [B]; rw [hu_dig, show 2 * i.val = d.val by dsimp only [i]; omega, hr.2.2, hr.2.1, hr.1, Nat.mod_mul_right_mod]; exact ZMod.val_natCast_of_lt (Nat.mod_lt _ hp.pos)
    · have hr := hrad.2.1 ⟨d.val, h32⟩; set i : Fin 16 := ⟨d.val / 2, by omega⟩
      dsimp only [B]; rw [hu_dig, show 2 * i.val + 1 = d.val by dsimp only [i]; omega, hr.2.2, hr.2.1, hr.1, Nat.mod_mul_right_mod]; exact ZMod.val_natCast_of_lt (Nat.mod_lt _ hp.pos)
    · set i : Fin 16 := ⟨d.val - 32, by have := d.isLt; omega⟩; have hi := hrad.2.2.1 i
      dsimp only [B]; rw [hσ_dig, show d.val = 32 + i.val by dsimp only [i]; omega, hi.2.2, hi.2.1, hi.1]
  have hresFP_c : ∀ u_v σ_v (i : Fin 16) (h0 : 2 * i.val < 48) (h1 : 2 * i.val + 1 < 48) (h2 : 32 + i.val < 48),
      resFP u_v σ_v ⟨2 * i.val, h0⟩ = (u_v i).1.val ∧ resFP u_v σ_v ⟨2 * i.val + 1, h1⟩ = (u_v i).2.val ∧ resFP u_v σ_v ⟨32 + i.val, h2⟩ = (σ_v i).val := fun u_v σ_v i h0 h1 h2 => by
    have hsc : ∀ i1 i2 : Fin 16, i1 = i2 → (σ_v i1).val = (σ_v i2).val := by rintro _ _ rfl; rfl
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [resFP]; simp only [show 2 * i.val < 32 by have := i.isLt; omega, dite_true, show (2 * i.val) % 2 = 0 by omega, ite_true, show (⟨(2 * i.val) / 2, by omega⟩ : Fin 16) = i from Fin.ext (by dsimp only; omega)]
    · dsimp only [resFP]; simp only [show 2 * i.val + 1 < 32 by have := i.isLt; omega, dite_true, show ¬ (2 * i.val + 1) % 2 = 0 by omega, ite_false, show (⟨(2 * i.val + 1) / 2, by omega⟩ : Fin 16) = i from Fin.ext (by dsimp only; omega)]
    · dsimp only [resFP]; simp only [show ¬ 32 + i.val < 32 by omega, dite_false]; exact hsc _ i (Fin.ext (by dsimp only; omega))
  let wVecOf (v : ℕ) (γ : Fin 2 × (Fin 48 → Bool)) (i : Fin 16) : ZMod p × ZMod p :=
    ((res ((v + γ.1.val * Q) % q) ⟨2 * i.val, by have := i.isLt; omega⟩ : ZMod p) - (cinOf γ.2 ⟨2 * i.val, by have := i.isLt; omega⟩ : ZMod p),
     (res ((v + γ.1.val * Q) % q) ⟨2 * i.val + 1, by have := i.isLt; omega⟩ : ZMod p) - (cinOf γ.2 ⟨2 * i.val + 1, by have := i.isLt; omega⟩ : ZMod p))
  let hClsOf (v : ℕ) (γ : Fin 2 × (Fin 48 → Bool)) (i : Fin 16) : ZMod (m i) :=
    (res ((v + γ.1.val * Q) % q) ⟨32 + i.val, by have := i.isLt; omega⟩ : ZMod (m i)) - (cinOf γ.2 ⟨32 + i.val, by have := i.isLt; omega⟩ : ZMod (m i))
  rcases block48_treeEval_exists p hp m hm t f_tr hf_tr z hfan (fun v γ => U (wVecOf v γ)) hClsOf with ⟨ev, hev_l, hev_s, hev_c⟩
  let Uinv := Function.surjInv hU_bij.2
  -- Define slots, signature type SigType, and compute Fintype.card SigType.
  let Slot (i : Fin 16) : Type := (Fin 2 × (Fin 48 → Bool)) × (∀ j : {j : Fin 16 // j.val ≤ i.val}, Fin (2 * m j.val))
  let LeafSlot := Slot (Fin.last 15)
  let _ : ∀ i, Fintype (Slot i) := fun i => inferInstanceAs (Fintype ((Fin 2 × (Fin 48 → Bool)) × (∀ j : {j : Fin 16 // j.val ≤ i.val}, Fin (2 * m j.val))))
  let _ : Fintype LeafSlot := inferInstanceAs (Fintype (Slot (Fin.last 15)))
  have hSlot_card : ∀ i, Fintype.card (Slot i) = N_nd i / 2 ∧ 2 * Fintype.card (Slot i) = N_nd i := fun i => by
    have hc : Fintype.card (Slot i) = 2 ^ 49 * (Finset.univ.filter fun j : Fin 16 => j.val ≤ i.val).prod fun j => 2 * m j := by
      dsimp only [Slot]; rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_pi, Fintype.card_pi]
      simp only [Fintype.card_bool, Fintype.card_fin, Finset.prod_const, Finset.card_univ]
      have hp' : (Finset.univ : Finset {j : Fin 16 // j.val ≤ i.val}).prod (fun j => 2 * m j.val) = (Finset.univ.filter fun j : Fin 16 => j.val ≤ i.val).prod fun j => 2 * m j := by
        rw [← Finset.prod_coe_sort (Finset.univ.filter fun j : Fin 16 => j.val ≤ i.val)]
        exact Finset.prod_nbij (fun j : {j : Fin 16 // j.val ≤ i.val} => (⟨j.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.property⟩⟩ : {j // j ∈ Finset.univ.filter fun j : Fin 16 => j.val ≤ i.val}))
          (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Subtype.ext (congrArg (·.val) h))
          (fun b _ => ⟨⟨b.val, (Finset.mem_filter.mp b.property).2⟩, Finset.mem_univ _, Subtype.ext rfl⟩) (fun _ _ => rfl)
      rw [hp']; ring
    have h2 : 2 * Fintype.card (Slot i) = N_nd i := by rw [hc, hN_nd i]; ring
    exact ⟨by omega, h2⟩
  let extP (i : Fin 16) (nu : Slot i) (j : Fin 16) : Fin (2 * m j) := if hj : j.val ≤ i.val then nu.2 ⟨j, hj⟩ else ⟨0, by have := hm j; omega⟩
  let cmp3 (a b : ℕ) : Fin 3 := if a < b then ⟨0, by omega⟩ else if a = b then ⟨1, by omega⟩ else ⟨2, by omega⟩
  have hcmp3 : ∀ a b c, cmp3 a c = cmp3 b c → (a < c ↔ b < c) ∧ (a = c ↔ b = c) := fun a b c h => by
    dsimp only [cmp3] at h; split_ifs at h
    all_goals first
      | exact ⟨⟨fun _ => ‹_›, fun _ => ‹_›⟩, ⟨fun _ => by omega, fun _ => by omega⟩⟩
      | exact ⟨⟨fun ha => absurd ha ‹_›, fun hb => absurd hb ‹_›⟩, ⟨fun _ => ‹_›, fun _ => ‹_›⟩⟩
      | exact ⟨⟨fun ha => absurd ha ‹_›, fun hb => absurd hb ‹_›⟩, ⟨fun ha => absurd ha ‹_›, fun hb => absurd hb ‹_›⟩⟩
      | (have hv := congrArg Fin.val h; simp at hv)
  let DLab (i : Fin 16) : Type := Bool × Fin (m i) × Fin (m i) × Fin (M i) × Fin (M i)
  let LTag : Type := (Fin 48 → Fin 2) × (Fin 48 → Fin 3) × (Fin 48 → Fin 3) × (Fin 48 → Fin 3) × (Fin 48 → Fin 3)
  let SigT : Type := (Fin 2 → Fin (2 * K_max + 2) × (Fin 48 → Fin f)) × (∀ i, Slot i → DLab i) × (LeafSlot → LTag)
  let _ : ∀ i, Fintype (DLab i) := fun i => inferInstanceAs (Fintype (Bool × Fin (m i) × Fin (m i) × Fin (M i) × Fin (M i)))
  let _ : Fintype LTag := inferInstanceAs (Fintype ((Fin 48 → Fin 2) × (Fin 48 → Fin 3) × (Fin 48 → Fin 3) × (Fin 48 → Fin 3) × (Fin 48 → Fin 3)))
  let _ : Fintype SigT := inferInstanceAs (Fintype ((Fin 2 → Fin (2 * K_max + 2) × (Fin 48 → Fin f)) × (∀ i, Slot i → DLab i) × (LeafSlot → LTag)))
  have hSigC : Fintype.card SigT = (2 * K_max + 2) ^ 2 * f ^ 96 * (2 ^ 48 * 3 ^ 192) ^ (N_nd (Fin.last 15) / 2) *
      Finset.univ.prod fun i : Fin 16 => (2 * m i ^ 2) ^ (N_nd i / 2) * M i ^ N_nd i := by
    dsimp only [SigT, DLab, LTag, LeafSlot]; rw [Fintype.card_prod, Fintype.card_prod]
    have h1 : Fintype.card (Fin 2 → Fin (2 * K_max + 2) × (Fin 48 → Fin f)) = (2 * K_max + 2) ^ 2 * f ^ 96 := by
      simp only [Fintype.card_pi, Fintype.card_prod, Fintype.card_fin, Finset.prod_const, Finset.card_univ]; ring
    have h2 : Fintype.card (∀ i, Slot i → Bool × Fin (m i) × Fin (m i) × Fin (M i) × Fin (M i)) =
        Finset.univ.prod fun i : Fin 16 => (2 * m i ^ 2) ^ (N_nd i / 2) * M i ^ N_nd i := by
      rw [Fintype.card_pi]; refine Finset.prod_congr rfl fun i _ => ?_
      rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod]
      simp only [Fintype.card_bool, Fintype.card_fin]; have hsc := hSlot_card i; rw [hsc.1]
      calc (2 * (m i * (m i * (M i * M i)))) ^ (N_nd i / 2) = ((2 * m i ^ 2) * M i ^ 2) ^ (N_nd i / 2) := by congr 1; ring
        _ = (2 * m i ^ 2) ^ (N_nd i / 2) * M i ^ (2 * (N_nd i / 2)) := by rw [mul_pow, ← pow_mul]
        _ = (2 * m i ^ 2) ^ (N_nd i / 2) * M i ^ N_nd i := by rw [← hsc.1, hsc.2]
    have h3 : Fintype.card (Slot (Fin.last 15) → (Fin 48 → Fin 2) × (Fin 48 → Fin 3) × (Fin 48 → Fin 3) × (Fin 48 → Fin 3) × (Fin 48 → Fin 3)) =
        (2 ^ 48 * 3 ^ 192) ^ (N_nd (Fin.last 15) / 2) := by
      rw [Fintype.card_fun, (hSlot_card (Fin.last 15)).1]; simp only [Fintype.card_prod, Fintype.card_pi, Fintype.card_fin, Finset.prod_const, Finset.card_univ]; congr 1
    rw [h1, h2, h3]; ring
  let SigH (vs : {v : ℕ // v < Q}) (e : Fin 2) : Fin (2 * K_max + 2) × (Fin 48 → Fin f) :=
    (⟨(vs.val + e.val * Q) / q, Nat.div_lt_of_lt_mul (by
      have hQlt : Q < (K_max + 1) * q := by
        have := Nat.div_add_mod Q q; have := Nat.mod_lt Q hq_pos; have := Nat.mul_le_mul_left q hQ_div; linarith
      have heQ : e.val * Q ≤ Q := by rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by have := e.isLt; omega : e.val ≤ 1) with h | h <;> simp [h]
      have := vs.property; linarith [show q * (2 * K_max + 2) = 2 * ((K_max + 1) * q) by ring])⟩,
     fun d => ⟨fil ((vs.val + e.val * Q) % q) d, hfil_lt _ d⟩)
  let SigD (vs : {v : ℕ // v < Q}) (i : Fin 16) (nu : Slot i) : DLab i :=
    match ev vs.val nu.1 (extP i nu) (i.val + 1) with
    | none => (false, ⟨0, by have := hm i; omega⟩, ⟨0, by have := hm i; omega⟩, ⟨0, by have := hM_ge i; omega⟩, ⟨0, by have := hM_ge i; omega⟩)
    | some st => (true, st.2.2.1 i, st.2.2.2 i,
        C i ((st.1 i - f_tr i st.1).1 * ZMod.inv p ((t i + (st.2.2.1 i).val : ℕ) : ZMod p)),
        C i ((st.2.1 i - f_tr i st.2.1).1 * ZMod.inv p ((t i + (st.2.2.2 i).val : ℕ) : ZMod p)))
  let SigL (vs : {v : ℕ // v < Q}) (lam : LeafSlot) : LTag :=
    match ev vs.val lam.1 (extP (Fin.last 15) lam) 16 with
    | none => (fun _ => ⟨0, by omega⟩, fun _ => ⟨0, by omega⟩, fun _ => ⟨0, by omega⟩, fun _ => ⟨0, by omega⟩, fun _ => ⟨0, by omega⟩)
    | some st =>
      let rx := resFP (Uinv st.1) st.2.2.1; let ry := resFP (Uinv st.2.1) st.2.2.2
      (fun d => ⟨(rx d + ry d + cinOf lam.1.2 d) / B d.val, Nat.div_lt_of_lt_mul (by
          have := hresFP_lt (Uinv st.1) st.2.2.1 d; have := hresFP_lt (Uinv st.2.1) st.2.2.2 d
          have : cinOf lam.1.2 d ≤ 1 := by dsimp only [cinOf]; cases (Fin.cons false lam.1.2 : Fin 49 → Bool) d.castSucc <;> simp
          have := hB_pos d; dsimp only [rx, ry]; omega)⟩,
       fun d => cmp3 (rx d) (res (Q % q) d), fun d => cmp3 (ry d) (res (Q % q) d),
       fun d => cmp3 (rx d) (res (((Q + 1) / 2) % q) d), fun d => cmp3 (ry d) (res (((Q + 1) / 2) % q) d))
  let Sig (vs : {v : ℕ // v < Q}) : SigT := (SigH vs, SigD vs, SigL vs)
  -- Equal signatures force identical label lists L₀ v₁ = L₀ v₂ via block48_labeledTree_transport.
  have hSig_le : ∀ v₁ v₂ : {v : ℕ // v < Q}, Sig v₁ = Sig v₂ → ∀ ℓ₁ ℓ₂ e, L₀ v₁.val ℓ₁ ℓ₂ e ≤ L₀ v₂.val ℓ₁ ℓ₂ e := fun v₁ v₂ hSig ℓ₁ ℓ₂ e => by
    apply block48_labeledTree_transport p hp m hm t f hf q hq Q hQ U hU_bij hU_add Uinv (fun x => hU_bij.1 (Function.surjInv_eq hU_bij.2 (U x))) (Function.surjInv_eq hU_bij.2)
      f_tr hf_tr u_dig hu_dig j_vec hj_vec σ_dig hσ_dig j_cls hj_cls z M C D0 hD0 D hD T₀ τ₀ hτ_iff L₀ hL₀
      R (fun _ => rfl) cinOf (fun _ _ => rfl) res (fun _ _ => rfl) fil (fun _ _ => rfl) resFP hresFP_eq hresFP_lt hresFP_c
      wVecOf (fun _ _ _ _ _ => rfl) hClsOf (fun _ _ _ _ => rfl) ev hev_s hev_c v₁.val v₁.property v₂.val v₂.property
    · intro e0; have hhe := congrFun (congrArg Prod.fst hSig) e0
      exact ⟨congrArg Fin.val (congrArg Prod.fst hhe), fun d => congrArg Fin.val (congrFun (congrArg Prod.snd hhe) d)⟩
    · intro i γ path st1 hev1; let nu : Slot i := (γ, fun j => path j.val)
      have hl : ∀ v, ev v γ (extP i nu) (i.val + 1) = ev v γ path (i.val + 1) := fun v =>
        hev_l v γ _ _ _ fun j hj => by dsimp only [extP, nu]; simp only [Nat.lt_succ_iff.mp hj, dite_true]
      have hdi := congrFun (congrFun (congrArg (fun s => s.2.1) hSig) i) nu; dsimp only [Sig, SigD] at hdi; rw [hl, hl, hev1] at hdi
      cases h2 : ev v₂.val γ path (i.val + 1) with
      | none => rw [h2] at hdi; have := congrArg Prod.fst hdi; simp at this
      | some st2 => rw [h2] at hdi; exact ⟨st2, rfl, congrArg (fun a => a.2.1) hdi, congrArg (fun a => a.2.2.1) hdi, congrArg (fun a => a.2.2.2.1) hdi, congrArg (fun a => a.2.2.2.2) hdi⟩
    · intro γ path st1 st2 hev1 hev2 d; let lam : LeafSlot := (γ, fun j => path j.val)
      have hext : extP (Fin.last 15) lam = path := funext fun j => by dsimp only [extP, lam]; simp only [show j.val ≤ (Fin.last 15).val by simp [Fin.last]; have := j.isLt; omega, dite_true]
      have hlf := congrFun (congrArg (fun s => s.2.2) hSig) lam; dsimp only [Sig, SigL] at hlf; rw [hext, hev1, hev2] at hlf
      have hc1 := hcmp3 _ _ _ (congrFun (congrArg (fun a => a.2.1) hlf) d)
      have hc2 := hcmp3 _ _ _ (congrFun (congrArg (fun a => a.2.2.1) hlf) d)
      have hc3 := hcmp3 _ _ _ (congrFun (congrArg (fun a => a.2.2.2.1) hlf) d)
      have hc4 := hcmp3 _ _ _ (congrFun (congrArg (fun a => a.2.2.2.2) hlf) d)
      exact ⟨congrArg Fin.val (congrFun (congrArg Prod.fst hlf) d), hc1.1, hc1.2, hc2.1, hc2.2, hc3.1, hc3.2, hc4.1, hc4.2⟩
  set G_set := Set.ofPred fun g : Fin T₀ → Fin T₀ → Fin 2 → ℕ => ∃ v < Q, g = L₀ v
  have hnc : G_set.ncard ≤ Fintype.card SigT := by
    rw [← Nat.card_eq_fintype_card, ← Set.ncard_univ (α := SigT)]
    have hex_v : ∀ g ∈ G_set, ∃ v : {v : ℕ // v < Q}, g = L₀ v.val := fun g ⟨v, hv, hg⟩ => ⟨⟨v, hv⟩, hg⟩
    refine Set.ncard_le_ncard_of_injOn (fun g => if h : g ∈ G_set then Sig (Classical.choose (hex_v g h)) else Sig ⟨0, by omega⟩) (fun _ _ => Set.mem_univ _) (fun g1 h1 g2 h2 heq => ?_) (Set.toFinite _)
    simp only [h1, h2, dite_true] at heq
    have hL : L₀ (Classical.choose (hex_v g1 h1)).val = L₀ (Classical.choose (hex_v g2 h2)).val :=
      funext fun ℓ₁ => funext fun ℓ₂ => funext fun e => le_antisymm (hSig_le _ _ heq ℓ₁ ℓ₂ e) (hSig_le _ _ heq.symm ℓ₁ ℓ₂ e)
    exact (Classical.choose_spec (hex_v g1 h1)).trans (hL.trans (Classical.choose_spec (hex_v g2 h2)).symm)
  rwa [hSigC] at hnc

/-- For any non-boundary self- or label-colliding representation (x, y, e) of v + e * Q in the
48-digit class-buffered periodic lift D, uses single-sided carry uniqueness to identify a plane i_*
∈ Fin 16 at which the twisted residue pair activates the bad-pair predicate (diagonal or same-class
same-color collision) while lying in valid patched classes on all 16 planes. -/
theorem block48_nonBoundary_activate_plane :
    ∀ (p : ℕ), Nat.Prime p → ∀ (m : Fin 16 → ℕ), (∀ (i : Fin 16), 2 ≤ m i) → ∀ (t : Fin 16 → ℕ),
      ∀ (z : ∀ (i : Fin 16), Fin (m i) → Fin (m i) → ZMod p), ∀ (M : Fin 16 → ℕ),
      ∀ (C : ∀ (i : Fin 16), ZMod p → Fin (M i)), ∀ (f : ℕ), 2 ≤ f →
      ∀ (q : ℕ), q = (p * f) ^ (32 : ℕ) * Finset.prod (Finset.univ : Finset (Fin 16)) (fun
      (i : Fin 16) => m i * f) → ∀ (Q : ℕ), 1 ≤ Q → ∀ (U : (Fin 16 → Prod (ZMod p) (ZMod p)) → (Fin 16 →
      Prod (ZMod p) (ZMod p))), Function.Bijective U → (∀ (v₁ : Fin 16 → Prod (ZMod p) (ZMod p)),
      ∀ (v₂ : Fin 16 → Prod (ZMod p) (ZMod p)), U (v₁ + v₂) = U v₁ + U v₂) → ∀ (f_tr : Fin 16 →
      (Fin 16 → Prod (ZMod p) (ZMod p)) → Prod (ZMod p) (ZMod p)), (∀ (i : Fin 16), ∀ (x : Fin 16 →
      Prod (ZMod p) (ZMod p)), ∀ (y : Fin 16 → Prod (ZMod p) (ZMod p)), (∀ (j : Fin 16),
      Fin.val j < Fin.val i → x j = y j) → f_tr i x = f_tr i y) → ∀ (u_dig : ℕ → Fin 16 →
      Prod (ZMod p) (ZMod p)), (∀ (a : ℕ), ∀ (i : Fin 16), u_dig a i =
      Prod.mk (((a / (p * f) ^ (2 * Fin.val i)) % p : ℕ) : ZMod p) (((a / (p * f) ^
      (2 * Fin.val i + 1)) % p : ℕ) : ZMod p)) → ∀ (j_vec : ℕ → Fin 32 → ℕ), (∀ (a : ℕ),
      ∀ (r : Fin 32), j_vec a r = ((a / (p * f) ^ (Fin.val r)) % (p * f)) / p) → ∀ (σ_dig : ℕ →
      ∀ (i : Fin 16), Fin (m i)), (∀ (a : ℕ), ∀ (i : Fin 16), Fin.val (σ_dig a i) =
      ((a / ((p * f) ^ (32 : ℕ) * Finset.prod (Finset.filter (fun (j : Fin 16) =>
      Fin.val j < Fin.val i) (Finset.univ : Finset (Fin 16))) (fun (j : Fin 16) =>
      m j * f))) % (m i * f)) % m i) → ∀ (j_cls : ℕ → Fin 16 → ℕ), (∀ (a : ℕ),
      ∀ (i : Fin 16), j_cls a i = ((a / ((p * f) ^ (32 : ℕ) * Finset.prod (Finset.filter (fun
      (j : Fin 16) => Fin.val j < Fin.val i) (Finset.univ : Finset (Fin 16))) (fun (j : Fin 16) =>
      m j * f))) % (m i * f)) / m i) → ∀ (D0 : Set ℕ), (∀ (a : ℕ), a ∈ D0 ↔ a < q ∧
      ∀ (i : Fin 16), (U (u_dig a)) i - f_tr i (U (u_dig a)) ∈ patchedClass (m i) p ((t i : ℕ) : ZMod p)
      (z i) (σ_dig a i)) → ∀ (D : Set ℕ), (∀ (x : ℕ), x ∈ D ↔ x < Q ∧ x % q ∈ D0) → ∀ (T₀ : ℕ),
      ∀ (τ₀ : ℕ → Fin T₀), (∀ (x : ℕ), x < Q → ∀ (y : ℕ), y < Q → τ₀ x = τ₀ y → x / q = y / q ∧
      (∀ (r : Fin 32), j_vec (x % q) r = j_vec (y % q) r) ∧
      (∀ (i : Fin 16), j_cls (x % q) i = j_cls (y % q) i) ∧
      (∀ (i : Fin 16), σ_dig (x % q) i = σ_dig (y % q) i) ∧
      (∀ (i : Fin 16), C i (Prod.fst ((U (u_dig (x % q))) i - f_tr i (U (u_dig (x % q)))) * ZMod.inv p
      ((t i + Fin.val (σ_dig (x % q) i) : ℕ) : ZMod p)) =
      C i (Prod.fst ((U (u_dig (y % q))) i - f_tr i (U (u_dig (y % q)))) * ZMod.inv p ((t i + Fin.val
      (σ_dig (y % q) i) : ℕ) : ZMod p)))) → ∀ (v : ℕ), v < Q → ∀ (x : ℕ), ∀ (y : ℕ),
      ∀ (e : Fin 2), x ∈ D → y ∈ D → x + y = v + Fin.val e * Q → x / q ≠ v / q →
      (∀ (d : Fin 32), j_vec (x % q) d ≠ j_vec ((v + Fin.val e * Q) % q) d) →
      (∀ (i : Fin 16), j_cls (x % q) i ≠ j_cls ((v + Fin.val e * Q) % q) i) → (τ₀ x = τ₀ y ∨ ∃ (x' : ℕ),
      ∃ (y' : ℕ), ∃ (e' : Fin 2), x' ∈ D ∧ y' ∈ D ∧ x' + y' = v + Fin.val e' * Q ∧ (x' ≠ x ∨ y' ≠ y) ∧
      τ₀ x' = τ₀ x) → ∃ (i_star : Fin 16), (∀ (i : Fin 16),
      (U (u_dig (x % q))) i - f_tr i (U (u_dig (x % q))) ∈ patchedClass (m i) p ((t i : ℕ) : ZMod p)
      (z i) (σ_dig (x % q) i) ∧ (U (u_dig (y % q))) i - f_tr i (U (u_dig (y % q))) ∈ patchedClass
      (m i) p ((t i : ℕ) : ZMod p) (z i) (σ_dig (y % q) i)) ∧
      (σ_dig (x % q) i_star = σ_dig (y % q) i_star ∨ ∃ (st' : Prod (Fin (m i_star)) (Fin (m i_star))),
      ((Fin.val (Prod.fst st') + Fin.val (Prod.snd st') : ℕ) : ZMod (m i_star)) =
      ((Fin.val (σ_dig (x % q) i_star) + Fin.val (σ_dig (y % q) i_star) : ℕ) : ZMod (m i_star)) ∧
      ∃ (r' : Prod (Prod (ZMod p) (ZMod p)) (Prod (ZMod p) (ZMod p))),
      Prod.fst r' ∈ patchedClass (m i_star) p ((t i_star : ℕ) : ZMod p) (z i_star) (Prod.fst st') ∧
      Prod.snd r' ∈ patchedClass (m i_star) p ((t i_star : ℕ) : ZMod p) (z i_star) (Prod.snd st') ∧
      Prod.fst r' + Prod.snd r' = ((U (u_dig (x % q))) i_star - f_tr i_star (U (u_dig (x % q)))) + ((U
      (u_dig (y % q))) i_star - f_tr i_star (U (u_dig (y % q)))) ∧
      r' ≠ Prod.mk ((U (u_dig (x % q))) i_star - f_tr i_star (U (u_dig (x % q)))) ((U (u_dig
      (y % q))) i_star - f_tr i_star (U (u_dig (y % q)))) ∧ Prod.fst st' = σ_dig (x % q) i_star ∧
      C i_star (Prod.fst (Prod.fst r') * ZMod.inv p ((t i_star + Fin.val
      (Prod.fst st') : ℕ) : ZMod p)) = C i_star (Prod.fst ((U (u_dig (x % q))) i_star - f_tr i_star (U
      (u_dig (x % q)))) * ZMod.inv p ((t i_star + Fin.val (σ_dig (x % q) i_star) : ℕ) : ZMod p))) := by
  intro p hp m hm t z M C f hf q hq Q hQ U hU_bij hU_add f_tr hf_tr u_dig hu_dig j_vec hj_vec σ_dig hσ_dig j_cls hj_cls D0 hD0 D hD T₀ τ₀ hτ_fib v hv x y e hxD_in hyD_in hsum hq_ne hjv_ne hjc_ne hbad
  have : NeZero p := ⟨hp.ne_zero⟩
  classical
  set B_pred := block48BasePred p m; set R : ℕ → ℕ := fun d => (B_pred d + 1) * f
  have hrad := block48_radix_identities p hp.two_le m hm f hf R (fun _ => rfl)
  have hq_eq : q = mixedRadixPlace R 48 := hq.trans hrad.2.2.2.symm
  have hq_pos : 0 < q := by rw [hq_eq]; exact Finset.prod_pos fun d hd => Nat.lt_of_lt_of_le (by norm_num) (hrad.1 d (Finset.mem_range.mp hd)).2
  have hMR := mixedRadix_digits_and_carry 48 R (fun d hd => (hrad.1 d hd).2)
  have hFS := mixedRadix_filler_smoothing_upper 48 B_pred (fun d hd => (hrad.1 d hd).1) f hf R (fun _ => rfl) q hq_eq
  have hxD := (hD x).mp hxD_in; have hyD := (hD y).mp hyD_in
  have hmem_all := fun i => And.intro (((hD0 _).mp hxD.2).2 i) (((hD0 _).mp hyD.2).2 i)
  rcases hbad with hself | ⟨x', y', e', hx'D', hy'D', hsum', hne', hτ'⟩
  · exact ⟨⟨0, by omega⟩, hmem_all, Or.inl ((hτ_fib x hxD.1 y hyD.1 hself).2.2.2.1 ⟨0, by omega⟩)⟩
  · -- Distinct colliding pair shares carry vector via single-sided carry uniqueness.
    have hx'D := (hD x').mp hx'D'; have hy'D := (hD y').mp hy'D'
    have hfib := hτ_fib x' hx'D.1 x hxD.1 hτ'
    have he_eq : e' = e := by
      have hdiv_lt : ∀ a b, a / q < b / q → a < b := fun a b h => by
        have := Nat.div_add_mod a q; have := Nat.div_add_mod b q; have := Nat.mod_lt a hq_pos
        have hm := Nat.mul_le_mul_left q h; rw [Nat.mul_succ] at hm; omega
      rcases lt_or_gt_of_ne hq_ne with hlt | hgt
      · have := hdiv_lt x v hlt; have := hdiv_lt x' v (by rw [hfib.1]; exact hlt)
        have h0 : e.val = 0 := by by_contra h1; have h1' : e.val = 1 := by have := e.isLt; omega
                                  rw [h1', one_mul] at hsum; omega
        have h0' : e'.val = 0 := by by_contra h1; have h1' : e'.val = 1 := by have := e'.isLt; omega
                                    rw [h1', one_mul] at hsum'; omega
        exact Fin.ext (h0'.trans h0.symm)
      · have := hdiv_lt v x hgt; have := hdiv_lt v x' (by rw [hfib.1]; exact hgt)
        have h1 : e.val = 1 := by by_contra h0; have h0' : e.val = 0 := by have := e.isLt; omega
                                  rw [h0', zero_mul, add_zero] at hsum; omega
        have h1' : e'.val = 1 := by by_contra h0; have h0' : e'.val = 0 := by have := e'.isLt; omega
                                    rw [h0', zero_mul, add_zero] at hsum'; omega
        exact Fin.ext (h1'.trans h1.symm)
    subst he_eq; set w := v + e'.val * Q
    have hct_le : ∀ a b, (a % q + b % q) / q ≤ 1 := fun a b => by
      have := Nat.mod_lt a hq_pos; have := Nat.mod_lt b hq_pos; have := Nat.div_lt_of_lt_mul (by omega : a % q + b % q < q * 2); omega
    have hsm : ∀ a b, a + b = w → a % q + b % q = w % q + ((a % q + b % q) / q) * q := fun a b hs => by
      have hdm := Nat.div_add_mod (a % q + b % q) q; rw [← Nat.add_mod, hs] at hdm; linarith
    have hfil_eq : ∀ d : Fin 48, ((x % q / mixedRadixPlace R d.val) % R d.val) / (B_pred d.val + 1) =
        ((x' % q / mixedRadixPlace R d.val) % R d.val) / (B_pred d.val + 1) := fun d => by
      by_cases hd32 : d.val < 32
      · set r0 : Fin 32 := ⟨d.val, hd32⟩; rw [(hrad.2.1 r0).2.2, (hrad.2.1 r0).2.1, (hrad.2.1 r0).1, ← hj_vec _ r0, ← hj_vec _ r0]; exact (hfib.2.1 r0).symm
      · set i : Fin 16 := ⟨d.val - 32, by have := d.isLt; omega⟩
        rw [show d.val = 32 + i.val by dsimp only [i]; omega, (hrad.2.2.1 i).2.2, (hrad.2.2.1 i).2.1, (hrad.2.2.1 i).1, ← hj_cls _ i, ← hj_cls _ i]; exact (hfib.2.2.1 i).symm
    have hfil_ne : ∀ d : Fin 48, ((x % q / mixedRadixPlace R d.val) % R d.val) / (B_pred d.val + 1) ≠
        ((w % q / mixedRadixPlace R d.val) % R d.val) / (B_pred d.val + 1) := fun d => by
      by_cases hd32 : d.val < 32
      · set r0 : Fin 32 := ⟨d.val, hd32⟩; rw [(hrad.2.1 r0).2.2, (hrad.2.1 r0).2.1, (hrad.2.1 r0).1, ← hj_vec _ r0, ← hj_vec _ r0]; exact hjv_ne r0
      · set i : Fin 16 := ⟨d.val - 32, by have := d.isLt; omega⟩
        rw [show d.val = 32 + i.val by dsimp only [i]; omega, (hrad.2.2.1 i).2.2, (hrad.2.2.1 i).2.1, (hrad.2.2.1 i).1, ← hj_cls _ i, ← hj_cls _ i]; exact hjc_ne i
    have huniq := hFS.1 _ (Nat.mod_lt _ hq_pos) _ (Nat.mod_lt _ hq_pos) _ (Nat.mod_lt _ hq_pos) _ (Nat.mod_lt _ hq_pos) _ (Nat.mod_lt _ hq_pos)
      _ (hct_le x y) _ (hct_le x' y') (hsm x y hsum) (hsm x' y' hsum') hfil_eq hfil_ne
    have hltq : ∀ a, a % q < mixedRadixPlace R 48 := fun a => by rw [← hq_eq]; exact Nat.mod_lt _ hq_pos
    rcases (hMR.2.2.2 _ (hltq x) _ (hltq y) _ (hltq w) 0 (Nat.zero_le 1) _ (hct_le x y)).1.mp (by rw [← hq_eq, add_zero]; exact hsm x y hsum) with ⟨η, hη0, _, hηs⟩
    rcases (hMR.2.2.2 _ (hltq x') _ (hltq y') _ (hltq w) 0 (Nat.zero_le 1) _ (hct_le x' y')).1.mp (by rw [← hq_eq, add_zero]; exact hsm x' y' hsum') with ⟨η', hη'0, _, hη's⟩
    have hη_eq : η = η' := huniq.2 η η' hη0 hηs hη'0 hη's
    have hu_sum : u_dig (x' % q) + u_dig (y' % q) = u_dig (x % q) + u_dig (y % q) := by
      have hc : ∀ r0 : Fin 32, (((x' % q / (p * f) ^ r0.val) % p : ℕ) : ZMod p) + (((y' % q / (p * f) ^ r0.val) % p : ℕ) : ZMod p) =
          (((x % q / (p * f) ^ r0.val) % p : ℕ) : ZMod p) + (((y % q / (p * f) ^ r0.val) % p : ℕ) : ZMod p) := fun r0 => by
        set d : Fin 48 := ⟨r0.val, by have := r0.isLt; omega⟩
        have h1 := (hη's d).2; have h2 := (hηs d).2; rw [(hrad.2.1 r0).2.2, (hrad.2.1 r0).2.1] at h1 h2
        have hc1 := congrArg (Nat.cast (R := ZMod p)) h1; have hc2 := congrArg (Nat.cast (R := ZMod p)) h2
        simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, mul_zero, add_zero] at hc1 hc2
        have hmd : ∀ a, (((a / (p * f) ^ r0.val) % (p * f) : ℕ) : ZMod p) = (((a / (p * f) ^ r0.val) % p : ℕ) : ZMod p) := fun a => by
          rw [← ZMod.natCast_mod, Nat.mod_mul_right_mod, ZMod.natCast_mod]
        rw [hmd, hmd, hmd] at hc1 hc2; rw [hη_eq] at hc2; exact add_right_cancel (hc1.trans hc2.symm)
      funext i; apply Prod.ext
      · simp only [Pi.add_apply, Prod.fst_add, hu_dig]; exact hc ⟨2 * i.val, by have := i.isLt; omega⟩
      · simp only [Pi.add_apply, Prod.snd_add, hu_dig]; exact hc ⟨2 * i.val + 1, by have := i.isLt; omega⟩
    have hσ_sum : ∀ i : Fin 16, (((σ_dig (x' % q) i).val + (σ_dig (y' % q) i).val : ℕ) : ZMod (m i)) =
        (((σ_dig (x % q) i).val + (σ_dig (y % q) i).val : ℕ) : ZMod (m i)) := fun i => by
      set d : Fin 48 := ⟨32 + i.val, by have := i.isLt; omega⟩
      have h1 := (hη's d).2; have h2 := (hηs d).2; rw [(hrad.2.2.1 i).2.2, (hrad.2.2.1 i).2.1] at h1 h2
      have hc1 := congrArg (Nat.cast (R := ZMod (m i))) h1; have hc2 := congrArg (Nat.cast (R := ZMod (m i))) h2
      simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, mul_zero, add_zero] at hc1 hc2
      have hmd : ∀ a, (((a / ((p * f) ^ 32 * (Finset.univ.filter fun j : Fin 16 => j.val < i.val).prod fun j => m j * f)) % (m i * f) : ℕ) : ZMod (m i)) = ((σ_dig a i).val : ZMod (m i)) := fun a => by
        rw [← ZMod.natCast_mod, ← hσ_dig a i]
      rw [hmd, hmd, hmd] at hc1 hc2; rw [hη_eq] at hc2
      simpa only [Nat.cast_add] using add_right_cancel (hc1.trans hc2.symm)
    have hU_ne : U (u_dig (x' % q)) ≠ U (u_dig (x % q)) := fun hUeq => by
      have hu_eq := hU_bij.1 hUeq
      have hrx : x' % q = x % q := hMR.1 _ (hltq x') _ (hltq x) fun d => by
        by_cases hd32 : d.val < 32
        · set r0 : Fin 32 := ⟨d.val, hd32⟩; rw [(hrad.2.1 r0).2.2, (hrad.2.1 r0).2.1]
          have hdiv := hfib.2.1 r0; rw [hj_vec, hj_vec] at hdiv
          have hmod : ((x' % q / (p * f) ^ r0.val) % (p * f)) % p = ((x % q / (p * f) ^ r0.val) % (p * f)) % p := by
            rw [Nat.mod_mul_right_mod, Nat.mod_mul_right_mod]
            set i : Fin 16 := ⟨r0.val / 2, by omega⟩; have hui := congrFun hu_eq i; rw [hu_dig, hu_dig] at hui
            rcases Nat.even_or_odd' r0.val with ⟨k0, hk0 | hk0⟩
            · have hfst := congrArg Prod.fst hui; rw [show 2 * i.val = r0.val by dsimp only [i]; omega] at hfst
              have hv' := congrArg ZMod.val hfst; rwa [ZMod.val_natCast_of_lt (Nat.mod_lt _ hp.pos), ZMod.val_natCast_of_lt (Nat.mod_lt _ hp.pos)] at hv'
            · have hsnd := congrArg Prod.snd hui; rw [show 2 * i.val + 1 = r0.val by dsimp only [i]; omega] at hsnd
              have hv' := congrArg ZMod.val hsnd; rwa [ZMod.val_natCast_of_lt (Nat.mod_lt _ hp.pos), ZMod.val_natCast_of_lt (Nat.mod_lt _ hp.pos)] at hv'
          have hd1 := Nat.div_add_mod ((x' % q / (p * f) ^ r0.val) % (p * f)) p; rw [hdiv, hmod] at hd1; exact hd1.symm.trans (Nat.div_add_mod _ p)
        · set i : Fin 16 := ⟨d.val - 32, by have := d.isLt; omega⟩; rw [show d.val = 32 + i.val by dsimp only [i]; omega, (hrad.2.2.1 i).2.2, (hrad.2.2.1 i).2.1]
          have hdiv := hfib.2.2.1 i; rw [hj_cls, hj_cls] at hdiv
          have hmod : ((x' % q / ((p * f) ^ 32 * (Finset.univ.filter fun j : Fin 16 => j.val < i.val).prod fun j => m j * f)) % (m i * f)) % m i =
              ((x % q / ((p * f) ^ 32 * (Finset.univ.filter fun j : Fin 16 => j.val < i.val).prod fun j => m j * f)) % (m i * f)) % m i := by
            rw [← hσ_dig (x' % q) i, ← hσ_dig (x % q) i, hfib.2.2.2.1 i]
          have hd1 := Nat.div_add_mod ((x' % q / ((p * f) ^ 32 * (Finset.univ.filter fun j : Fin 16 => j.val < i.val).prod fun j => m j * f)) % (m i * f)) (m i)
          rw [hdiv, hmod] at hd1; exact hd1.symm.trans (Nat.div_add_mod _ (m i))
      have hx_eq : x' = x := by have h1 := Nat.div_add_mod x' q; rw [hfib.1, hrx] at h1; linarith [Nat.div_add_mod x q]
      rcases hne' with h1 | h2; exact h1 hx_eq; exact h2 (by omega)
    -- Choose the first plane i_star where U(u_dig(x' % q)) and U(u_dig(x % q)) differ.
    have hex_d : ∃ d, ∃ hd : d < 16, U (u_dig (x' % q)) ⟨d, hd⟩ ≠ U (u_dig (x % q)) ⟨d, hd⟩ := by
      by_contra hall; push Not at hall; exact hU_ne (funext fun i => hall i.val i.isLt)
    rcases Nat.find_spec hex_d with ⟨hd_s, hdiff⟩
    set i_s : Fin 16 := ⟨Nat.find hex_d, hd_s⟩
    have hpx : ∀ j : Fin 16, j.val < i_s.val → U (u_dig (x' % q)) j = U (u_dig (x % q)) j := fun j hj => by
      by_contra hne; have := Nat.find_min' hex_d ⟨j.isLt, hne⟩; dsimp only [i_s] at hj; omega
    have hUs : U (u_dig (x' % q)) + U (u_dig (y' % q)) = U (u_dig (x % q)) + U (u_dig (y % q)) := by rw [← hU_add, ← hU_add, hu_sum]
    have hfx := hf_tr i_s _ _ hpx
    have hfy := hf_tr i_s (U (u_dig (y' % q))) (U (u_dig (y % q))) fun j hj => by
      have hs := congrFun hUs j; simp only [Pi.add_apply] at hs; rw [hpx j hj] at hs; exact add_left_cancel hs
    refine ⟨i_s, hmem_all, Or.inr ⟨(σ_dig (x' % q) i_s, σ_dig (y' % q) i_s), hσ_sum i_s,
      (U (u_dig (x' % q)) i_s - f_tr i_s (U (u_dig (x' % q))), U (u_dig (y' % q)) i_s - f_tr i_s (U (u_dig (y' % q)))),
      ((hD0 _).mp hx'D.2).2 i_s, ((hD0 _).mp hy'D.2).2 i_s, ?_, ?_, hfib.2.2.2.1 i_s, hfib.2.2.2.2 i_s⟩⟩
    · rw [hfx, hfy]; have hs := congrFun hUs i_s; simp only [Pi.add_apply] at hs
      have hsa : ∀ a b c d : ZMod p × ZMod p, (a - c) + (b - d) = (a + b) - (c + d) := fun _ _ _ _ => by abel
      rw [hsa, hsa, hs]
    · intro heq; have h1 := congrArg Prod.fst heq; rw [hfx] at h1; exact hdiff (sub_left_inj.mp h1)

/-- On the 48-digit class-buffered periodic lift D of modulus Q, combines plane-i_* bad-pair
activation, sequential 16-plane prefix counting, heterogeneous (f + 1)^48 filler smoothing, and the
(Q / q + 2) periodic lift upper bound to bound the cyclic count of non-boundary self- or
label-colliding pairs at every v < Q by (δ / 4) * (Q / q + 2) * (f + 1)^48 * ∏_i U_i. -/
theorem block48_nonBoundary_collision_bound :
    ∀ (δ : ℝ), (0 : ℝ) < δ → ∀ (p : ℕ), Nat.Prime p → ∀ (m : Fin 16 → ℕ), (∀ (i : Fin 16), 2 ≤ m i) →
      ∀ (k : Fin 16 → ℕ), ∀ (t : Fin 16 → ℕ), ∀ (L : Fin 16 → ℝ), ∀ (U_b : Fin 16 →
      ℝ), (∀ (i : Fin 16), (0 : ℝ) < L i ∧ L i ≤ U_b i) →
      Finset.sum (Finset.univ : Finset (Fin 16)) (fun (i : Fin 16) =>
      (((4 * k i + 12 : ℕ) : ℝ) / L i) * Finset.prod (Finset.univ : Finset (Fin 16)) (fun
      (j : Fin 16) => U_b j / L j)) ≤ δ / (20 : ℝ) → ∀ (z : ∀ (i : Fin 16), Fin (m i) → Fin (m i) →
      ZMod p), ∀ (M : Fin 16 → ℕ), ∀ (C : ∀ (i : Fin 16), ZMod p → Fin (M i)), (∀ (i : Fin 16),
      ∀ (a : ZMod p), ∀ (b₀ : ZMod p), ∀ (h : ZMod (m i)),
      ((Finset.sum (Finset.filter (fun (st : Prod (Fin (m i)) (Fin (m i))) =>
      ((Fin.val (Prod.fst st) + Fin.val (Prod.snd st) : ℕ) : ZMod (m i)) =
      h) (Finset.univ : Finset (Prod (Fin (m i)) (Fin (m i))))) (fun (st : Prod (Fin (m i)) (Fin
      (m i))) => Set.ncard (Set.ofPred (fun (r : Prod (Prod (ZMod p) (ZMod p)) (Prod (ZMod p)
      (ZMod p))) => Prod.fst r ∈ patchedClass (m i) p ((t i : ℕ) : ZMod p) (z i) (Prod.fst st) ∧
      Prod.snd r ∈ patchedClass (m i) p ((t i : ℕ) : ZMod p) (z i) (Prod.snd st) ∧
      Prod.fst r + Prod.snd r = Prod.mk a b₀))) : ℕ) : ℝ) ≤ U_b i) → (∀ (i : Fin 16), ∀ (a : ZMod p),
      ∀ (b₀ : ZMod p), ∀ (h : ZMod (m i)), Finset.sum (Finset.filter (fun (st : Prod (Fin (m i)) (Fin
      (m i))) => ((Fin.val (Prod.fst st) + Fin.val (Prod.snd st) : ℕ) : ZMod (m i)) =
      h) (Finset.univ : Finset (Prod (Fin (m i)) (Fin (m i))))) (fun (st : Prod (Fin (m i)) (Fin
      (m i))) => Set.ncard (Set.ofPred (fun (r : Prod (Prod (ZMod p) (ZMod p)) (Prod (ZMod p)
      (ZMod p))) => Prod.fst r ∈ patchedClass (m i) p ((t i : ℕ) : ZMod p) (z i) (Prod.fst st) ∧
      Prod.snd r ∈ patchedClass (m i) p ((t i : ℕ) : ZMod p) (z i) (Prod.snd st) ∧
      Prod.fst r + Prod.snd r = Prod.mk a b₀ ∧ (Prod.fst st = Prod.snd st ∨
      ∃ (st' : Prod (Fin (m i)) (Fin (m i))), ((Fin.val (Prod.fst st') + Fin.val
      (Prod.snd st') : ℕ) : ZMod (m i)) = h ∧ ∃ (r' : Prod (Prod (ZMod p) (ZMod p)) (Prod (ZMod p)
      (ZMod p))), Prod.fst r' ∈ patchedClass (m i) p ((t i : ℕ) : ZMod p) (z i) (Prod.fst st') ∧
      Prod.snd r' ∈ patchedClass (m i) p ((t i : ℕ) : ZMod p) (z i) (Prod.snd st') ∧
      Prod.fst r' + Prod.snd r' = Prod.mk a b₀ ∧ r' ≠ r ∧ Prod.fst st' = Prod.fst st ∧
      C i (Prod.fst (Prod.fst r') * ZMod.inv p ((t i + Fin.val (Prod.fst st') : ℕ) : ZMod p)) =
      C i (Prod.fst (Prod.fst r) * ZMod.inv p ((t i + Fin.val (Prod.fst st) : ℕ) : ZMod p)))))) ≤
      4 * k i + 12) → ∀ (f : ℕ), 2 ≤ f → ∀ (q : ℕ), q = (p * f) ^ (32 : ℕ) * Finset.prod
      (Finset.univ : Finset (Fin 16)) (fun (i : Fin 16) => m i * f) → ∀ (Q : ℕ), 1 ≤ Q →
      ∀ (U : (Fin 16 → Prod (ZMod p) (ZMod p)) → (Fin 16 →
      Prod (ZMod p) (ZMod p))), Function.Bijective U → (∀ (v₁ : Fin 16 → Prod (ZMod p) (ZMod p)),
      ∀ (v₂ : Fin 16 → Prod (ZMod p) (ZMod p)), U (v₁ + v₂) = U v₁ + U v₂) → ∀ (f_tr : Fin 16 →
      (Fin 16 → Prod (ZMod p) (ZMod p)) → Prod (ZMod p) (ZMod p)), (∀ (i : Fin 16), ∀ (x : Fin 16 →
      Prod (ZMod p) (ZMod p)), ∀ (y : Fin 16 → Prod (ZMod p) (ZMod p)), (∀ (j : Fin 16),
      Fin.val j < Fin.val i → x j = y j) → f_tr i x = f_tr i y) → ∀ (u_dig : ℕ → Fin 16 →
      Prod (ZMod p) (ZMod p)), (∀ (a : ℕ), ∀ (i : Fin 16), u_dig a i =
      Prod.mk (((a / (p * f) ^ (2 * Fin.val i)) % p : ℕ) : ZMod p) (((a / (p * f) ^
      (2 * Fin.val i + 1)) % p : ℕ) : ZMod p)) → ∀ (j_vec : ℕ → Fin 32 → ℕ), (∀ (a : ℕ),
      ∀ (r : Fin 32), j_vec a r = ((a / (p * f) ^ (Fin.val r)) % (p * f)) / p) → ∀ (σ_dig : ℕ →
      ∀ (i : Fin 16), Fin (m i)), (∀ (a : ℕ), ∀ (i : Fin 16), Fin.val (σ_dig a i) =
      ((a / ((p * f) ^ (32 : ℕ) * Finset.prod (Finset.filter (fun (j : Fin 16) =>
      Fin.val j < Fin.val i) (Finset.univ : Finset (Fin 16))) (fun (j : Fin 16) =>
      m j * f))) % (m i * f)) % m i) → ∀ (j_cls : ℕ → Fin 16 → ℕ), (∀ (a : ℕ),
      ∀ (i : Fin 16), j_cls a i = ((a / ((p * f) ^ (32 : ℕ) * Finset.prod (Finset.filter (fun
      (j : Fin 16) => Fin.val j < Fin.val i) (Finset.univ : Finset (Fin 16))) (fun (j : Fin 16) =>
      m j * f))) % (m i * f)) / m i) → ∀ (D0 : Set ℕ), (∀ (a : ℕ), a ∈ D0 ↔ a < q ∧
      ∀ (i : Fin 16), (U (u_dig a)) i - f_tr i (U (u_dig a)) ∈ patchedClass (m i) p ((t i : ℕ) : ZMod p)
      (z i) (σ_dig a i)) → ∀ (D : Set ℕ), (∀ (x : ℕ), x ∈ D ↔ x < Q ∧ x % q ∈ D0) → ∀ (T₀ : ℕ),
      ∀ (τ₀ : ℕ → Fin T₀), (∀ (x : ℕ), x < Q → ∀ (y : ℕ), y < Q → τ₀ x = τ₀ y → x / q = y / q ∧
      (∀ (r : Fin 32), j_vec (x % q) r = j_vec (y % q) r) ∧
      (∀ (i : Fin 16), j_cls (x % q) i = j_cls (y % q) i) ∧
      (∀ (i : Fin 16), σ_dig (x % q) i = σ_dig (y % q) i) ∧
      (∀ (i : Fin 16), C i (Prod.fst ((U (u_dig (x % q))) i - f_tr i (U (u_dig (x % q)))) * ZMod.inv p
      ((t i + Fin.val (σ_dig (x % q) i) : ℕ) : ZMod p)) =
      C i (Prod.fst ((U (u_dig (y % q))) i - f_tr i (U (u_dig (y % q)))) * ZMod.inv p ((t i + Fin.val
      (σ_dig (y % q) i) : ℕ) : ZMod p)))) → ∀ (v : ℕ), v < Q →
      (Set.ncard (Set.ofPred (fun (r : Prod (Prod ℕ ℕ) (Fin 2)) => Prod.fst (Prod.fst r) ∈ D ∧
      Prod.snd (Prod.fst r) ∈ D ∧ Prod.fst (Prod.fst r) + Prod.snd (Prod.fst r) =
      v + Fin.val (Prod.snd r) * Q ∧ Prod.fst (Prod.fst r) / q ≠ v / q ∧
      (∀ (d : Fin 32), j_vec (Prod.fst (Prod.fst r) % q) d ≠ j_vec ((v + Fin.val
      (Prod.snd r) * Q) % q) d) ∧ (∀ (i : Fin 16), j_cls (Prod.fst (Prod.fst r) % q) i ≠ j_cls
      ((v + Fin.val (Prod.snd r) * Q) % q) i) ∧ (τ₀ (Prod.fst (Prod.fst r)) =
      τ₀ (Prod.snd (Prod.fst r)) ∨ ∃ (x' : ℕ), ∃ (y' : ℕ), ∃ (e' : Fin 2), x' ∈ D ∧ y' ∈ D ∧
      x' + y' = v + Fin.val e' * Q ∧ (x' ≠ Prod.fst (Prod.fst r) ∨ y' ≠ Prod.snd (Prod.fst r)) ∧
      τ₀ x' = τ₀ (Prod.fst (Prod.fst r))))) : ℝ) ≤ (δ / (4 : ℝ)) * (((Q / q + 2 : ℕ) : ℝ) *
      (((f + 1 : ℕ) : ℝ) ^ (48 : ℕ)) * Finset.prod (Finset.univ : Finset (Fin 16)) U_b) := by
  intro δ hδ_pos p hp m hm k t L U_b hLU hcol_bud z M C hflat_ub hbad_ub f hf q hq Q hQ U hU_bij hU_add f_tr hf_tr u_dig hu_dig j_vec hj_vec σ_dig hσ_dig j_cls hj_cls D0 hD0 D hD T₀ τ₀ hτ_fib v hv
  have : NeZero p := ⟨hp.ne_zero⟩
  classical
  set B_pred := block48BasePred p m; set R : ℕ → ℕ := fun d => (B_pred d + 1) * f
  have hrad := block48_radix_identities p hp.two_le m hm f hf R (fun _ => rfl)
  have hq_eq : q = mixedRadixPlace R 48 := hq.trans hrad.2.2.2.symm
  have hq_pos : 0 < q := by rw [hq_eq]; exact Finset.prod_pos fun d hd => Nat.lt_of_lt_of_le (by norm_num) (hrad.1 d (Finset.mem_range.mp hd)).2
  have hFS := mixedRadix_filler_smoothing_upper 48 B_pred (fun d hd => (hrad.1 d hd).1) f hf R (fun _ => rfl) q hq_eq
  -- Unpack residue vector X : ∀ d : Fin 48, ZMod (B_pred d + 1) into (u_of X, σ_of X).
  let u_of (X : ∀ d : Fin 48, ZMod (B_pred d.val + 1)) (i : Fin 16) : ZMod p × ZMod p :=
    ((((X ⟨2 * i.val, by have := i.isLt; omega⟩).val : ℕ) : ZMod p), (((X ⟨2 * i.val + 1, by have := i.isLt; omega⟩).val : ℕ) : ZMod p))
  let σ_of (X : ∀ d : Fin 48, ZMod (B_pred d.val + 1)) (i : Fin 16) : Fin (m i) :=
    ⟨(X ⟨32 + i.val, by have := i.isLt; omega⟩).val, by have := ZMod.val_lt (X ⟨32 + i.val, by have := i.isLt; omega⟩); have := (hrad.2.2.1 i).1; dsimp only [B_pred] at *; omega⟩
  let resMod (a : ℕ) (d : Fin 48) : ZMod (B_pred d.val + 1) := ((((a / mixedRadixPlace R d.val) % R d.val) % (B_pred d.val + 1) : ℕ) : ZMod (B_pred d.val + 1))
  have hu_res : ∀ a, u_of (resMod a) = u_dig a := fun a => funext fun i => by
    rw [hu_dig]; dsimp only [u_of, resMod]; apply Prod.ext
    · dsimp only; have hr := hrad.2.1 ⟨2 * i.val, by have := i.isLt; omega⟩
      rw [ZMod.val_natCast_of_lt (Nat.mod_lt _ (Nat.add_pos_right _ Nat.zero_lt_one)), hr.2.2, hr.2.1, show B_pred (2 * i.val) + 1 = p from hr.1, Nat.mod_mul_right_mod]
    · dsimp only; have hr := hrad.2.1 ⟨2 * i.val + 1, by have := i.isLt; omega⟩
      rw [ZMod.val_natCast_of_lt (Nat.mod_lt _ (Nat.add_pos_right _ Nat.zero_lt_one)), hr.2.2, hr.2.1, show B_pred (2 * i.val + 1) + 1 = p from hr.1, Nat.mod_mul_right_mod]
  have hσ_res : ∀ a, σ_of (resMod a) = σ_dig a := fun a => funext fun i => Fin.ext (by
    rw [hσ_dig]; dsimp only [σ_of, resMod]; have hi := hrad.2.2.1 i
    rw [ZMod.val_natCast_of_lt (Nat.mod_lt _ (Nat.add_pos_right _ Nat.zero_lt_one)), hi.2.2, hi.2.1, show B_pred (32 + i.val) + 1 = m i from hi.1])
  let PlaneBad (i : Fin 16) (p1 p2 : ZMod p × ZMod p) (s1 s2 : Fin (m i)) : Prop :=
    p1 ∈ patchedClass (m i) p (t i : ZMod p) (z i) s1 ∧ p2 ∈ patchedClass (m i) p (t i : ZMod p) (z i) s2 ∧
    (s1 = s2 ∨ ∃ st' : Fin (m i) × Fin (m i), ((st'.1.val + st'.2.val : ℕ) : ZMod (m i)) = ((s1.val + s2.val : ℕ) : ZMod (m i)) ∧
      ∃ r' : (ZMod p × ZMod p) × (ZMod p × ZMod p), r'.1 ∈ patchedClass (m i) p (t i : ZMod p) (z i) st'.1 ∧
        r'.2 ∈ patchedClass (m i) p (t i : ZMod p) (z i) st'.2 ∧ r'.1 + r'.2 = p1 + p2 ∧ r' ≠ (p1, p2) ∧ st'.1 = s1 ∧
        C i (r'.1.1 * ZMod.inv p ((t i + st'.1.val : ℕ) : ZMod p)) = C i (p1.1 * ZMod.inv p ((t i + s1.val : ℕ) : ZMod p)))
  let PredStar (i_s i : Fin 16) (p1 p2 : ZMod p × ZMod p) (s1 s2 : Fin (m i)) : Prop :=
    if i = i_s then PlaneBad i p1 p2 s1 s2 else p1 ∈ patchedClass (m i) p (t i : ZMod p) (z i) s1 ∧ p2 ∈ patchedClass (m i) p (t i : ZMod p) (z i) s2
  let W_mod (i_s : Fin 16) (XY : (∀ d : Fin 48, ZMod (B_pred d.val + 1)) × (∀ d : Fin 48, ZMod (B_pred d.val + 1))) : ℕ :=
    if ∀ i, PredStar i_s i (U (u_of XY.1) i - f_tr i (U (u_of XY.1))) (U (u_of XY.2) i - f_tr i (U (u_of XY.2))) (σ_of XY.1 i) (σ_of XY.2 i) then 1 else 0
  let B_star (i_s j : Fin 16) : ℝ := if j = i_s then ((4 * k i_s + 12 : ℕ) : ℝ) else U_b j
  -- Step 1: Bound the modular convolution of W_mod i_s via block48_prefix_count_bound.
  have hW_ub : ∀ i_s w, ((Finset.univ.sum fun X => W_mod i_s (X, w - X) : ℕ) : ℝ) ≤ Finset.univ.prod (B_star i_s) := by
    intro i_s w
    have hBnn : ∀ j, 0 ≤ B_star i_s j := fun j => by
      dsimp only [B_star]; split_ifs
      · exact Nat.cast_nonneg _
      · linarith [(hLU j).1, (hLU j).2]
    have hPub : ∀ i a b₀ h, (((Finset.univ.filter fun st : Fin (m i) × Fin (m i) => ((st.1.val + st.2.val : ℕ) : ZMod (m i)) = h).sum
        fun st => (Set.ofPred fun r : (ZMod p × ZMod p) × (ZMod p × ZMod p) => PredStar i_s i r.1 r.2 st.1 st.2 ∧ r.1 + r.2 = (a, b₀)).ncard : ℕ) : ℝ) ≤ B_star i_s i := by
      intro i a b₀ h; dsimp only [PredStar, B_star]
      by_cases hii : i = i_s
      · subst hii; simp only [ite_true]
        have hc : (Finset.univ.filter fun st : Fin (m i) × Fin (m i) => ((st.1.val + st.2.val : ℕ) : ZMod (m i)) = h).sum
            (fun st => (Set.ofPred fun r : (ZMod p × ZMod p) × (ZMod p × ZMod p) => PlaneBad i r.1 r.2 st.1 st.2 ∧ r.1 + r.2 = (a, b₀)).ncard) =
            (Finset.univ.filter fun st : Fin (m i) × Fin (m i) => ((st.1.val + st.2.val : ℕ) : ZMod (m i)) = h).sum
            (fun st => (Set.ofPred fun r : (ZMod p × ZMod p) × (ZMod p × ZMod p) => r.1 ∈ patchedClass (m i) p (t i : ZMod p) (z i) st.1 ∧
              r.2 ∈ patchedClass (m i) p (t i : ZMod p) (z i) st.2 ∧ r.1 + r.2 = (a, b₀) ∧
              (st.1 = st.2 ∨ ∃ st' : Fin (m i) × Fin (m i), ((st'.1.val + st'.2.val : ℕ) : ZMod (m i)) = h ∧
                ∃ r' : (ZMod p × ZMod p) × (ZMod p × ZMod p), r'.1 ∈ patchedClass (m i) p (t i : ZMod p) (z i) st'.1 ∧
                  r'.2 ∈ patchedClass (m i) p (t i : ZMod p) (z i) st'.2 ∧ r'.1 + r'.2 = (a, b₀) ∧ r' ≠ r ∧ st'.1 = st.1 ∧
                  C i (r'.1.1 * ZMod.inv p ((t i + st'.1.val : ℕ) : ZMod p)) = C i (r.1.1 * ZMod.inv p ((t i + st.1.val : ℕ) : ZMod p)))).ncard) :=
          Finset.sum_congr rfl fun st hst => congrArg Set.ncard (by
            ext r; simp only [Set.mem_ofPred, PlaneBad, (Finset.mem_filter.mp hst).2]
            exact ⟨fun ⟨⟨h1, h2, hb⟩, hs⟩ => ⟨h1, h2, hs, hb.imp_right fun ⟨st', hst', r', hr1, hr2, hrs, hne, hf, hc⟩ => ⟨st', hst', r', hr1, hr2, hrs.trans hs, hne, hf, hc⟩⟩,
              fun ⟨h1, h2, hs, hb⟩ => ⟨⟨h1, h2, hb.imp_right fun ⟨st', hst', r', hr1, hr2, hrs, hne, hf, hc⟩ => ⟨st', hst', r', hr1, hr2, hrs.trans hs.symm, hne, hf, hc⟩⟩, hs⟩⟩)
        rw [hc]; exact_mod_cast hbad_ub i a b₀ h
      · simp only [hii, ite_false]
        have hc : ∀ st : Fin (m i) × Fin (m i),
            (Set.ofPred fun r : (ZMod p × ZMod p) × (ZMod p × ZMod p) => (r.1 ∈ patchedClass (m i) p (t i : ZMod p) (z i) st.1 ∧ r.2 ∈ patchedClass (m i) p (t i : ZMod p) (z i) st.2) ∧ r.1 + r.2 = (a, b₀)).ncard =
            (Set.ofPred fun r : (ZMod p × ZMod p) × (ZMod p × ZMod p) => r.1 ∈ patchedClass (m i) p (t i : ZMod p) (z i) st.1 ∧ r.2 ∈ patchedClass (m i) p (t i : ZMod p) (z i) st.2 ∧ r.1 + r.2 = (a, b₀)).ncard :=
          fun st => congrArg Set.ncard (by ext r; simp only [Set.mem_ofPred]; exact and_assoc)
        rw [Finset.sum_congr rfl fun st _ => hc st]; exact hflat_ub i a b₀ h
    have hu_add : ∀ X, u_of X + u_of (w - X) = u_of w := fun X => funext fun i => by
      have hc : ∀ r : Fin 32, (((X ⟨r.val, by have := r.isLt; omega⟩).val : ℕ) : ZMod p) + ((((w - X) ⟨r.val, by have := r.isLt; omega⟩).val : ℕ) : ZMod p) =
          (((w ⟨r.val, by have := r.isLt; omega⟩).val : ℕ) : ZMod p) := fun r => by
        set d : Fin 48 := ⟨r.val, by have := r.isLt; omega⟩
        have hv1 := congrArg ZMod.val (show X d + (w - X) d = w d by simp only [Pi.sub_apply]; ring)
        rw [ZMod.val_add] at hv1
        rw [← Nat.cast_add, ← ZMod.natCast_mod, ← show B_pred r.val + 1 = p from (hrad.2.1 r).1, hv1]
      exact Prod.ext (hc ⟨2 * i.val, by have := i.isLt; omega⟩) (hc ⟨2 * i.val + 1, by have := i.isLt; omega⟩)
    have hσ_add : ∀ X i, (((σ_of X i).val + (σ_of (w - X) i).val : ℕ) : ZMod (m i)) = ((σ_of w i).val : ZMod (m i)) := fun X i => by
      set d : Fin 48 := ⟨32 + i.val, by have := i.isLt; omega⟩
      have hv1 := congrArg ZMod.val (show X d + (w - X) d = w d by simp only [Pi.sub_apply]; ring)
      rw [ZMod.val_add] at hv1; dsimp only [σ_of]
      rw [← ZMod.natCast_mod, ← show B_pred (32 + i.val) + 1 = m i from (hrad.2.2.1 i).1, hv1]
    have hsum_nc : Finset.univ.sum (fun X => W_mod i_s (X, w - X)) ≤
        (Set.ofPred fun xy : ((Fin 16 → ZMod p × ZMod p) × (∀ i, Fin (m i))) × ((Fin 16 → ZMod p × ZMod p) × (∀ i, Fin (m i))) =>
          xy.1.1 + xy.2.1 = u_of w ∧ (∀ i, (((xy.1.2 i).val + (xy.2.2 i).val : ℕ) : ZMod (m i)) = ((σ_of w i).val : ZMod (m i))) ∧
          ∀ i, PredStar i_s i (U xy.1.1 i - f_tr i (U xy.1.1)) (U xy.2.1 i - f_tr i (U xy.2.1)) (xy.1.2 i) (xy.2.2 i)).ncard := by
      set GX := Finset.univ.filter fun X => ∀ i, PredStar i_s i (U (u_of X) i - f_tr i (U (u_of X))) (U (u_of (w - X)) i - f_tr i (U (u_of (w - X)))) (σ_of X i) (σ_of (w - X) i)
      have hsc : Finset.univ.sum (fun X => W_mod i_s (X, w - X)) = GX.card := by
        dsimp only [W_mod, GX]; rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, smul_eq_mul, mul_one]
      rw [hsc, ← Set.ncard_coe_finset]
      refine Set.ncard_le_ncard_of_injOn (fun X => ((u_of X, σ_of X), (u_of (w - X), σ_of (w - X))))
        (fun X hX => ⟨hu_add X, hσ_add X, (Finset.mem_filter.mp hX).2⟩) fun X1 _ X2 _ heq => funext fun d => ZMod.val_injective _ ?_
      have hvc : ∀ (X : ∀ d : Fin 48, ZMod (B_pred d.val + 1)) (d1 d2 : Fin 48), d1 = d2 → (X d1).val = (X d2).val := by rintro _ _ _ rfl; rfl
      by_cases hd32 : d.val < 32
      · have hB := (hrad.2.1 ⟨d.val, hd32⟩).1
        have h1lt : (X1 d).val < p := by have := ZMod.val_lt (X1 d); dsimp only [B_pred] at *; omega
        have h2lt : (X2 d).val < p := by have := ZMod.val_lt (X2 d); dsimp only [B_pred] at *; omega
        set i : Fin 16 := ⟨d.val / 2, by omega⟩; have hui := congrFun (congrArg (fun p => p.1.1) heq) i
        rcases Nat.even_or_odd' d.val with ⟨k0, hk0 | hk0⟩
        · have hf := congrArg Prod.fst hui; dsimp only [u_of] at hf
          rw [hvc X1 _ d (Fin.ext (by dsimp only [i]; omega)), hvc X2 _ d (Fin.ext (by dsimp only [i]; omega))] at hf
          have hv' := congrArg ZMod.val hf; rwa [ZMod.val_natCast_of_lt h1lt, ZMod.val_natCast_of_lt h2lt] at hv'
        · have hs := congrArg Prod.snd hui; dsimp only [u_of] at hs
          rw [hvc X1 _ d (Fin.ext (by dsimp only [i]; omega)), hvc X2 _ d (Fin.ext (by dsimp only [i]; omega))] at hs
          have hv' := congrArg ZMod.val hs; rwa [ZMod.val_natCast_of_lt h1lt, ZMod.val_natCast_of_lt h2lt] at hv'
      · set i : Fin 16 := ⟨d.val - 32, by have := d.isLt; omega⟩
        have hσi := congrArg Fin.val (congrFun (congrArg (fun p => p.1.2) heq) i); dsimp only [σ_of] at hσi
        rwa [hvc X1 _ d (Fin.ext (by dsimp only [i]; omega)), hvc X2 _ d (Fin.ext (by dsimp only [i]; omega))] at hσi
    exact le_trans (by exact_mod_cast hsum_nc) (block48_prefix_count_bound p hp m hm U hU_bij hU_add f_tr hf_tr (PredStar i_s) (B_star i_s) hBnn hPub (u_of w) (fun i => ((σ_of w i).val : ZMod (m i))))
  -- Step 2: Activate a plane i_s for every non-boundary bad pair, then sum over i_s.
  set AllP := ((Finset.range Q ×ˢ Finset.range Q) ×ˢ (Finset.univ : Finset (Fin 2))).filter fun xye => xye.1.1 + xye.1.2 = v + xye.2.val * Q
  set NB := AllP.filter fun r => r.1.1 ∈ D ∧ r.1.2 ∈ D ∧ r.1.1 / q ≠ v / q ∧
    (∀ d : Fin 32, j_vec (r.1.1 % q) d ≠ j_vec ((v + r.2.val * Q) % q) d) ∧
    (∀ i : Fin 16, j_cls (r.1.1 % q) i ≠ j_cls ((v + r.2.val * Q) % q) i) ∧
    (τ₀ r.1.1 = τ₀ r.1.2 ∨ ∃ (x' y' : ℕ) (e' : Fin 2), x' ∈ D ∧ y' ∈ D ∧ x' + y' = v + e'.val * Q ∧ (x' ≠ r.1.1 ∨ y' ≠ r.1.2) ∧ τ₀ x' = τ₀ r.1.1)
  have hNB_nc : (Set.ofPred fun r : (ℕ × ℕ) × Fin 2 => r.1.1 ∈ D ∧ r.1.2 ∈ D ∧ r.1.1 + r.1.2 = v + r.2.val * Q ∧ r.1.1 / q ≠ v / q ∧
      (∀ d : Fin 32, j_vec (r.1.1 % q) d ≠ j_vec ((v + r.2.val * Q) % q) d) ∧
      (∀ i : Fin 16, j_cls (r.1.1 % q) i ≠ j_cls ((v + r.2.val * Q) % q) i) ∧
      (τ₀ r.1.1 = τ₀ r.1.2 ∨ ∃ (x' y' : ℕ) (e' : Fin 2), x' ∈ D ∧ y' ∈ D ∧ x' + y' = v + e'.val * Q ∧ (x' ≠ r.1.1 ∨ y' ≠ r.1.2) ∧ τ₀ x' = τ₀ r.1.1)).ncard = NB.card := by
    rw [← Set.ncard_coe_finset]; congr 1; ext r
    simp only [NB, AllP, Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_univ, and_true, Set.mem_ofPred]
    exact ⟨fun hr => ⟨⟨⟨((hD _).mp hr.1).1, ((hD _).mp hr.2.1).1⟩, hr.2.2.1⟩, hr.1, hr.2.1, hr.2.2.2⟩, fun hr => ⟨hr.2.1, hr.2.2.1, hr.1.2, hr.2.2.2⟩⟩
  have hNB_sum : NB.card ≤ Finset.univ.sum fun i_s : Fin 16 => AllP.sum fun xye => W_mod i_s (resMod (xye.1.1 % q), resMod (xye.1.2 % q)) := by
    rw [Finset.sum_comm]
    refine le_trans ?_ (Finset.sum_le_sum_of_subset (show NB ⊆ AllP from fun r hr => (Finset.mem_filter.mp hr).1))
    rw [show NB.card = NB.sum fun _ => 1 by rw [Finset.sum_const, smul_eq_mul, mul_one]]
    refine Finset.sum_le_sum fun r hr => ?_
    have hm1 := Finset.mem_filter.mp hr; have hsum := (Finset.mem_filter.mp hm1.1).2; have hm2 := hm1.2
    rcases block48_nonBoundary_activate_plane p hp m hm t z M C f hf q hq Q hQ U hU_bij hU_add f_tr hf_tr u_dig hu_dig j_vec hj_vec σ_dig hσ_dig j_cls hj_cls D0 hD0 D hD T₀ τ₀ hτ_fib v hv r.1.1 r.1.2 r.2 hm2.1 hm2.2.1 hsum hm2.2.2.1 hm2.2.2.2.1 hm2.2.2.2.2.1 hm2.2.2.2.2.2 with ⟨i_s, hmem, hbad⟩
    have hit : W_mod i_s (resMod (r.1.1 % q), resMod (r.1.2 % q)) = 1 := by
      dsimp only [W_mod]; refine ite_eq_left_iff.mpr fun h => absurd (fun i => ?_) h
      rw [hu_res, hu_res, hσ_res, hσ_res]; dsimp only [PredStar]
      by_cases hii : i = i_s; · subst hii; simp only [ite_true]; exact ⟨(hmem i).1, (hmem i).2, hbad⟩
      · simp only [hii, ite_false]; exact hmem i
    exact le_of_eq_of_le hit.symm (Finset.single_le_sum (f := fun j => W_mod j (resMod (r.1.1 % q), resMod (r.1.2 % q))) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i_s))
  -- Step 3: Apply filler smoothing + periodic lift upper bound to each plane i_s, then compare with δ/4.
  have hplane_ub : ∀ i_s : Fin 16, ((AllP.sum fun xye => W_mod i_s (resMod (xye.1.1 % q), resMod (xye.1.2 % q)) : ℕ) : ℝ) ≤
      ((Q / q + 2 : ℕ) : ℝ) * (((f + 1 : ℕ) : ℝ) ^ 48) * Finset.univ.prod (B_star i_s) := fun i_s => by
    have hUnn : 0 ≤ Finset.univ.prod (B_star i_s) := Finset.prod_nonneg fun j _ => by
      by_cases hji : j = i_s
      · simp only [hji, ite_true]; exact Nat.cast_nonneg _
      · simp only [hji, ite_false]; linarith [(hLU j).1, (hLU j).2]
    have hper := periodic_pairWeight_upper q hq_pos Q hQ (fun ab => W_mod i_s (resMod ab.1, resMod ab.2))
      ((((f + 1 : ℕ) : ℝ) ^ 48) * Finset.univ.prod (B_star i_s)) (mul_nonneg (by positivity) hUnn)
      (fun r hr => hFS.2 (W_mod i_s) _ hUnn (hW_ub i_s) r hr) v hv
    rw [mul_assoc]; exact hper
  have hUp : ∀ i, 0 < U_b i := fun i => lt_of_lt_of_le (hLU i).1 (hLU i).2
  have hUL1 : 1 ≤ Finset.univ.prod fun j : Fin 16 => U_b j / L j :=
    le_trans (by simp) (Finset.prod_le_prod₀ (fun _ _ => by norm_num) fun j _ => (one_le_div (hLU j).1).mpr (hLU j).2)
  have hBp : ∀ i_s : Fin 16, Finset.univ.prod (B_star i_s) = (((4 * k i_s + 12 : ℕ) : ℝ) / U_b i_s) * Finset.univ.prod U_b := fun i_s => by
    have hpe : (Finset.univ.erase i_s).prod (B_star i_s) = (Finset.univ.erase i_s).prod U_b :=
      Finset.prod_congr rfl fun j hj => by simp [B_star, (Finset.mem_erase.mp hj).1]
    rw [← Finset.mul_prod_erase Finset.univ (B_star i_s) (Finset.mem_univ i_s),
      ← Finset.mul_prod_erase Finset.univ U_b (Finset.mem_univ i_s),
      show B_star i_s i_s = ((4 * k i_s + 12 : ℕ) : ℝ) by simp [B_star], hpe]
    field_simp [(hUp i_s).ne']
  have hsumB : Finset.univ.sum (fun i_s : Fin 16 => Finset.univ.prod (B_star i_s)) ≤ (δ / 4) * Finset.univ.prod U_b := by
    have hsc : Finset.univ.sum (fun i : Fin 16 => ((4 * k i + 12 : ℕ) : ℝ) / U_b i) ≤ δ / 4 := by
      have hs := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 16))) fun i _ =>
        le_trans (div_le_div_of_nonneg_left (Nat.cast_nonneg (4 * k i + 12)) (hLU i).1 (hLU i).2)
          (le_mul_of_one_le_right (div_nonneg (Nat.cast_nonneg (4 * k i + 12)) (hLU i).1.le) hUL1)
      linarith
    rw [Finset.sum_congr rfl fun i _ => hBp i, ← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right hsc (Finset.prod_nonneg fun i _ => (hUp i).le)
  rw [hNB_nc]
  have hcast : ((NB.card : ℕ) : ℝ) ≤ Finset.univ.sum fun i_s : Fin 16 => ((AllP.sum fun xye => W_mod i_s (resMod (xye.1.1 % q), resMod (xye.1.2 % q)) : ℕ) : ℝ) := by
    simpa only [Nat.cast_sum] using (Nat.cast_le (α := ℝ)).mpr hNB_sum
  calc ((NB.card : ℕ) : ℝ)
      ≤ Finset.univ.sum fun i_s : Fin 16 => ((Q / q + 2 : ℕ) : ℝ) * (((f + 1 : ℕ) : ℝ) ^ 48) * Finset.univ.prod (B_star i_s) :=
        le_trans hcast (Finset.sum_le_sum fun i _ => hplane_ub i)
    _ = (((Q / q + 2 : ℕ) : ℝ) * (((f + 1 : ℕ) : ℝ) ^ 48)) * Finset.univ.sum fun i_s : Fin 16 => Finset.univ.prod (B_star i_s) := (Finset.mul_sum _ _ _).symm
    _ ≤ (((Q / q + 2 : ℕ) : ℝ) * (((f + 1 : ℕ) : ℝ) ^ 48)) * ((δ / 4) * Finset.univ.prod U_b) := mul_le_mul_of_nonneg_left hsumB (by positivity)
    _ = (δ / 4) * (((Q / q + 2 : ℕ) : ℝ) * (((f + 1 : ℕ) : ℝ) ^ 48) * Finset.univ.prod U_b) := by ring

/-- Proves the single-plane universal two-list coloring and collision bound (≤ 6 representations per
class pair and ≤ 4 k + 12 diagonal or colliding pairs), constructs the hierarchical 16-plane AP
realization with patch heights and colorings satisfying all flatness and tree-exponent budgets, and
establishes on the 48-digit class-buffered periodic lift the label count T₀ ≤ Q^(δ/2), labeled-tree
list count #{L₀ v : v < Q} ≤ Q^(δ/2), uniform multiplicity ≤ 2^49 * 6^16, and non-boundary collision
mass bound ≤ (δ/4) * (Q/q + 2) * (f + 1)^48 * ∏_i U_i. -/
theorem universal_multiPlane_color_and_tree :
    (∀ (m : ℕ), 2 ≤ m → ∀ (k : ℕ), 1 ≤ k → ∀ (ε : Fin m → ℤ), (∀ (s : Fin m), ε s = (1 : ℤ) ∨
      ε s = -(1 : ℤ)) → ∀ (t : ℕ), 1 ≤ t → ∀ (q : Fin m → ℕ), (∀ (s : Fin m), Nat.Prime (q s)) →
      (∀ (s : Fin m), ∀ (s' : Fin m), s ≠ s' → q s ≠ q s') → (∀ (s : Fin m), (t + Fin.val s) % q s = 0 ∧
      (t + Fin.val s) % (q s * q s) ≠ 0) → (∀ (s : Fin m), ∀ (s' : Fin m), s ≠ s' →
      (t + Fin.val s') % q s ≠ 0) → ∀ (b : ℕ), ∀ (n : Fin b → ℕ), (∀ (j : Fin b), 2 ≤ n j ∧
      (∀ (d : ℕ), 2 ≤ d → n j % (d * d) ≠ 0)) → (∀ (S : Finset (Fin b)), (∃ (j : Fin b), j ∈ S) →
      ∀ (r : ℕ), Finset.prod S n ≠ r ^ (2 : ℕ)) → (∀ (s : Fin m), ∀ (t' : Fin m), ∀ (s₀ : Fin m),
      ∀ (t₀ : Fin m), ε s * ε t' = ε s₀ * ε t₀ → ∃ (c : ℕ), ∃ (I : Finset (Fin b)), 1 ≤ c ∧
      c ^ (2 : ℕ) * ((t + Fin.val s) * (t + Fin.val t₀)) * Finset.prod I n =
      ((Finset.prod (Finset.univ : Finset (Fin m)) (fun (r : Fin m) =>
      t + Fin.val r)) ^ (2 : ℕ)) ^ (2 : ℕ) * ((t + Fin.val t') * (t + Fin.val s₀))) → (∀ (s₁ : Fin m),
      ∀ (s₂ : Fin m), ∀ (s₁' : Fin m), ∀ (s₂' : Fin m), s₁ ≠ s₂ → s₁' ≠ s₂' →
      (t + Fin.val s₂) * (t + Fin.val s₁') = (t + Fin.val s₂') * (t + Fin.val s₁) → s₁ = s₁' ∧
      s₂ = s₂') ∧ ∃ (C_col : ℝ), ∃ (p₀ : ℕ), (0 : ℝ) < C_col ∧ 3 * m ^ (7 : ℕ) ≤ p₀ ∧
      2 * (t + m) + 1 ≤ p₀ ∧ ∀ (p : ℕ), Nat.Prime p → p₀ ≤ p →
      (∀ (s : Fin m), jacobiSym (ZMod.val ((t + Fin.val s : ℕ) : ZMod p) : ℤ) p = ε s) → (∀ (j : Fin b),
      ∃ (r : ZMod p), r ^ (2 : ℕ) = (n j : ZMod p)) → ∃ (M : ℕ), ∃ (C : ZMod p → Fin M), 1 ≤ M ∧
      (M : ℝ) ≤ C_col * Real.rpow (p : ℝ) ((2 : ℝ) / ((k ^ (2 : ℕ) : ℕ) : ℝ)) ∧ ∀ (z : Fin m → Fin m →
      ZMod p), (∀ (s₁ : Fin m), ∀ (r₁ : Fin m), ∀ (s₂ : Fin m), ∀ (r₂ : Fin m), s₁ ≠ r₁ → s₂ ≠ r₂ →
      (s₁ ≠ s₂ ∨ r₁ ≠ r₂) → patchHeight m p z s₁ r₁ ≠ patchHeight m p z s₂ r₂) → (∀ (h : ZMod m),
      ∀ (s₁ : Fin m), ∀ (t₁ : Fin m), ∀ (r₁ : Fin m), ∀ (r₁' : Fin m), ∀ (s₂ : Fin m), ∀ (t₂ : Fin m),
      ∀ (r₂ : Fin m), ∀ (r₂' : Fin m), ((Fin.val s₁ + Fin.val t₁ : ℕ) : ZMod m) = h →
      ((Fin.val s₂ + Fin.val t₂ : ℕ) : ZMod m) = h → r₁ ≠ s₁ → r₁' ≠ t₁ → r₂ ≠ s₂ → r₂' ≠ t₂ →
      ¬ (t₁ = r₁ ∧ r₁' = s₁) → ¬ (t₂ = r₂ ∧ r₂' = s₂) → ¬ ((s₁ = s₂ ∧ r₁ = r₂) ∧ (t₁ = t₂ ∧
      r₁' = r₂')) → ¬ ((s₁ = t₂ ∧ r₁ = r₂') ∧ (t₁ = s₂ ∧ r₁' = r₂)) →
      patchHeight m p z s₁ r₁ + patchHeight m p z t₁ r₁' ≠ patchHeight m p z s₂ r₂ +
      patchHeight m p z t₂ r₂') → (∀ (h : ZMod m), ∀ (s₁ : Fin m), ∀ (t₁ : Fin m), ∀ (s₂ : Fin m),
      ∀ (t₂ : Fin m), ∀ (s₃ : Fin m), ∀ (t₃ : Fin m), ∀ (r₁ : Fin m), ∀ (r₂ : Fin m),
      ∀ (r₃ : Fin m), ((Fin.val s₁ + Fin.val t₁ : ℕ) : ZMod m) = h →
      ((Fin.val s₂ + Fin.val t₂ : ℕ) : ZMod m) = h → ((Fin.val s₃ + Fin.val t₃ : ℕ) : ZMod m) = h →
      s₁ ≠ s₂ → s₁ ≠ s₃ → s₂ ≠ s₃ → r₁ ≠ t₁ → r₂ ≠ t₂ → r₃ ≠ t₃ →
      (ZMod.inv p (((t : ℕ) : ZMod p) + (Fin.val s₂ : ZMod p)) - ZMod.inv p (((t : ℕ) : ZMod p) +
      (Fin.val s₃ : ZMod p))) * patchHeight m p z t₁ r₁ + (ZMod.inv p (((t : ℕ) : ZMod p) +
      (Fin.val s₃ : ZMod p)) - ZMod.inv p (((t : ℕ) : ZMod p) +
      (Fin.val s₁ : ZMod p))) * patchHeight m p z t₂ r₂ + (ZMod.inv p (((t : ℕ) : ZMod p) +
      (Fin.val s₁ : ZMod p)) - ZMod.inv p (((t : ℕ) : ZMod p) +
      (Fin.val s₂ : ZMod p))) * patchHeight m p z t₃ r₃ ≠ (0 : ZMod p)) → ∀ (a : ZMod p),
      ∀ (b₀ : ZMod p), ∀ (h : ZMod m), (∀ (s : Fin m), ∀ (s' : Fin m),
      ((Fin.val s + Fin.val s' : ℕ) : ZMod m) = h → Set.ncard (Set.ofPred (fun (r : Prod (Prod (ZMod p)
      (ZMod p)) (Prod (ZMod p) (ZMod p))) => Prod.fst r ∈ patchedClass m p ((t : ℕ) : ZMod p) z s ∧
      Prod.snd r ∈ patchedClass m p ((t : ℕ) : ZMod p) z s' ∧
      Prod.fst r + Prod.snd r = Prod.mk a b₀)) ≤ 6) ∧ Finset.sum (Finset.filter (fun (st : Prod (Fin m)
      (Fin m)) => ((Fin.val (Prod.fst st) + Fin.val (Prod.snd st) : ℕ) : ZMod m) =
      h) (Finset.univ : Finset (Prod (Fin m) (Fin m)))) (fun (st : Prod (Fin m) (Fin m)) =>
      Set.ncard (Set.ofPred (fun (r : Prod (Prod (ZMod p) (ZMod p)) (Prod (ZMod p) (ZMod p))) =>
      Prod.fst r ∈ patchedClass m p ((t : ℕ) : ZMod p) z (Prod.fst st) ∧
      Prod.snd r ∈ patchedClass m p ((t : ℕ) : ZMod p) z (Prod.snd st) ∧
      Prod.fst r + Prod.snd r = Prod.mk a b₀ ∧ (Prod.fst st = Prod.snd st ∨
      ∃ (st' : Prod (Fin m) (Fin m)), ((Fin.val (Prod.fst st') + Fin.val (Prod.snd st') : ℕ) : ZMod m) =
      h ∧ ∃ (r' : Prod (Prod (ZMod p) (ZMod p)) (Prod (ZMod p) (ZMod p))),
      Prod.fst r' ∈ patchedClass m p ((t : ℕ) : ZMod p) z (Prod.fst st') ∧
      Prod.snd r' ∈ patchedClass m p ((t : ℕ) : ZMod p) z (Prod.snd st') ∧
      Prod.fst r' + Prod.snd r' = Prod.mk a b₀ ∧ r' ≠ r ∧ Prod.fst st' = Prod.fst st ∧
      C (Prod.fst (Prod.fst r') * ZMod.inv p ((t + Fin.val (Prod.fst st') : ℕ) : ZMod p)) =
      C (Prod.fst (Prod.fst r) * ZMod.inv p ((t + Fin.val (Prod.fst st) : ℕ) : ZMod p)))))) ≤
      4 * k + 12) ∧ (∀ (δ : ℝ), (0 : ℝ) < δ → δ < (1 : ℝ) / (2 : ℝ) → ∃ (m : Fin 16 → ℕ),
      ∃ (k : Fin 16 → ℕ), ∃ (t : Fin 16 → ℕ), ∃ (a₀ : ℕ), ∃ (M₀ : ℕ), ∃ (C_m : ℝ), ∃ (N_m : ℕ),
      ∃ (C_col : Fin 16 → ℝ), ∃ (p₀ : ℕ), ∃ (z : ∀ (p : ℕ), ∀ (i : Fin 16), Fin (m i) → Fin (m i) →
      ZMod p), ∃ (M : ℕ → Fin 16 → ℕ), ∃ (C : ∀ (p : ℕ), ∀ (i : Fin 16), ZMod p →
      Fin (M p i)), (∀ (i : Fin 16), 2 ≤ m i ∧ k i = Nat.ceil (Real.rpow ((m i : ℕ) : ℝ) ((3 : ℝ) /
      (4 : ℝ))) ∧ 1 ≤ t i ∧ (0 : ℝ) < C_col i ∧ 3 * (m i) ^ (7 : ℕ) ≤ p₀ ∧ 2 * (t i + m i) + 1 ≤ p₀) ∧
      1 ≤ M₀ ∧ M₀ % 8 = 0 ∧ Nat.Coprime a₀ M₀ ∧ (1 : ℝ) < C_m ∧ (∀ (N : ℕ), N_m ≤ N →
      ∃ (p : ℕ), Nat.Prime p ∧ Nat.ModEq M₀ p a₀ ∧ N < p ∧ (p : ℝ) ≤ C_m * (N : ℝ) ∧ p₀ ≤ p) ∧
      ∀ (L : Fin 16 → ℝ), (∀ (i : Fin 16), L i = ((m i : ℕ) : ℝ) - ((8 : ℝ) * Real.sqrt
      (((m i : ℕ) : ℝ) * Real.log ((m i : ℕ) : ℝ)) + (6 : ℝ))) → ∀ (U_b : Fin 16 →
      ℝ), (∀ (i : Fin 16), U_b i = ((m i : ℕ) : ℝ) + ((8 : ℝ) * Real.sqrt (((m i : ℕ) : ℝ) * Real.log
      ((m i : ℕ) : ℝ)) + (6 : ℝ))) → ∀ (N_nd : Fin 16 → ℕ), (∀ (i : Fin 16), N_nd i =
      (2 : ℕ) ^ (50 : ℕ) * Finset.prod (Finset.filter (fun (j : Fin 16) => Fin.val j ≤
      Fin.val i) (Finset.univ : Finset (Fin 16))) (fun (j : Fin 16) => (2 : ℕ) * m j)) →
      (∀ (i : Fin 16), (0 : ℝ) < L i) ∧ Finset.prod (Finset.univ : Finset (Fin 16)) (fun (i : Fin 16) =>
      U_b i / L i) ≤ (1 : ℝ) + δ / (20 : ℝ) ∧ Finset.sum (Finset.univ : Finset (Fin 16)) (fun
      (i : Fin 16) => (((4 * k i + 12 : ℕ) : ℝ) / L i) * Finset.prod (Finset.univ : Finset (Fin 16))
      (fun (j : Fin 16) => U_b j / L j)) ≤ δ / (20 : ℝ) ∧
      Finset.sum (Finset.univ : Finset (Fin 16)) (fun (i : Fin 16) =>
      (((2 * N_nd i : ℕ) : ℝ) / (((k i) ^ (2 : ℕ) : ℕ) : ℝ))) ≤ δ / (4 : ℝ) ∧ (∀ (p : ℕ), Nat.Prime p →
      Nat.ModEq M₀ p a₀ → p₀ ≤ p → ∀ (i : Fin 16), (∀ (s : Fin (m i)),
      Set.ncard (patchedClass (m i) p ((t i : ℕ) : ZMod p) (z p i) s) = p + m i - 2) ∧
      (∀ (s : Fin (m i)), ∀ (s' : Fin (m i)), s ≠ s' → ∀ (q₀ : Prod (ZMod p) (ZMod p)),
      ¬ (q₀ ∈ patchedClass (m i) p ((t i : ℕ) : ZMod p) (z p i) s ∧
      q₀ ∈ patchedClass (m i) p ((t i : ℕ) : ZMod p) (z p i) s')) ∧ (∀ (α : ZMod p), ∀ (β : ZMod p),
      ∀ (γ : ZMod p), (α ≠ (0 : ZMod p) ∨ β ≠ (0 : ZMod p)) →
      Set.ncard (Set.ofPred (fun (q₀ : Prod (ZMod p) (ZMod p)) => α * Prod.fst q₀ + β * Prod.snd q₀ =
      γ ∧ (∃ (s : Fin (m i)), q₀ ∈ patchedClass (m i) p ((t i : ℕ) : ZMod p) (z p i) s))) ≤
      m i * (m i + 1)) ∧ (∀ (a : ZMod p), ∀ (b₀ : ZMod p),
      ∀ (h : ZMod (m i)), L i ≤ ((Finset.sum (Finset.filter (fun (st : Prod (Fin (m i)) (Fin (m i))) =>
      ((Fin.val (Prod.fst st) + Fin.val (Prod.snd st) : ℕ) : ZMod (m i)) =
      h) (Finset.univ : Finset (Prod (Fin (m i)) (Fin (m i))))) (fun (st : Prod (Fin (m i)) (Fin
      (m i))) => Set.ncard (Set.ofPred (fun (r : Prod (Prod (ZMod p) (ZMod p)) (Prod (ZMod p)
      (ZMod p))) => Prod.fst r ∈ patchedClass (m i) p ((t i : ℕ) : ZMod p) (z p i) (Prod.fst st) ∧
      Prod.snd r ∈ patchedClass (m i) p ((t i : ℕ) : ZMod p) (z p i) (Prod.snd st) ∧
      Prod.fst r + Prod.snd r = Prod.mk a b₀))) : ℕ) : ℝ) ∧
      ((Finset.sum (Finset.filter (fun (st : Prod (Fin (m i)) (Fin (m i))) =>
      ((Fin.val (Prod.fst st) + Fin.val (Prod.snd st) : ℕ) : ZMod (m i)) =
      h) (Finset.univ : Finset (Prod (Fin (m i)) (Fin (m i))))) (fun (st : Prod (Fin (m i)) (Fin
      (m i))) => Set.ncard (Set.ofPred (fun (r : Prod (Prod (ZMod p) (ZMod p)) (Prod (ZMod p)
      (ZMod p))) => Prod.fst r ∈ patchedClass (m i) p ((t i : ℕ) : ZMod p) (z p i) (Prod.fst st) ∧
      Prod.snd r ∈ patchedClass (m i) p ((t i : ℕ) : ZMod p) (z p i) (Prod.snd st) ∧
      Prod.fst r + Prod.snd r = Prod.mk a b₀))) : ℕ) : ℝ) ≤ U_b i) ∧ 1 ≤ M p i ∧
      ((M p i : ℕ) : ℝ) ≤ C_col i * Real.rpow (p : ℝ) ((2 : ℝ) / (((k i) ^ (2 : ℕ) : ℕ) : ℝ)) ∧
      (∀ (a : ZMod p), ∀ (b₀ : ZMod p), ∀ (h : ZMod (m i)), (∀ (s : Fin (m i)),
      ∀ (s' : Fin (m i)), ((Fin.val s + Fin.val s' : ℕ) : ZMod (m i)) = h →
      Set.ncard (Set.ofPred (fun (r : Prod (Prod (ZMod p) (ZMod p)) (Prod (ZMod p) (ZMod p))) =>
      Prod.fst r ∈ patchedClass (m i) p ((t i : ℕ) : ZMod p) (z p i) s ∧
      Prod.snd r ∈ patchedClass (m i) p ((t i : ℕ) : ZMod p) (z p i) s' ∧
      Prod.fst r + Prod.snd r = Prod.mk a b₀)) ≤ 6) ∧ Finset.sum (Finset.filter (fun (st : Prod (Fin
      (m i)) (Fin (m i))) => ((Fin.val (Prod.fst st) + Fin.val (Prod.snd st) : ℕ) : ZMod (m i)) =
      h) (Finset.univ : Finset (Prod (Fin (m i)) (Fin (m i))))) (fun (st : Prod (Fin (m i)) (Fin
      (m i))) => Set.ncard (Set.ofPred (fun (r : Prod (Prod (ZMod p) (ZMod p)) (Prod (ZMod p)
      (ZMod p))) => Prod.fst r ∈ patchedClass (m i) p ((t i : ℕ) : ZMod p) (z p i) (Prod.fst st) ∧
      Prod.snd r ∈ patchedClass (m i) p ((t i : ℕ) : ZMod p) (z p i) (Prod.snd st) ∧
      Prod.fst r + Prod.snd r = Prod.mk a b₀ ∧ (Prod.fst st = Prod.snd st ∨
      ∃ (st' : Prod (Fin (m i)) (Fin (m i))), ((Fin.val (Prod.fst st') + Fin.val
      (Prod.snd st') : ℕ) : ZMod (m i)) = h ∧ ∃ (r' : Prod (Prod (ZMod p) (ZMod p)) (Prod (ZMod p)
      (ZMod p))), Prod.fst r' ∈ patchedClass (m i) p ((t i : ℕ) : ZMod p) (z p i) (Prod.fst st') ∧
      Prod.snd r' ∈ patchedClass (m i) p ((t i : ℕ) : ZMod p) (z p i) (Prod.snd st') ∧
      Prod.fst r' + Prod.snd r' = Prod.mk a b₀ ∧ r' ≠ r ∧ Prod.fst st' = Prod.fst st ∧
      C p i (Prod.fst (Prod.fst r') * ZMod.inv p ((t i + Fin.val (Prod.fst st') : ℕ) : ZMod p)) =
      C p i (Prod.fst (Prod.fst r) * ZMod.inv p ((t i + Fin.val (Prod.fst st) : ℕ) : ZMod p)))))) ≤
      4 * k i + 12)) ∧ (∀ (f : ℕ), 2 ≤ f → ∀ (K_min : ℕ), 1 ≤ K_min → ∀ (K_max : ℕ), K_min ≤ K_max →
      ∃ (Q₀ : ℕ), ∀ (p : ℕ), Nat.Prime p → Nat.ModEq M₀ p a₀ → p₀ ≤ p →
      ∀ (q : ℕ), q = (p * f) ^ (32 : ℕ) * Finset.prod (Finset.univ : Finset (Fin 16)) (fun
      (i : Fin 16) => m i * f) → ∀ (Q : ℕ), Q₀ ≤ Q → K_min ≤ Q / q → Q / q ≤ K_max → ∀ (U : (Fin 16 →
      Prod (ZMod p) (ZMod p)) → (Fin 16 → Prod (ZMod p) (ZMod p))), Function.Bijective U →
      (∀ (v₁ : Fin 16 → Prod (ZMod p) (ZMod p)), ∀ (v₂ : Fin 16 →
      Prod (ZMod p) (ZMod p)), U (v₁ + v₂) = U v₁ + U v₂) → ∀ (f_tr : Fin 16 → (Fin 16 →
      Prod (ZMod p) (ZMod p)) → Prod (ZMod p) (ZMod p)), (∀ (i : Fin 16), ∀ (x : Fin 16 →
      Prod (ZMod p) (ZMod p)), ∀ (y : Fin 16 → Prod (ZMod p) (ZMod p)), (∀ (j : Fin 16),
      Fin.val j < Fin.val i → x j = y j) → f_tr i x = f_tr i y) → ∀ (u_dig : ℕ → Fin 16 →
      Prod (ZMod p) (ZMod p)), (∀ (a : ℕ), ∀ (i : Fin 16), u_dig a i =
      Prod.mk (((a / (p * f) ^ (2 * Fin.val i)) % p : ℕ) : ZMod p) (((a / (p * f) ^
      (2 * Fin.val i + 1)) % p : ℕ) : ZMod p)) → ∀ (j_vec : ℕ → Fin 32 → ℕ), (∀ (a : ℕ),
      ∀ (r : Fin 32), j_vec a r = ((a / (p * f) ^ (Fin.val r)) % (p * f)) / p) → ∀ (σ_dig : ℕ →
      ∀ (i : Fin 16), Fin (m i)), (∀ (a : ℕ), ∀ (i : Fin 16), Fin.val (σ_dig a i) =
      ((a / ((p * f) ^ (32 : ℕ) * Finset.prod (Finset.filter (fun (j : Fin 16) =>
      Fin.val j < Fin.val i) (Finset.univ : Finset (Fin 16))) (fun (j : Fin 16) =>
      m j * f))) % (m i * f)) % m i) → ∀ (j_cls : ℕ → Fin 16 → ℕ), (∀ (a : ℕ),
      ∀ (i : Fin 16), j_cls a i = ((a / ((p * f) ^ (32 : ℕ) * Finset.prod (Finset.filter (fun
      (j : Fin 16) => Fin.val j < Fin.val i) (Finset.univ : Finset (Fin 16))) (fun (j : Fin 16) =>
      m j * f))) % (m i * f)) / m i) → ∀ (D0 : Set ℕ), (∀ (a : ℕ), a ∈ D0 ↔ a < q ∧
      ∀ (i : Fin 16), (U (u_dig a)) i - f_tr i (U (u_dig a)) ∈ patchedClass (m i) p ((t i : ℕ) : ZMod p)
      (z p i) (σ_dig a i)) → ∀ (D : Set ℕ), (∀ (x : ℕ), x ∈ D ↔ x < Q ∧ x % q ∈ D0) → ∃ (T₀ : ℕ),
      ∃ (τ₀ : ℕ → Fin T₀), T₀ = (K_max + 1) * 2 * f ^ (48 : ℕ) * Finset.prod (Finset.univ : Finset
      (Fin 16)) m * Finset.prod (Finset.univ : Finset (Fin 16)) (M p) ∧ 1 ≤ T₀ ∧
      (T₀ : ℝ) ≤ Real.rpow (Q : ℝ) (δ / (2 : ℝ)) ∧ (∀ (x : ℕ), x < Q → ∀ (y : ℕ), y < Q → (τ₀ x = τ₀ y ↔
      x / q = y / q ∧ decide (Q ≤ 2 * x) = decide (Q ≤ 2 * y) ∧
      (∀ (r : Fin 32), j_vec (x % q) r = j_vec (y % q) r) ∧
      (∀ (i : Fin 16), j_cls (x % q) i = j_cls (y % q) i) ∧
      (∀ (i : Fin 16), σ_dig (x % q) i = σ_dig (y % q) i) ∧
      (∀ (i : Fin 16), C p i (Prod.fst ((U (u_dig (x % q))) i - f_tr i (U (u_dig (x % q)))) * ZMod.inv p
      ((t i + Fin.val (σ_dig (x % q) i) : ℕ) : ZMod p)) =
      C p i (Prod.fst ((U (u_dig (y % q))) i - f_tr i (U (u_dig (y % q)))) * ZMod.inv p ((t i + Fin.val
      (σ_dig (y % q) i) : ℕ) : ZMod p))))) ∧ ∀ (L₀ : ℕ → Fin T₀ → Fin T₀ → Fin 2 → ℕ), (∀ (v : ℕ),
      ∀ (ℓ₁ : Fin T₀), ∀ (ℓ₂ : Fin T₀), ∀ (e : Fin 2), L₀ v ℓ₁ ℓ₂ e =
      Set.ncard (Set.ofPred (fun (xy : Prod ℕ ℕ) => Prod.fst xy ∈ D ∧ Prod.snd xy ∈ D ∧
      Prod.fst xy + Prod.snd xy = v + Fin.val e * Q ∧ τ₀ (Prod.fst xy) = ℓ₁ ∧ τ₀ (Prod.snd xy) = ℓ₂))) →
      (Set.ncard (Set.ofPred (fun (g : Fin T₀ → Fin T₀ → Fin 2 → ℕ) => ∃ (v : ℕ), v < Q ∧
      g = L₀ v)) : ℝ) ≤ Real.rpow (Q : ℝ) (δ / (2 : ℝ)) ∧ (∀ (v : ℕ), v < Q →
      ∀ (ℓ : Fin T₀), Finset.sum (Finset.univ : Finset (Fin T₀)) (fun (ℓ' : Fin T₀) =>
      Finset.sum (Finset.univ : Finset (Fin 2)) (fun (e : Fin 2) => L₀ v ℓ ℓ' e)) ≤
      (2 : ℕ) ^ (49 : ℕ) * (6 : ℕ) ^ (16 : ℕ)) ∧ (∀ (v : ℕ), v < Q →
      (Set.ncard (Set.ofPred (fun (r : Prod (Prod ℕ ℕ) (Fin 2)) => Prod.fst (Prod.fst r) ∈ D ∧
      Prod.snd (Prod.fst r) ∈ D ∧ Prod.fst (Prod.fst r) + Prod.snd (Prod.fst r) =
      v + Fin.val (Prod.snd r) * Q ∧ Prod.fst (Prod.fst r) / q ≠ v / q ∧
      (∀ (d : Fin 32), j_vec (Prod.fst (Prod.fst r) % q) d ≠ j_vec ((v + Fin.val
      (Prod.snd r) * Q) % q) d) ∧ (∀ (i : Fin 16), j_cls (Prod.fst (Prod.fst r) % q) i ≠ j_cls
      ((v + Fin.val (Prod.snd r) * Q) % q) i) ∧ (τ₀ (Prod.fst (Prod.fst r)) =
      τ₀ (Prod.snd (Prod.fst r)) ∨ ∃ (x' : ℕ), ∃ (y' : ℕ), ∃ (e' : Fin 2), x' ∈ D ∧ y' ∈ D ∧
      x' + y' = v + Fin.val e' * Q ∧ (x' ≠ Prod.fst (Prod.fst r) ∨ y' ≠ Prod.snd (Prod.fst r)) ∧
      τ₀ x' = τ₀ (Prod.fst (Prod.fst r))))) : ℝ) ≤ (δ / (4 : ℝ)) * (((Q / q + 2 : ℕ) : ℝ) *
      (((f + 1 : ℕ) : ℝ) ^ (48 : ℕ)) * Finset.prod (Finset.univ : Finset (Fin 16)) U_b)))) := by
  refine ⟨singlePlane_collision_bound, fun δ hδ_pos hδ_lt => ?_⟩
  rcases multiPlane_ap_color_realization δ hδ_pos hδ_lt with
    ⟨m, k, t, a₀, M₀, C_m, N_m, C_col, p₀, z, M, C, hpms, hM0, hM8, hcop, hCm, hAP, hp2⟩
  refine ⟨m, k, t, a₀, M₀, C_m, N_m, C_col, p₀, z, M, C, hpms, hM0, hM8, hcop, hCm, hAP, fun L hL U_b hU N_nd hN => ?_⟩
  rcases hp2 L hL U_b hU N_nd hN with ⟨hLU, hprodUL, hcolB, htreeB, hpp_all⟩
  refine ⟨fun i => (hLU i).1, hprodUL, hcolB, htreeB, hpp_all, fun f hf K_min hKmin K_max hKmax => ?_⟩
  -- Define Q₀ depending only on δ, m, C_col, N_nd, f, K_max.
  set C_lab : ℝ := (((K_max + 1) * 2 * f ^ 48 * Finset.univ.prod m : ℕ) : ℝ) * Finset.univ.prod C_col
  set C_tree : ℝ := (((2 * K_max + 2) ^ 2 * f ^ 96 * (2 ^ 48 * 3 ^ 192) ^ (N_nd (Fin.last 15) / 2) : ℕ) : ℝ) *
    Finset.univ.prod fun i : Fin 16 => (((2 * m i ^ 2) ^ (N_nd i / 2) : ℕ) : ℝ) * C_col i ^ N_nd i
  set B_c : ℝ := max C_lab C_tree + 1
  set Q₀ : ℕ := Nat.ceil (B_c ^ ((4 : ℝ) / δ)) + 1
  have hB1 : 1 ≤ B_c := by
    have : 0 ≤ C_lab := mul_nonneg (Nat.cast_nonneg _) (Finset.prod_nonneg fun i _ => (hpms i).2.2.2.1.le)
    linarith [le_max_left C_lab C_tree]
  refine ⟨Q₀, fun p hp hp_mod hp_ge q hq Q hQ_ge hQ_min hQ_max U hU_bij hU_add f_tr hf_tr u_dig hu_dig j_vec hj_vec σ_dig hσ_dig j_cls hj_cls D0 hD0 D hD => ?_⟩
  have hpp := hpp_all p hp hp_mod hp_ge
  have hm_p : ∀ i, 0 < m i := fun i => by have := (hpms i).1; omega
  have hq_ge_p : p ≤ q := by
    rw [hq]
    have h1 : p ≤ (p * f) ^ 32 := le_trans (Nat.le_mul_of_pos_right p (by omega)) (Nat.le_self_pow (by omega) _)
    exact le_trans (by omega : p ≤ p * 1) (Nat.mul_le_mul h1 (Finset.prod_pos fun i _ => Nat.mul_pos (hm_p i) (by omega)))
  have hq_pos : 0 < q := lt_of_lt_of_le hp.pos hq_ge_p
  have hq_le_Q : q ≤ Q := by have := Nat.div_add_mod Q q; have := Nat.mul_le_mul_left q (le_trans hKmin hQ_min); omega
  have hp_le_Q : p ≤ Q := le_trans hq_ge_p hq_le_Q
  have hQ_pos : 1 ≤ Q := le_trans hp.pos hp_le_Q
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ_pos
  have hpr : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  -- Bound B_c ≤ Q^(δ/4) and p^(δ/4) ≤ Q^(δ/4).
  have hBQ : B_c ≤ (Q : ℝ) ^ (δ / 4) := by
    have hQg : B_c ^ ((4 : ℝ) / δ) ≤ Q := le_trans (Nat.le_ceil _) (by exact_mod_cast (by dsimp only [Q₀] at hQ_ge; omega : Nat.ceil (B_c ^ ((4 : ℝ) / δ)) ≤ Q))
    have hp' := Real.rpow_le_rpow (Real.rpow_nonneg (by linarith) _) hQg (by linarith : (0 : ℝ) ≤ δ / 4)
    rw [← Real.rpow_mul (by linarith), show (4 : ℝ) / δ * (δ / 4) = 1 by field_simp [hδ_pos.ne'], Real.rpow_one] at hp'; exact hp'
  have hpQ : (p : ℝ) ^ (δ / 4) ≤ (Q : ℝ) ^ (δ / 4) := Real.rpow_le_rpow hpr.le (by exact_mod_cast hp_le_Q) (by linarith)
  have hQmul : (Q : ℝ) ^ (δ / 4) * (Q : ℝ) ^ (δ / 4) = (Q : ℝ) ^ (δ / 2) := by rw [← Real.rpow_add hQr]; congr 1; ring
  -- Construct base label space Fin T₀ and label map τ₀.
  set T₀ := (K_max + 1) * 2 * f ^ 48 * Finset.univ.prod m * Finset.univ.prod (M p)
  have hT0_1 : 1 ≤ T₀ := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) (by norm_num)) (pow_pos (by omega) 48))
    (Finset.prod_pos fun i _ => hm_p i)) (Finset.prod_pos fun i _ => (hpp i).2.2.2.2.1)
  let LTup := Fin (K_max + 1) × Bool × (Fin 32 → Fin f) × (Fin 16 → Fin f) × (∀ i, Fin (m i)) × (∀ i, Fin (M p i))
  have hcL : Fintype.card LTup = T₀ := by dsimp only [LTup, T₀]; simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_pi, Fintype.card_fin, Finset.prod_const, Finset.card_univ]; ring
  let eLab : LTup ≃ Fin T₀ := Fintype.equivFinOfCardEq hcL
  have hjv : ∀ a r, j_vec a r < f := fun a r => by rw [hj_vec]; exact Nat.div_lt_of_lt_mul (Nat.mod_lt _ (Nat.mul_pos hp.pos (by omega)))
  have hjc : ∀ a i, j_cls a i < f := fun a i => by rw [hj_cls]; exact Nat.div_lt_of_lt_mul (Nat.mod_lt _ (Nat.mul_pos (hm_p i) (by omega)))
  let tupOf (x : ℕ) (hx : x < Q) : LTup :=
    (⟨x / q, by have := Nat.div_le_div_right (c := q) hx.le; omega⟩, decide (Q ≤ 2 * x),
      fun r => ⟨j_vec (x % q) r, hjv _ r⟩, fun i => ⟨j_cls (x % q) i, hjc _ i⟩, σ_dig (x % q),
      fun i => C p i ((U (u_dig (x % q)) i - f_tr i (U (u_dig (x % q)))).1 * ZMod.inv p ((t i + (σ_dig (x % q) i).val : ℕ) : ZMod p)))
  let τ₀ (x : ℕ) : Fin T₀ := if hx : x < Q then eLab (tupOf x hx) else ⟨0, hT0_1⟩
  -- Part 3a: T₀ ≤ Q^(δ/2).
  have hT0_le : (T₀ : ℝ) ≤ (Q : ℝ) ^ (δ / 2) := by
    have hse : Finset.univ.sum (fun i : Fin 16 => (2 : ℝ) / (((k i) ^ 2 : ℕ) : ℝ)) ≤ δ / 4 := le_trans
      (Finset.sum_le_sum fun i _ => div_le_div_of_nonneg_right (by
        have hN1 : 1 ≤ N_nd i := by rw [hN i]; exact Nat.mul_pos (pow_pos (by norm_num) 50) (Finset.prod_pos fun j _ => Nat.mul_pos (by norm_num) (hm_p j))
        exact_mod_cast (by omega : 2 ≤ 2 * N_nd i)) (Nat.cast_nonneg _)) htreeB
    have hpM : Finset.univ.prod (fun i : Fin 16 => (M p i : ℝ)) ≤ Finset.univ.prod C_col * (p : ℝ) ^ (δ / 4) := by
      have h1 : Finset.univ.prod (fun i : Fin 16 => (M p i : ℝ)) ≤ Finset.univ.prod fun i : Fin 16 => C_col i * (p : ℝ) ^ ((2 : ℝ) / (((k i) ^ 2 : ℕ) : ℝ)) :=
        Finset.prod_le_prod₀ (fun i _ => Nat.cast_nonneg _) (fun i _ => (hpp i).2.2.2.2.2.1)
      rw [Finset.prod_mul_distrib, ← Real.rpow_sum_of_pos hpr] at h1
      exact le_trans h1 (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hp1 hse) (Finset.prod_nonneg fun i _ => (hpms i).2.2.2.1.le))
    have hCl : C_lab ≤ (Q : ℝ) ^ (δ / 4) := le_trans (by linarith [le_max_left C_lab C_tree]) hBQ
    calc (T₀ : ℝ) = (((K_max + 1) * 2 * f ^ 48 * Finset.univ.prod m : ℕ) : ℝ) * Finset.univ.prod (fun i => (M p i : ℝ)) := by dsimp only [T₀]; rw [Nat.cast_mul, Nat.cast_prod]
      _ ≤ (((K_max + 1) * 2 * f ^ 48 * Finset.univ.prod m : ℕ) : ℝ) * (Finset.univ.prod C_col * (p : ℝ) ^ (δ / 4)) := mul_le_mul_of_nonneg_left hpM (Nat.cast_nonneg _)
      _ = C_lab * (p : ℝ) ^ (δ / 4) := by dsimp only [C_lab]; ring
      _ ≤ (Q : ℝ) ^ (δ / 4) * (Q : ℝ) ^ (δ / 4) := mul_le_mul hCl hpQ (Real.rpow_nonneg hpr.le _) (Real.rpow_nonneg hQr.le _)
      _ = (Q : ℝ) ^ (δ / 2) := hQmul
  -- Fiber characterization of τ₀.
  have hτ_iff : ∀ x < Q, ∀ y < Q, τ₀ x = τ₀ y ↔ x / q = y / q ∧ decide (Q ≤ 2 * x) = decide (Q ≤ 2 * y) ∧
      (∀ r, j_vec (x % q) r = j_vec (y % q) r) ∧ (∀ i, j_cls (x % q) i = j_cls (y % q) i) ∧ (∀ i, σ_dig (x % q) i = σ_dig (y % q) i) ∧
      ∀ i, C p i ((U (u_dig (x % q)) i - f_tr i (U (u_dig (x % q)))).1 * ZMod.inv p ((t i + (σ_dig (x % q) i).val : ℕ) : ZMod p)) =
        C p i ((U (u_dig (y % q)) i - f_tr i (U (u_dig (y % q)))).1 * ZMod.inv p ((t i + (σ_dig (y % q) i).val : ℕ) : ZMod p)) := fun x hx y hy => by
    dsimp only [τ₀]; simp only [hx, hy, dite_true, eLab.apply_eq_iff_eq]; dsimp only [tupOf]
    exact ⟨fun heq => ⟨congrArg (fun a => a.1.val) heq, congrArg (fun a => a.2.1) heq, fun r => congrArg (fun a => (a.2.2.1 r).val) heq,
        fun i => congrArg (fun a => (a.2.2.2.1 i).val) heq, fun i => congrFun (congrArg (fun a => a.2.2.2.2.1) heq) i, fun i => congrFun (congrArg (fun a => a.2.2.2.2.2) heq) i⟩,
      fun ⟨h1, h2, h3, h4, h5, h6⟩ => Prod.ext (Fin.ext h1) (Prod.ext h2 (Prod.ext (funext fun r => Fin.ext (h3 r))
        (Prod.ext (funext fun i => Fin.ext (h4 i)) (Prod.ext (funext h5) (funext h6)))))⟩
  refine ⟨T₀, τ₀, rfl, hT0_1, hT0_le, hτ_iff, fun L₀ hL₀ => ⟨?_, ?_, ?_⟩⟩
  · -- Part 3b: #{L₀ v : v < Q} ≤ Q^(δ/2).
    have hfan : ∀ i a b₀ h, (Finset.univ.filter fun st : Fin (m i) × Fin (m i) => ((st.1.val + st.2.val : ℕ) : ZMod (m i)) = h).sum
        (fun st => (Set.ofPred fun r : (ZMod p × ZMod p) × (ZMod p × ZMod p) => r.1 ∈ patchedClass (m i) p (t i : ZMod p) (z p i) st.1 ∧
          r.2 ∈ patchedClass (m i) p (t i : ZMod p) (z p i) st.2 ∧ r.1 + r.2 = (a, b₀)).ncard) ≤ 2 * m i := fun i a b₀ h => by
      have h1 := ((hpp i).2.2.2.1 a b₀ h).2; have h2 : U_b i ≤ ((2 * m i : ℕ) : ℝ) := by have := (hLU i).2; rw [Nat.cast_mul, Nat.cast_ofNat]; linarith
      exact_mod_cast le_trans h1 h2
    have htn := block48_labeledTree_list_count p hp m (fun i => (hpms i).1) t f hf K_max q hq Q hQ_pos hQ_max
      U hU_bij hU_add f_tr hf_tr u_dig hu_dig j_vec hj_vec σ_dig hσ_dig j_cls hj_cls (z p) (M p) (fun i => (hpp i).2.2.2.2.1) (C p) hfan D0 hD0 D hD T₀ τ₀ hτ_iff L₀ hL₀ N_nd hN
    have hpMN : Finset.univ.prod (fun i : Fin 16 => (((2 * m i ^ 2) ^ (N_nd i / 2) * M p i ^ N_nd i : ℕ) : ℝ)) ≤
        Finset.univ.prod (fun i : Fin 16 => (((2 * m i ^ 2) ^ (N_nd i / 2) : ℕ) : ℝ) * C_col i ^ N_nd i) * (p : ℝ) ^ (δ / 4) := by
      have ht : ∀ i : Fin 16, (((2 * m i ^ 2) ^ (N_nd i / 2) * M p i ^ N_nd i : ℕ) : ℝ) ≤
          ((((2 * m i ^ 2) ^ (N_nd i / 2) : ℕ) : ℝ) * C_col i ^ N_nd i) * (p : ℝ) ^ (((2 * N_nd i : ℕ) : ℝ) / (((k i) ^ 2 : ℕ) : ℝ)) := fun i => by
        have hMi : (M p i : ℝ) ≤ C_col i * (p : ℝ) ^ ((2 : ℝ) / (((k i) ^ 2 : ℕ) : ℝ)) := (hpp i).2.2.2.2.2.1
        have hp1' := pow_le_pow_left₀ (Nat.cast_nonneg _) hMi (N_nd i)
        have hrid : ((p : ℝ) ^ ((2 : ℝ) / (((k i) ^ 2 : ℕ) : ℝ))) ^ N_nd i = (p : ℝ) ^ (((2 * N_nd i : ℕ) : ℝ) / (((k i) ^ 2 : ℕ) : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hpr.le]; congr 1; push_cast; ring
        rw [mul_pow, hrid] at hp1'
        calc (((2 * m i ^ 2) ^ (N_nd i / 2) * M p i ^ N_nd i : ℕ) : ℝ)
            = (((2 * m i ^ 2) ^ (N_nd i / 2) : ℕ) : ℝ) * (M p i : ℝ) ^ N_nd i := by rw [Nat.cast_mul]; congr 1; exact Nat.cast_pow _ _
          _ ≤ (((2 * m i ^ 2) ^ (N_nd i / 2) : ℕ) : ℝ) * (C_col i ^ N_nd i * (p : ℝ) ^ (((2 * N_nd i : ℕ) : ℝ) / (((k i) ^ 2 : ℕ) : ℝ))) := mul_le_mul_of_nonneg_left hp1' (Nat.cast_nonneg _)
          _ = _ := by ring
      have h1 := Finset.prod_le_prod₀ (s := Finset.univ) (fun i _ => Nat.cast_nonneg _) (fun i _ => ht i)
      rw [Finset.prod_mul_distrib, ← Real.rpow_sum_of_pos hpr] at h1
      exact le_trans h1 (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hp1 htreeB)
        (Finset.prod_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (hpms i).2.2.2.1.le _)))
    have hCt : C_tree ≤ (Q : ℝ) ^ (δ / 4) := le_trans (by linarith [le_max_right C_lab C_tree]) hBQ
    have hct : ((Set.ofPred fun g : Fin T₀ → Fin T₀ → Fin 2 → ℕ => ∃ v < Q, g = L₀ v).ncard : ℝ) ≤
        (((2 * K_max + 2) ^ 2 * f ^ 96 * (2 ^ 48 * 3 ^ 192) ^ (N_nd (Fin.last 15) / 2) : ℕ) : ℝ) *
        Finset.univ.prod fun i : Fin 16 => (((2 * m i ^ 2) ^ (N_nd i / 2) * M p i ^ N_nd i : ℕ) : ℝ) := by
      simpa only [Nat.cast_mul, Nat.cast_prod] using (Nat.cast_le (α := ℝ)).mpr htn
    calc ((Set.ofPred fun g : Fin T₀ → Fin T₀ → Fin 2 → ℕ => ∃ v < Q, g = L₀ v).ncard : ℝ)
        ≤ (((2 * K_max + 2) ^ 2 * f ^ 96 * (2 ^ 48 * 3 ^ 192) ^ (N_nd (Fin.last 15) / 2) : ℕ) : ℝ) *
          (Finset.univ.prod (fun i : Fin 16 => (((2 * m i ^ 2) ^ (N_nd i / 2) : ℕ) : ℝ) * C_col i ^ N_nd i) * (p : ℝ) ^ (δ / 4)) :=
          le_trans hct (mul_le_mul_of_nonneg_left hpMN (Nat.cast_nonneg _))
      _ = C_tree * (p : ℝ) ^ (δ / 4) := by dsimp only [C_tree]; ring
      _ ≤ (Q : ℝ) ^ (δ / 4) * (Q : ℝ) ^ (δ / 4) := mul_le_mul hCt hpQ (Real.rpow_nonneg hpr.le _) (Real.rpow_nonneg hQr.le _)
      _ = (Q : ℝ) ^ (δ / 2) := hQmul
  · -- Part 3c: Uniform label multiplicity ≤ 2^49 * 6^16.
    exact block48_label_multiplicity p hp m (fun i => (hpms i).1) t f hf q hq Q hQ_pos U hU_bij hU_add f_tr hf_tr u_dig hu_dig j_vec hj_vec σ_dig hσ_dig j_cls hj_cls
      (z p) (fun i a b₀ h => ((hpp i).2.2.2.2.2.2 a b₀ h).1) D0 hD0 D hD T₀ τ₀ (fun x hx y hy h => by have := (hτ_iff x hx y hy).mp h; exact ⟨this.1, this.2.2.1, this.2.2.2.1, this.2.2.2.2.1⟩) L₀ hL₀
  · -- Part 3d: Non-boundary collision mass bound.
    exact block48_nonBoundary_collision_bound δ hδ_pos p hp m (fun i => (hpms i).1) k t L U_b
      (fun i => ⟨(hLU i).1, by rw [hL i, hU i]; linarith [Real.sqrt_nonneg ((m i : ℝ) * Real.log (m i))]⟩) hcolB
      (z p) (M p) (C p) (fun i a b₀ h => ((hpp i).2.2.2.1 a b₀ h).2) (fun i a b₀ h => ((hpp i).2.2.2.2.2.2 a b₀ h).2)
      f hf q hq Q hQ_pos U hU_bij hU_add f_tr hf_tr u_dig hu_dig j_vec hj_vec σ_dig hσ_dig j_cls hj_cls D0 hD0 D hD T₀ τ₀
      (fun x hx y hy h => by have := (hτ_iff x hx y hy).mp h; exact ⟨this.1, this.2.2.1, this.2.2.2.1, this.2.2.2.2.1, this.2.2.2.2.2⟩)

end Erdos66

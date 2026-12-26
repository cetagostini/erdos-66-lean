module

public import Erdos66.Digits.Labels
public import Erdos66.Digits.Refinement
public import Erdos66.Oracle.Rows

/-! # One labeled digit satisfying all the given weighted tests -/

@[expose] public section

/-! ## Hash refinement of the weighted digit oracle -/

namespace Erdos66.Oracle
open Finset Real

set_option maxHeartbeats 1000000 in
/-- Hash the base labels while retaining the original partition. -/
theorem refine_oracle (h : BaseOracle) : StrongOracle := by
  intro δ hδ hδ'
  have hhalf_pos : 0 < δ / 2 := by linarith only [hδ]
  have hhalf_lt : δ / 2 < 1 / 2 := by linarith only [hδ']
  have hhalf_le : δ / 2 ≤ δ := by linarith only [hδ]
  obtain ⟨Q₀, C, hQ₀, hC, hbase⟩ := h (δ / 2) hhalf_pos hhalf_lt
  obtain ⟨Q₁, C_hash, hC_hash, hhash⟩ :=
    Erdos66.classBuffered48_periodicLift_and_hashRefinement.2.2
      (δ / 2) hhalf_pos hhalf_lt C hC C hC
  let C' : ℝ := max (2 * C) C_hash
  have h2C : 2 * C ≤ C' := le_max_left _ _
  have hC_le : C ≤ C' := le_trans (show C ≤ 2 * C by linarith only [hC]) h2C
  have hC_hash_le : C_hash ≤ C' := le_max_right _ _
  have hC' : 1 ≤ C' := le_trans hC_hash hC_hash_le
  refine ⟨max Q₀ Q₁, C', le_trans hQ₀ (le_max_left _ _), hC', ?_⟩
  intro Q hQ r hr W hW
  have hQbase : Q₀ ≤ Q := le_trans (le_max_left _ _) hQ
  have hQhash : Q₁ ≤ Q := le_trans (le_max_right _ _) hQ
  have hQtwo : 2 ≤ Q := le_trans hQ₀ hQbase
  have hq : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast (show 1 ≤ Q by omega)
  have hq_pos : (0 : ℝ) < (Q : ℝ) := lt_of_lt_of_le zero_lt_one hq
  obtain ⟨D, T, τ₀, d⟩ := hbase Q hQbase r hr W hW
  have hmean_nn : 0 ≤ mean Q D := le_trans zero_le_one d.lo
  have hconv : ∀ v < Q, (cycConv Q D D v : ℝ) ≤ 2 * C := by
    intro v hv
    have hupper := mul_le_mul_of_nonneg_right
      (show δ / 2 ≤ 1 by linarith only [hhalf_lt]) hmean_nn
    linarith only [(abs_le.mp (d.flat v hv)).2, hupper, d.hi]
  obtain ⟨H, hH, _, _, hash, hAlphabet, href, _, hCaps⟩ :=
    hhash Q hQhash D d.subset hconv T d.alphabet τ₀ r hr W hW d.tests
  let pack : Fin T × Fin H ≃ Fin (T * H) := finProdFinEquiv
  let τ : ℕ → Fin (T * H) := fun x ↦ pack (τ₀ x, hash x)
  let forget : Fin (T * H) → Fin T := fun a ↦ (pack.symm a).1
  have hforget (x : ℕ) : forget (τ x) = τ₀ x :=
    congrArg Prod.fst (pack.symm_apply_apply (τ₀ x, hash x))
  have hlabel {x y : ℕ} (hxy : τ x = τ y) : τ₀ x = τ₀ y := by
    simpa only [hforget] using congrArg forget hxy
  have hlists : ((rows Q D τ).ncard : ℝ) ≤ (Q : ℝ) ^ δ :=
    refined_lists (τ := τ₀) (δ := δ) d.subset hash d.lists
      (fun P hP hs ↦ ((href P hP).1 hs).1)
  have hreject (v : ℕ) : rejected Q D τ v ⊆ rejected Q D τ₀ v := by
    intro p hp
    change PairAt Q D v p ∧ Collision Q D τ v p at hp
    change PairAt Q D v p ∧ Collision Q D τ₀ v p
    have hc := hp.2
    refine ⟨hp.1, ?_⟩
    unfold Collision at hc ⊢
    rcases hc with heq | ⟨x, y, e, hx, hy, hsum, hdiff, heq⟩
    · exact Or.inl (hlabel heq)
    · exact Or.inr ⟨x, y, e, hx, hy, hsum, hdiff, hlabel heq⟩
  have hlog3 : 0 ≤ (log (Q : ℝ)) ^ (3 : ℕ) := pow_nonneg (Real.log_nonneg hq) 3
  have hweight (j : Fin r) : 0 ≤ ∑ y ∈ range Q, W j y :=
    Finset.sum_nonneg (fun y hy ↦ (hW j y (mem_range.mp hy)).1)
  -- The wider cap lowers the exponent in the hashed denominator.
  let s₀ : ℝ := 1 / 2 + (δ / 2) / (8 * C)
  let s₁ : ℝ := 1 / 2 + δ / (8 * C')
  have hfrac : δ / (8 * C') ≤ (δ / 2) / (8 * C) := by
    have h8C : 0 < 8 * C := mul_pos (by norm_num) (lt_of_lt_of_le zero_lt_one hC)
    have h8C' : 0 < 8 * C' := mul_pos (by norm_num) (lt_of_lt_of_le zero_lt_one hC')
    rw [div_le_div_iff₀ h8C' h8C]
    calc
      δ * (8 * C) = (4 * δ) * (2 * C) := by ring
      _ ≤ (4 * δ) * C' := mul_le_mul_of_nonneg_left h2C (by positivity)
      _ = (δ / 2) * (8 * C') := by ring
  have hpow : (Q : ℝ) ^ s₁ ≤ (Q : ℝ) ^ s₀ :=
    Real.rpow_le_rpow_of_exponent_le hq (add_le_add le_rfl hfrac)
  have hpow_pos : 0 < (Q : ℝ) ^ s₁ := Real.rpow_pos_of_pos hq_pos _
  refine ⟨D, T * H, τ, ?_⟩
  refine
    { toData :=
        { subset := d.subset
          pos := Nat.mul_pos d.pos hH
          lo := d.lo
          hi := le_trans d.hi hC_le
          flat := fun v hv ↦ le_trans (d.flat v hv) (mul_le_mul_of_nonneg_right hhalf_le hmean_nn)
          alphabet := le_trans hAlphabet (Real.rpow_le_rpow_of_exponent_le hq hhalf_le)
          lists := hlists
          mult := ?_
          clean := ?_
          tests := ?_
          halves := fun x hx y hy hxy ↦ d.halves x hx y hy (hlabel hxy) }
      hashed := ?_ }
  · intro v hv a
    exact le_trans (degree_refine (v := v) (τ := τ₀) (σ := τ) d.subset forget hforget a)
      (d.mult v hv (forget a))
  · intro v hv
    have hncard : (rejected Q D τ v).ncard ≤ (rejected Q D τ₀ v).ncard := by
      refine Set.ncard_le_ncard (hreject v) ((pairAt_finite Q D v).subset ?_)
      intro p hp
      change PairAt Q D v p ∧ Collision Q D τ₀ v p at hp
      exact hp.1
    have hbad : bad (table Q D τ v) ≤ 2 * bad (table Q D τ₀ v) :=
      calc
        bad (table Q D τ v) ≤ 2 * (rejected Q D τ v).ncard :=
          (bad_sandwich (τ := τ) hv d.subset).2
        _ ≤ 2 * (rejected Q D τ₀ v).ncard := Nat.mul_le_mul_left 2 hncard
        _ ≤ 2 * bad (table Q D τ₀ v) :=
          Nat.mul_le_mul_left 2 (bad_sandwich (τ := τ₀) hv d.subset).1
    calc
      (bad (table Q D τ v) : ℝ) ≤ 2 * (bad (table Q D τ₀ v) : ℝ) := by exact_mod_cast hbad
      _ ≤ 2 * ((δ / 2) * mean Q D) := mul_le_mul_of_nonneg_left (d.clean v hv) (by norm_num)
      _ = δ * mean Q D := by ring
  · intro j v hv
    have hnorm : 0 ≤ 1 + (∑ y ∈ range Q, W j y) / √(Q : ℝ) :=
      add_nonneg zero_le_one (div_nonneg (hweight j) (Real.sqrt_nonneg _))
    exact le_trans (d.tests j v hv)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC_le hlog3) hnorm)
  · intro j v hv a
    obtain ⟨⟨a₀, t⟩, rfl⟩ := pack.surjective a
    have hfiber : {x | x ∈ D ∧ τ x = pack (a₀, t)} =
        {x | x ∈ D ∧ τ₀ x = a₀ ∧ hash x = t} := by
      ext x
      change (x ∈ D ∧ pack (τ₀ x, hash x) = pack (a₀, t)) ↔
        (x ∈ D ∧ τ₀ x = a₀ ∧ hash x = t)
      constructor
      · rintro ⟨hx, heq⟩
        have hp := pack.injective heq
        exact ⟨hx, congrArg Prod.fst hp, congrArg Prod.snd hp⟩
      · rintro ⟨hx, hτ, hh⟩
        exact ⟨hx, congrArg pack (Prod.ext hτ hh)⟩
    rw [hfiber]
    let A : ℝ := (log (Q : ℝ)) ^ (3 : ℕ) * (∑ y ∈ range Q, W j y)
    have hA : 0 ≤ A := mul_nonneg hlog3 (hweight j)
    have hdiv : A / (Q : ℝ) ^ s₀ ≤ A / (Q : ℝ) ^ s₁ :=
      div_le_div_of_nonneg_left hA hpow_pos hpow
    have hnorm : 0 ≤ 1 + A / (Q : ℝ) ^ s₀ :=
      add_nonneg zero_le_one (div_nonneg hA (le_trans hpow_pos.le hpow))
    calc
      _ ≤ C_hash * (1 + A / (Q : ℝ) ^ s₀) := hCaps j v hv a₀ t
      _ ≤ C' * (1 + A / (Q : ℝ) ^ s₁) :=
        mul_le_mul hC_hash_le (add_le_add le_rfl hdiv) hnorm (le_trans zero_le_one hC')

end Erdos66.Oracle

namespace Erdos66.Oracle
open Finset Real
open scoped Classical

set_option maxHeartbeats 2000000 in
/-- The periodic lift and the universal block labels supply the same weighted digit data. -/
theorem base : BaseOracle := by
  intro δ hδ hδ'
  have hδq : 0 < δ / 4 := div_pos hδ (by norm_num)
  have hδq' : δ / 4 < 1 / 2 := by linarith only [hδ']
  obtain ⟨m, k, t, a₀, M₀, C_m, N_m, _C_col, p₀, z, _M, _C,
      hm, hM₀, _hM8, _hcop, hCm, hAP, hframe⟩ :=
    universal_multiPlane_color_and_tree.2 (δ / 4) hδq hδq'
  let L (i : Fin 16) : ℝ := (m i : ℝ) - (8 * √((m i : ℝ) * log (m i)) + 6)
  let U_b (i : Fin 16) : ℝ := (m i : ℝ) + (8 * √((m i : ℝ) * log (m i)) + 6)
  let N_nd (i : Fin 16) : ℕ :=
    2 ^ 50 * (univ.filter (fun j : Fin 16 ↦ j.val ≤ i.val)).prod (fun j ↦ 2 * m j)
  obtain ⟨hLpos, hprodUL, _hcol, _htree, hplanes, hcolors⟩ :=
    hframe L (fun _ ↦ rfl) U_b (fun _ ↦ rfl) N_nd (fun _ ↦ rfl)
  let A : ℝ := univ.prod L
  let B : ℝ := univ.prod U_b
  have hA : 0 < A := Finset.prod_pos fun i _ ↦ hLpos i
  have hB : 0 ≤ B := Finset.prod_nonneg fun i _ ↦
    add_nonneg (Nat.cast_nonneg _) (add_nonneg (mul_nonneg (by norm_num)
      (Real.sqrt_nonneg _)) (by norm_num))
  have hratio : B ≤ (1 + (δ / 4) / 20) * A := by
    rw [Finset.prod_div_distrib] at hprodUL
    exact (div_le_iff₀ hA).mp hprodUL
  obtain ⟨f, K₀, hf, hK₀, htune⟩ := tuning hδ hδ'
  have hm₂ : ∀ i, 2 ≤ m i := fun i ↦ (hm i).1
  have hAP' (N : ℕ) (hN : N_m ≤ N) :
      ∃ p : ℕ, Nat.Prime p ∧ Nat.ModEq M₀ p a₀ ∧ N < p ∧ (p : ℝ) ≤ C_m * (N : ℝ) := by
    obtain ⟨p, hp, hpMod, hpLt, hpHi, _⟩ := hAP N hN
    exact ⟨p, hp, hpMod, hpLt, hpHi⟩
  obtain ⟨Q_lift, C_den, C_old, hden, hold, hlift⟩ :=
    classBuffered48_periodicLift_and_hashRefinement.2.1 m hm₂ L U_b
      (fun i ↦ (hLpos i).le) f hf K₀ hK₀ p₀ a₀ M₀ hM₀ C_m hCm N_m hAP'
  let K_top : ℝ := 2 * C_m ^ (32 : ℕ) * (K₀ : ℝ)
  let Kmax : ℕ := Nat.ceil K_top
  have hKmax : K₀ ≤ Kmax := by
    suffices h : (K₀ : ℝ) ≤ K_top by
      exact (Nat.cast_le (α := ℝ)).mp (h.trans (Nat.le_ceil K_top))
    have hc : (1 : ℝ) ≤ C_m ^ (32 : ℕ) := one_le_pow₀ hCm.le
    change (K₀ : ℝ) ≤ 2 * C_m ^ (32 : ℕ) * (K₀ : ℝ)
    simpa only [one_mul] using
      (mul_le_mul_of_nonneg_right
        (one_le_mul_of_one_le_of_one_le (by norm_num : (1 : ℝ) ≤ 2) hc) (Nat.cast_nonneg K₀))
  obtain ⟨Q_label, hlabel⟩ := hcolors f hf K₀ ((by decide : (1 : ℕ) ≤ 4).trans hK₀) Kmax hKmax
  refine ⟨max 2 (max Q_lift Q_label), max C_den C_old, le_max_left _ _,
    hden.trans (le_max_left _ _), ?_⟩
  intro Q hQ r hr W hW
  have hQnat : 1 ≤ Q := (by decide : (1 : ℕ) ≤ 2).trans ((le_max_left 2 _).trans hQ)
  have hQreal : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQnat
  have hQlift : Q_lift ≤ Q := ((le_max_left Q_lift Q_label).trans (le_max_right 2 _)).trans hQ
  have hQlabel : Q_label ≤ Q := ((le_max_right Q_lift Q_label).trans (le_max_right 2 _)).trans hQ
  obtain ⟨p, hp, hpMod, hp₀, hmp, hQdata⟩ := hlift Q hQlift
  let q_vec : ℕ := (p * f) ^ 32
  let q_cls : ℕ := univ.prod (fun i : Fin 16 ↦ m i * f)
  let q : ℕ := q_vec * q_cls
  obtain ⟨hKlo, hKhi, hblock⟩ := hQdata q_vec rfl q_cls rfl q rfl
  have hKhi' : Q / q ≤ Kmax :=
    (Nat.cast_le (α := ℝ)).mp (hKhi.le.trans (Nat.le_ceil K_top))
  let F (i : Fin 16) (s : Fin (m i)) : Set (ZMod p × ZMod p) :=
    patchedClass (m i) p (t i : ZMod p) (z p i) s
  have hpdata := hplanes p hp hpMod hp₀
  have hFcard (i : Fin 16) (s : Fin (m i)) : p ≤ (F i s).ncard ∧ (F i s).ncard ≤ 2 * p := by
    have hc : (F i s).ncard = p + m i - 2 := (hpdata i).1 s
    have hmi₂ := hm₂ i
    have hmip := hmp i
    rw [hc]
    constructor <;> omega
  obtain ⟨U, f_tr, htr, hliftData⟩ :=
    hblock F hFcard (fun i ↦ (hpdata i).2.1) (fun i ↦ (hpdata i).2.2.1)
      (fun i ↦ (hpdata i).2.2.2.1) r hr W hW
  -- Use one decoder for both interfaces, including the class digit with its filler removed.
  let P_cls (i : Fin 16) : ℕ :=
    (univ.filter (fun j : Fin 16 ↦ j.val < i.val)).prod (fun j ↦ m j * f)
  let u_dig (x : ℕ) (i : Fin 16) : ZMod p × ZMod p :=
    (↑((x / (p * f) ^ (2 * i.val)) % p), ↑((x / (p * f) ^ (2 * i.val + 1)) % p))
  let j_vec (x : ℕ) (j : Fin 32) : ℕ := ((x / (p * f) ^ j.val) % (p * f)) / p
  let σ_dig (x : ℕ) (i : Fin 16) : Fin (m i) :=
    ⟨(x / (q_vec * P_cls i)) % (m i),
      Nat.mod_lt _ (lt_of_lt_of_le (by decide : (0 : ℕ) < 2) (hm₂ i))⟩
  let j_cls (x : ℕ) (i : Fin 16) : ℕ := ((x / (q_vec * P_cls i)) % (m i * f)) / (m i)
  have hσ (x : ℕ) (i : Fin 16) :
      (σ_dig x i).val = ((x / (q_vec * P_cls i)) % (m i * f)) % (m i) :=
    (Nat.mod_mod_of_dvd (x / (q_vec * P_cls i)) (dvd_mul_right (m i) f)).symm
  let D₀ : Set ℕ :=
    {x | x < q ∧ ∀ i, (U (u_dig x)) i - f_tr i (U (u_dig x)) ∈ F i (σ_dig x i)}
  have hD₀ (x : ℕ) : x ∈ D₀ ↔ x < q ∧
      ∃ s : ∀ i : Fin 16, Fin (m i),
        (∀ i, (s i).val = (x / (q_vec * P_cls i)) % (m i)) ∧
        (∀ i, (U (u_dig x)) i - f_tr i (U (u_dig x)) ∈ F i (s i)) := by
    change (x < q ∧ ∀ i, (U (u_dig x)) i - f_tr i (U (u_dig x)) ∈ F i (σ_dig x i)) ↔ _
    constructor
    · rintro ⟨hx, hxF⟩
      exact ⟨hx, σ_dig x, fun _ ↦ rfl, hxF⟩
    · rintro ⟨hx, s, hs, hxF⟩
      have hs' : s = σ_dig x := funext fun i ↦ Fin.ext (hs i)
      rw [hs'] at hxF
      exact ⟨hx, hxF⟩
  let D : Set ℕ := {x | x < Q ∧ x % q ∈ D₀}
  have hD (x : ℕ) : x ∈ D ↔ x < Q ∧ x % q ∈ D₀ := Iff.rfl
  have hsub : ∀ x ∈ D, x < Q := fun x hx ↦ ((hD x).mp hx).1
  obtain ⟨_hsizeLo, _hsizeHi, hmeanLo, hmeanHi, hconv, hcarry, hqMark, hfMark, hweight⟩ :=
    hliftData P_cls (fun _ ↦ rfl) u_dig (fun _ _ ↦ rfl) j_vec (fun _ _ ↦ rfl)
      j_cls (fun _ _ ↦ rfl) D₀ hD₀ D hD
  obtain ⟨T, τ, _hT, hTpos, hTpow, hτ, hrows⟩ :=
    hlabel p hp hpMod hp₀ q rfl Q hQlabel hKlo hKhi' (fun x ↦ U x) U.bijective
      (fun x y ↦ U.map_add x y) f_tr htr u_dig (fun _ _ ↦ rfl) j_vec (fun _ _ ↦ rfl)
      σ_dig hσ j_cls (fun _ _ ↦ rfl) D₀ (fun _ ↦ Iff.rfl) D hD
  obtain ⟨hrowCount, hdegree, hnonboundary⟩ :=
    hrows (table Q D τ) (fun _ _ _ _ ↦ rfl)
  have hrowsEq : rows Q D τ = {g : Row T | ∃ v : ℕ, v < Q ∧ g = table Q D τ v} := by
    apply Set.ext
    intro g
    change (∃ v : Fin Q, table Q D τ v.val = g) ↔ (∃ v : ℕ, v < Q ∧ g = table Q D τ v)
    exact ⟨fun ⟨v, h⟩ ↦ ⟨v.val, v.isLt, h.symm⟩, fun ⟨v, hv, h⟩ ↦ ⟨⟨v, hv⟩, h.symm⟩⟩
  have hexp : (Q : ℝ) ^ ((δ / 4) / 2) ≤ (Q : ℝ) ^ (δ / 2) :=
    Real.rpow_le_rpow_of_exponent_le hQreal (by linarith only [hδ])
  have hrowPow : ((rows Q D τ).ncard : ℝ) ≤ (Q : ℝ) ^ (δ / 2) := by
    rw [hrowsEq]
    exact hrowCount.trans hexp
  obtain ⟨hμlo, hμhi⟩ := mean_bounds (lt_of_lt_of_le Nat.zero_lt_one hQnat) hsub hconv
  have hbudget := htune (Q / q) hKlo A B (mean Q D) hA hB hratio hμlo hμhi
  refine ⟨D, T, τ, ?_⟩
  refine
    { subset := hsub
      pos := hTpos
      lo := hmeanLo
      hi := hmeanHi.trans (le_max_left _ _)
      flat := fun v hv ↦ hbudget.1 _ (hconv v hv).1 (hconv v hv).2
      alphabet := hTpow.trans hexp
      lists := hrowPow
      mult := hdegree
      clean := ?_
      tests := ?_
      halves := ?_ }
  · intro v hv
    have hrej := rejected_le (q := q) (v := v) (τ := τ) hsub j_vec j_cls (hcarry v hv)
      (hqMark v hv).1 (hfMark v hv).1 (hnonboundary v hv)
    have hbad : (bad (table Q D τ v) : ℝ) ≤ 2 * ((rejected Q D τ v).ncard : ℝ) := by
      exact_mod_cast (bad_sandwich (τ := τ) hv hsub).2
    exact hbad.trans ((mul_le_mul_of_nonneg_left hrej (by norm_num)).trans hbudget.2)
  · intro j v hv
    have hlog : 0 ≤ log (Q : ℝ) := Real.log_nonneg hQreal
    have hsum : 0 ≤ (range Q).sum (W j) :=
      sum_nonneg fun y hy ↦ (hW j y (mem_range.mp hy)).1
    have hfactor : 0 ≤ 1 + (range Q).sum (W j) / Real.sqrt (Q : ℝ) :=
      add_nonneg zero_le_one (div_nonneg hsum (sqrt_nonneg _))
    exact (hweight j v hv).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right C_den C_old) (pow_nonneg hlog 3)) hfactor)
  · intro x hx y hy hxy
    have hhalf : (Q ≤ 2 * x) ↔ (Q ≤ 2 * y) :=
      decide_eq_decide.mp ((hτ x hx y hy).mp hxy).2.1
    simpa only [not_le] using (not_congr hhalf)

end Erdos66.Oracle

namespace Erdos66.Oracle

/-- The extra half-digit invariant will determine the outgoing carry. -/
theorem strong : StrongOracle := refine_oracle base

end Erdos66.Oracle

module

public import Mathlib

/-! # Place values, digits and carry sequences -/

@[expose] public section

namespace Erdos66

/-- For base B ≥ 2, dimension d, operands a, b, v < B^d, and boundary carries c₀, c_top ∈ {0, 1},
the equation a + b + c₀ = v + c_top B^d holds if and only if there exists a unique intermediate
carry sequence η : Fin (d + 1) → ℕ satisfying the digit-by-digit carry recurrences with η_0 = c₀ and
η_d = c_top. -/
theorem base_add_carry_iff :
    ∀ (B : ℕ), 2 ≤ B → ∀ (d : ℕ), ∀ (a : ℕ), a < B ^ d → ∀ (b : ℕ), b < B ^ d → ∀ (v : ℕ), v < B ^ d →
      ∀ (c₀ : ℕ), c₀ ≤ 1 → ∀ (c_top : ℕ), c_top ≤ 1 → (a + b + c₀ = v + c_top * B ^ d ↔
      ∃ (η : Fin (d + 1) → ℕ), η (0 : Fin (d + 1)) = c₀ ∧ η (Fin.last d) = c_top ∧
      (∀ (r : Fin d), η (Fin.succ r) ≤ 1 ∧ (a / B ^ (Fin.val r)) % B + (b / B ^ (Fin.val r)) % B + η
      (Fin.castSucc r) = (v / B ^ (Fin.val r)) % B + η (Fin.succ r) * B)) ∧ (∀ (η₁ : Fin (d + 1) → ℕ),
      ∀ (η₂ : Fin (d + 1) → ℕ), η₁ (0 : Fin (d + 1)) = c₀ → (∀ (r : Fin d), η₁ (Fin.succ r) ≤ 1 ∧
      (a / B ^ (Fin.val r)) % B + (b / B ^ (Fin.val r)) % B + η₁ (Fin.castSucc r) =
      (v / B ^ (Fin.val r)) % B + η₁ (Fin.succ r) * B) → η₂ (0 : Fin (d + 1)) = c₀ →
      (∀ (r : Fin d), η₂ (Fin.succ r) ≤ 1 ∧ (a / B ^ (Fin.val r)) % B + (b / B ^ (Fin.val r)) % B + η₂
      (Fin.castSucc r) = (v / B ^ (Fin.val r)) % B + η₂ (Fin.succ r) * B) → η₁ = η₂) := by
  intro B hB d
  have hBp : 0 < B := by omega
  induction d with
  | zero =>
    intro a ha b hb v hv c₀ hc₀ c_top hc_top
    simp only [pow_zero, mul_one] at ha hb hv ⊢
    exact ⟨⟨fun heq => ⟨fun i => c₀, rfl, by dsimp only; omega, fun r => Fin.elim0 r⟩,
      fun ⟨η, h0, hl, hs⟩ => by rw [show (0 : Fin 1) = Fin.last 0 from rfl] at h0; omega⟩,
      fun η₁ η₂ h10 h1s h20 h2s => funext (fun i => by rw [Fin.eq_zero i, h10, h20])⟩
  | succ n ih =>
    intro a ha b hb v hv c₀ hc₀ c_top hc_top
    set a₀ := a % B; set a' := a / B; set b₀ := b % B; set b' := b / B; set v₀ := v % B; set v' := v / B
    have hae : a = a₀ + B * a' := (Nat.mod_add_div a B).symm
    have hbe : b = b₀ + B * b' := (Nat.mod_add_div b B).symm
    have hve : v = v₀ + B * v' := (Nat.mod_add_div v B).symm
    have ha0 : a₀ < B := Nat.mod_lt a hBp; have hb0 : b₀ < B := Nat.mod_lt b hBp; have hv0 : v₀ < B := Nat.mod_lt v hBp
    have ha' : a' < B ^ n := by rw [pow_succ'] at ha; exact Nat.div_lt_of_lt_mul ha
    have hb' : b' < B ^ n := by rw [pow_succ'] at hb; exact Nat.div_lt_of_lt_mul hb
    have hv' : v' < B ^ n := by rw [pow_succ'] at hv; exact Nat.div_lt_of_lt_mul hv
    have hds : ∀ x (r : Fin n), (x / B ^ (Fin.succ r).val) % B = ((x / B) / B ^ r.val) % B := fun x r => by
      simp only [Fin.val_succ, pow_succ', Nat.div_div_eq_div_mul]
    constructor
    · constructor
      · intro heq
        set c₁ := (a₀ + b₀ + c₀) / B with hc₁_def
        have hc₁ : c₁ ≤ 1 := by have h := Nat.div_lt_of_lt_mul (by omega : a₀ + b₀ + c₀ < B * 2); omega
        have hrem : (a₀ + b₀ + c₀) % B = v₀ := by
          have h1 := congrArg (fun x => x % B) heq
          have hl : (a + b + c₀) % B = (a₀ + b₀ + c₀) % B := by
            rw [show a + b + c₀ = (a₀ + b₀ + c₀) + B * (a' + b') from by rw [hae, hbe]; ring, Nat.add_mul_mod_self_left]
          have hr : (v + c_top * B ^ (n + 1)) % B = v₀ := by
            rw [show v + c_top * B ^ (n + 1) = v₀ + B * (v' + c_top * B ^ n) from by rw [hve, pow_succ']; ring,
              Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hv0]
          rw [← hl, h1, hr]
        have hst0 : a₀ + b₀ + c₀ = v₀ + c₁ * B := by have h := Nat.div_add_mod (a₀ + b₀ + c₀) B; rw [← hc₁_def, hrem] at h; linarith
        have hhi : a' + b' + c₁ = v' + c_top * B ^ n := Nat.eq_of_mul_eq_mul_left hBp (Nat.add_left_cancel (by
          have hp := pow_succ' B n
          calc v₀ + B * (a' + b' + c₁) = (v₀ + c₁ * B) + B * (a' + b') := by ring
            _ = (a₀ + b₀ + c₀) + B * (a' + b') := by rw [← hst0]
            _ = a + b + c₀ := by rw [hae, hbe]; ring
            _ = v + c_top * B ^ (n + 1) := heq
            _ = v₀ + B * (v' + c_top * B ^ n) := by rw [hve, hp]; ring))
        rcases (ih a' ha' b' hb' v' hv' c₁ hc₁ c_top hc_top).1.mp hhi with ⟨η', h0', hl', hs'⟩
        let η : Fin (n + 2) → ℕ := Fin.cons c₀ η'
        have hst : ∀ r : Fin (n + 1), η (Fin.succ r) ≤ 1 ∧ (a / B ^ r.val) % B + (b / B ^ r.val) % B + η (Fin.castSucc r) = (v / B ^ r.val) % B + η (Fin.succ r) * B :=
          Fin.cases (by simp only [η, Fin.cons_succ, Fin.val_zero, pow_zero, Nat.div_one, Fin.castSucc_zero, Fin.cons_zero, h0']; exact ⟨hc₁, hst0⟩)
            (fun r' => by simp only [η, Fin.cons_succ, Fin.castSucc_succ, hds]; exact hs' r')
        exact ⟨η, by simp [η], by dsimp only [η]; rw [← Fin.succ_last, Fin.cons_succ, hl'], hst⟩
      · rintro ⟨η, hη0, hηl, hηs⟩
        set η' : Fin (n + 1) → ℕ := fun i => η (Fin.succ i)
        have h0 := hηs 0; simp only [Fin.val_zero, pow_zero, Nat.div_one, Fin.castSucc_zero, hη0] at h0
        have hhi : a' + b' + η' 0 = v' + c_top * B ^ n :=
          (ih a' ha' b' hb' v' hv' (η' 0) h0.1 c_top hc_top).1.mpr ⟨η', rfl, hηl, fun r => by
            have hr := hηs (Fin.succ r); simp only [hds, Fin.castSucc_succ] at hr; exact hr⟩
        calc a + b + c₀ = (a₀ + b₀ + c₀) + B * (a' + b') := by rw [hae, hbe]; ring
          _ = (v₀ + η' 0 * B) + B * (a' + b') := by rw [h0.2]
          _ = v₀ + B * (a' + b' + η' 0) := by ring
          _ = v₀ + B * (v' + c_top * B ^ n) := by rw [hhi]
          _ = v + c_top * B ^ (n + 1) := by rw [hve, pow_succ']; ring
    · intro η₁ η₂ h10 h1s h20 h2s
      have h01 := h1s 0; have h02 := h2s 0
      simp only [Fin.val_zero, pow_zero, Nat.div_one, Fin.castSucc_zero, h10, h20] at h01 h02
      have hs0 : η₁ (Fin.succ 0) = η₂ (Fin.succ 0) := Nat.eq_of_mul_eq_mul_right hBp (by omega)
      have ht := (ih a' ha' b' hb' v' hv' (η₁ (Fin.succ 0)) h01.1 c_top hc_top).2
        (fun i => η₁ (Fin.succ i)) (fun i => η₂ (Fin.succ i)) rfl
        (fun r => by have hr := h1s (Fin.succ r); simp only [hds, Fin.castSucc_succ] at hr; exact hr) hs0.symm
        (fun r => by have hr := h2s (Fin.succ r); simp only [hds, Fin.castSucc_succ] at hr; exact hr)
      exact funext (Fin.cases (h10.trans h20.symm) (fun i' => congrFun ht i'))

/-- For every base B ≥ 2 and dimension d, base-B digit extraction and weighted summation form
mutually inverse bijections between natural numbers below B^d and d-tuples of digits in [0, B). -/
theorem base_digits_encode_decode :
    ∀ (B : ℕ), 2 ≤ B → ∀ (d : ℕ), (∀ (a : ℕ), a < B ^ d →
      Finset.sum (Finset.univ : Finset (Fin d)) (fun (r : Fin d) =>
      ((a / B ^ (Fin.val r)) % B) * B ^ (Fin.val r)) = a) ∧ (∀ (c : Fin d →
      ℕ), (∀ (r : Fin d), c r < B) → Finset.sum (Finset.univ : Finset (Fin d)) (fun (r : Fin d) =>
      c r * B ^ (Fin.val r)) < B ^ d ∧ (∀ (r : Fin d), ((Finset.sum (Finset.univ : Finset (Fin d)) (fun
      (j : Fin d) => c j * B ^ (Fin.val j))) / B ^ (Fin.val r)) % B = c r)) := by
  intro B hB d
  have hBp : 0 < B := by omega
  induction d with
  | zero =>
    exact ⟨fun a ha => by simp only [pow_zero] at ha; simp; omega, fun c hc => ⟨by simp, fun r => Fin.elim0 r⟩⟩
  | succ n ih =>
    constructor
    · intro a ha
      rw [Fin.sum_univ_succ]
      have ha' : a / B < B ^ n := by rw [pow_succ'] at ha; exact Nat.div_lt_of_lt_mul ha
      have ht : ∀ r : Fin n, ((a / B ^ (Fin.succ r).val) % B) * B ^ (Fin.succ r).val =
          B * ((((a / B) / B ^ r.val) % B) * B ^ r.val) := fun r => by
        rw [Fin.val_succ, pow_succ', Nat.div_div_eq_div_mul]; ring
      simp only [Fin.val_zero, pow_zero, Nat.div_one, mul_one]
      rw [Finset.sum_congr rfl (fun r hr => ht r), ← Finset.mul_sum, ih.1 (a / B) ha', add_comm]
      exact Nat.div_add_mod a B
    · intro c hc
      have ihc := ih.2 (fun r => c (Fin.succ r)) (fun r => hc (Fin.succ r))
      set S' := Finset.univ.sum (fun r : Fin n => c (Fin.succ r) * B ^ r.val)
      have hS : Finset.univ.sum (fun r : Fin (n + 1) => c r * B ^ r.val) = c 0 + B * S' := by
        rw [Fin.sum_univ_succ]; simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ]
        rw [Finset.mul_sum]
        congr 1; exact Finset.sum_congr rfl (fun r hr => by rw [pow_succ']; ring)
      rw [hS]
      have hlt : c 0 + B * S' < B ^ (n + 1) := by
        have hc0 := hc 0; have hle := Nat.mul_le_mul_left B ihc.1; rw [pow_succ']; linarith
      exact ⟨hlt, fun r => Fin.cases
        (by simp only [Fin.val_zero, pow_zero, Nat.div_one]; rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hc 0)])
        (fun r' => by
          have hd1 : (c 0 + B * S') / B = S' := by rw [Nat.add_mul_div_left (c 0) S' hBp, Nat.div_eq_of_lt (hc 0), zero_add]
          simp only [Fin.val_succ]; rw [pow_succ', ← Nat.div_div_eq_div_mul, hd1]; exact ihc.2 r') r⟩

/-- The d-th mixed-radix place value ∏_{j < d} R j associated to a sequence of radices R : ℕ → ℕ. -/
noncomputable def mixedRadixPlace : (ℕ → ℕ) → ℕ → ℕ :=
  fun (R : ℕ → ℕ) (d : ℕ) => Finset.prod (Finset.range d) R

section
set_option autoImplicit false

/-- The mixed-radix place value at index k for a D-digit base vector B, equal to the product of B t
over all coordinates t < k. -/
noncomputable def mrPlace :
    ∀ (D : ℕ), (Fin D → ℕ) → ℕ → ℕ :=
  fun (D : ℕ) (B : Fin D → ℕ) (k : ℕ) => Finset.prod (Finset.filter (fun (t : Fin D) =>
    Fin.val t < k) (Finset.univ : Finset (Fin D))) B

end

/-- For modulus P = p + 1, filler factor f ≥ 2, digits da, db, dv < P f, and carries cin, cout ∈ {0,
1}, the base-(P f) digit addition equation splits equivalently into modular addition modulo P
together with base-f addition of the filler quotients carrying the residue overflow Δ = (da % P + db
% P + cin) / P ∈ {0, 1}. -/
theorem fillerBuffer_digit_split_iff :
    ∀ (p : ℕ), ∀ (f : ℕ), 2 ≤ f → ∀ (da : ℕ), da < (p + 1) * f → ∀ (db : ℕ), db < (p + 1) * f →
      ∀ (dv : ℕ), dv < (p + 1) * f → ∀ (cin : ℕ), cin ≤ 1 → ∀ (cout : ℕ), cout ≤ 1 →
      (da % (p + 1) + db % (p + 1) + cin) / (p + 1) ≤ 1 ∧ (da + db + cin = dv + cout * ((p + 1) * f) ↔
      (((da % (p + 1) : ℕ) : ZMod (p + 1)) + ((db % (p + 1) : ℕ) : ZMod (p + 1)) + ((cin : ℕ) : ZMod
      (p + 1)) = ((dv % (p + 1) : ℕ) : ZMod (p + 1)) ∧ da / (p + 1) + db / (p + 1) + (da %
      (p + 1) + db % (p + 1) + cin) / (p + 1) = dv / (p + 1) + cout * f)) := by
  intro p f hf da hda db hdb dv hdv cin hcin cout hcout
  set P := p + 1
  have hPp : 0 < P := Nat.succ_pos p
  set xa := da % P; set xb := db % P; set xv := dv % P
  set ja := da / P; set jb := db / P; set jv := dv / P; set Δ := (xa + xb + cin) / P
  have hxa := Nat.mod_lt da hPp; have hxb := Nat.mod_lt db hPp; have hxv := Nat.mod_lt dv hPp
  have hΔ : Δ ≤ 1 := by have h := Nat.div_lt_of_lt_mul (by omega : xa + xb + cin < P * 2); omega
  have hdae := (Nat.mod_add_div da P).symm; have hdbe := (Nat.mod_add_div db P).symm; have hdve := (Nat.mod_add_div dv P).symm
  have hm_iff : (((xa : ℕ) : ZMod P) + ((xb : ℕ) : ZMod P) + ((cin : ℕ) : ZMod P) = ((xv : ℕ) : ZMod P)) ↔ (xa + xb + cin) % P = xv := by
    rw [show ((xa : ℕ) : ZMod P) + ((xb : ℕ) : ZMod P) + ((cin : ℕ) : ZMod P) = ((xa + xb + cin : ℕ) : ZMod P) from by simp only [Nat.cast_add],
      ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hxv]
  constructor
  · exact hΔ
  · rw [hm_iff]
    constructor
    · intro heq
      have hrem : (xa + xb + cin) % P = xv := by
        have h1 := congrArg (fun n => n % P) heq
        have hl : (da + db + cin) % P = (xa + xb + cin) % P := by
          rw [show da + db + cin = (xa + xb + cin) + P * (ja + jb) from by rw [hdae, hdbe]; ring, Nat.add_mul_mod_self_left]
        have hr : (dv + cout * (P * f)) % P = xv := by
          rw [show dv + cout * (P * f) = xv + P * (jv + cout * f) from by rw [hdve]; ring, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hxv]
        rw [← hl, h1, hr]
      have hlow : xa + xb + cin = xv + P * Δ := by
        have h := Nat.div_add_mod (xa + xb + cin) P; rw [hrem] at h; exact h.symm.trans (by ring)
      exact ⟨hrem, Nat.eq_of_mul_eq_mul_left hPp (by
        have h1 : xa + xb + cin + P * (ja + jb) = xv + P * (jv + cout * f) := by
          calc xa + xb + cin + P * (ja + jb) = da + db + cin := by rw [hdae, hdbe]; ring
            _ = dv + cout * (P * f) := heq
            _ = xv + P * (jv + cout * f) := by rw [hdve]; ring
        linarith)⟩
    · rintro ⟨hrem, hfil⟩
      have hlow : xa + xb + cin = xv + P * Δ := by
        have h := Nat.div_add_mod (xa + xb + cin) P; rw [hrem] at h; exact h.symm.trans (by ring)
      calc da + db + cin = (xa + xb + cin) + P * (ja + jb) := by rw [hdae, hdbe]; ring
        _ = (xv + P * Δ) + P * (ja + jb) := by rw [hlow]
        _ = xv + P * (ja + jb + Δ) := by ring
        _ = xv + P * (jv + cout * f) := by rw [hfil]
        _ = dv + cout * (P * f) := by rw [hdve]; ring

/-- Extracts the d-tuple of modulo-(p + 1) residue digits of a natural number written in base (p +
1) f. -/
noncomputable def fillerModVec : ∀ (d : ℕ), ∀ (p : ℕ), ℕ → ℕ → Fin d → ZMod (p + 1) :=
  fun (d : ℕ) (p : ℕ) (f : ℕ) (a : ℕ) (r : Fin d) => (((a / ((p + 1) * f) ^ (Fin.val r)) %
    (p + 1) : ℕ) : ZMod (p + 1))

/-- For filler size f ≥ 2, target filler digit j0 < f, and low overflow Δ ≤ 1, the number of pairs
(j1, j2) in [0, f)² with j1 + j2 + Δ = j0 + f equals f - j0 - 1 + Δ. -/
theorem filler_carry_one_ncard :
    ∀ (f : ℕ), 2 ≤ f → ∀ (j0 : ℕ), j0 < f → ∀ (Δ : ℕ), Δ ≤ 1 →
      Set.ncard (Set.ofPred (fun (q : Prod ℕ ℕ) => Prod.fst q < f ∧ Prod.snd q < f ∧
      Prod.fst q + Prod.snd q + Δ = j0 + f)) = f - j0 - 1 + Δ := by
  intro f hf j0 hj0 Δ hΔ
  let mapFn : ℕ → Prod ℕ ℕ := fun (j1 : ℕ) => Prod.mk j1 (j0 + f - Δ - j1)
  set F : Finset (Prod ℕ ℕ) := (Finset.Ico (j0 + 1 - Δ) f).image mapFn
  have hset :
      (F : Set (Prod ℕ ℕ)) =
        Set.ofPred (fun (q : Prod ℕ ℕ) => Prod.fst q < f ∧ Prod.snd q < f ∧ Prod.fst q + Prod.snd q + Δ = j0 + f) := by
    ext q
    simp only [F, mapFn, Finset.mem_coe, Finset.mem_image, Finset.mem_Ico, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨j1, ⟨hj1_lo, hj1_hi⟩, rfl⟩
      dsimp only
      omega
    · rintro ⟨hq1, hq2, hsum⟩
      exact ⟨Prod.fst q, ⟨by omega, hq1⟩, Prod.ext rfl (by omega)⟩
  have hinj : Function.Injective mapFn := by
    intro a b hab
    exact (Prod.mk.inj hab).1
  rw [← hset, Set.ncard_coe_finset, Finset.card_image_of_injective (Finset.Ico (j0 + 1 - Δ) f) hinj, Nat.card_Ico]
  omega

/-- For filler size f ≥ 2, target filler digit j0 < f, and low overflow Δ ≤ 1, the number of pairs
(j1, j2) in [0, f)² with j1 + j2 + Δ = j0 equals j0 + 1 - Δ. -/
theorem filler_carry_zero_ncard :
    ∀ (f : ℕ), 2 ≤ f → ∀ (j0 : ℕ), j0 < f → ∀ (Δ : ℕ), Δ ≤ 1 →
      Set.ncard (Set.ofPred (fun (q : Prod ℕ ℕ) => Prod.fst q < f ∧ Prod.snd q < f ∧
      Prod.fst q + Prod.snd q + Δ = j0)) = j0 + 1 - Δ := by
  intro f hf j0 hj0 Δ hΔ
  let mapFn : ℕ → Prod ℕ ℕ := fun (j1 : ℕ) => Prod.mk j1 (j0 - Δ - j1)
  set F : Finset (Prod ℕ ℕ) := (Finset.range (j0 + 1 - Δ)).image mapFn
  have hset :
      (F : Set (Prod ℕ ℕ)) =
        Set.ofPred (fun (q : Prod ℕ ℕ) => Prod.fst q < f ∧ Prod.snd q < f ∧ Prod.fst q + Prod.snd q + Δ = j0) := by
    ext q
    simp only [F, mapFn, Finset.mem_coe, Finset.mem_image, Finset.mem_range, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨j1, hj1, rfl⟩
      dsimp only
      omega
    · rintro ⟨hq1, hq2, hsum⟩
      exact ⟨Prod.fst q, by omega, Prod.ext rfl (by omega)⟩
  have hinj : Function.Injective mapFn := by
    intro a b hab
    exact (Prod.mk.inj hab).1
  rw [← hset, Set.ncard_coe_finset, Finset.card_image_of_injective (Finset.range (j0 + 1 - Δ)) hinj, Finset.card_range]

/-- For any heterogeneous radix sequence R with R i ≥ 2 for i < k, establishes four fundamental
mixed-radix properties below P_k = ∏_{i < k} R i: (1) uniqueness of a < P_k from its k digits; (2)
existence of a < P_k realizing any prescribed digit vector; (3) lexicographic order characterization
of a < b from the highest differing digit; and (4) digit-by-digit carry equivalence and
carry-sequence uniqueness for a + b + c₀ = v + c_top * P_k. -/
theorem mixedRadix_digits_and_carry :
    ∀ (k : ℕ), ∀ (R : ℕ → ℕ), (∀ (i : ℕ), i < k → 2 ≤ R i) → (∀ (a : ℕ), a < mixedRadixPlace R k →
      ∀ (b : ℕ), b < mixedRadixPlace R k → (∀ (i : Fin k),
      (a / mixedRadixPlace R (Fin.val i)) % R (Fin.val i) =
      (b / mixedRadixPlace R (Fin.val i)) % R (Fin.val i)) → a = b) ∧ (∀ (dig : Fin k →
      ℕ), (∀ (i : Fin k), dig i < R (Fin.val i)) → ∃ (a : ℕ), a < mixedRadixPlace R k ∧
      ∀ (i : Fin k), (a / mixedRadixPlace R (Fin.val i)) % R (Fin.val i) = dig i) ∧
      (∀ (a : ℕ), a < mixedRadixPlace R k → ∀ (b : ℕ), b < mixedRadixPlace R k → (a < b ↔
      ∃ (d : Fin k), (a / mixedRadixPlace R (Fin.val d)) % R (Fin.val d) < (b / mixedRadixPlace R
      (Fin.val d)) % R (Fin.val d) ∧ ∀ (j : Fin k), Fin.val d < Fin.val j →
      (a / mixedRadixPlace R (Fin.val j)) % R (Fin.val j) =
      (b / mixedRadixPlace R (Fin.val j)) % R (Fin.val j))) ∧ (∀ (a : ℕ), a < mixedRadixPlace R k →
      ∀ (b : ℕ), b < mixedRadixPlace R k → ∀ (v : ℕ), v < mixedRadixPlace R k → ∀ (c₀ : ℕ), c₀ ≤ 1 →
      ∀ (c_top : ℕ), c_top ≤ 1 → (a + b + c₀ = v + c_top * mixedRadixPlace R k ↔ ∃ (η : Fin (k + 1) →
      ℕ), η (0 : Fin (k + 1)) = c₀ ∧ η (Fin.last k) = c_top ∧ (∀ (r : Fin k), η (Fin.succ r) ≤ 1 ∧
      (a / mixedRadixPlace R (Fin.val r)) % R (Fin.val r) + (b / mixedRadixPlace R (Fin.val r)) % R
      (Fin.val r) + η (Fin.castSucc r) = (v / mixedRadixPlace R (Fin.val r)) % R (Fin.val r) + η
      (Fin.succ r) * R (Fin.val r))) ∧ (∀ (η₁ : Fin (k + 1) → ℕ), ∀ (η₂ : Fin (k + 1) →
      ℕ), η₁ (0 : Fin (k + 1)) = c₀ → (∀ (r : Fin k), η₁ (Fin.succ r) ≤ 1 ∧
      (a / mixedRadixPlace R (Fin.val r)) % R (Fin.val r) + (b / mixedRadixPlace R (Fin.val r)) % R
      (Fin.val r) + η₁ (Fin.castSucc r) = (v / mixedRadixPlace R (Fin.val r)) % R (Fin.val r) + η₁
      (Fin.succ r) * R (Fin.val r)) → η₂ (0 : Fin (k + 1)) = c₀ → (∀ (r : Fin k), η₂ (Fin.succ r) ≤ 1 ∧
      (a / mixedRadixPlace R (Fin.val r)) % R (Fin.val r) + (b / mixedRadixPlace R (Fin.val r)) % R
      (Fin.val r) + η₂ (Fin.castSucc r) = (v / mixedRadixPlace R (Fin.val r)) % R (Fin.val r) + η₂
      (Fin.succ r) * R (Fin.val r)) → η₁ = η₂)) := by
  intro k; induction k with
  | zero =>
    intro R _; have hP0 : mixedRadixPlace R 0 = 1 := by simp [mixedRadixPlace]
    refine ⟨fun a ha b hb _ => by omega, fun _ _ => ⟨0, by omega, fun i => Fin.elim0 i⟩,
      fun a ha b hb => ⟨fun _ => by omega, fun ⟨d, _⟩ => Fin.elim0 d⟩, fun a ha b hb v hv c₀ hc₀ ct hct => ?_⟩
    rw [hP0] at ha hb hv ⊢
    exact ⟨⟨fun _ => ⟨fun _ => c₀, rfl, by dsimp only; omega, fun r => Fin.elim0 r⟩, fun ⟨η, h0, hl, _⟩ => by rw [show (0 : Fin 1) = Fin.last 0 from rfl] at h0; omega⟩,
      fun η₁ η₂ h1 _ h2 _ => funext fun i => by rw [Fin.eq_zero i, h1, h2]⟩
  | succ n ih =>
    intro R hR
    set R' : ℕ → ℕ := fun i => R (i + 1)
    have hR0 : 2 ≤ R 0 := hR 0 (Nat.zero_lt_succ n); have hR0p : 0 < R 0 := by omega
    have hP_s : ∀ m, mixedRadixPlace R (m + 1) = R 0 * mixedRadixPlace R' m := fun m => by
      unfold mixedRadixPlace; rw [Finset.prod_range_succ']; dsimp only [R']; ring
    have hds : ∀ x (r : Fin n), (x / mixedRadixPlace R (Fin.succ r).val) % R (Fin.succ r).val = ((x / R 0) / mixedRadixPlace R' r.val) % R' r.val :=
      fun x r => by simp only [Fin.val_succ, hP_s r.val, Nat.div_div_eq_div_mul, R']
    have hih := ih R' (fun i hi => hR (i + 1) (Nat.succ_lt_succ hi))
    refine ⟨?_, ?_, ?_, ?_⟩
    · -- 1. Uniqueness from digits.
      intro a ha b hb hdig; rw [hP_s n] at ha hb
      have h0 : a % R 0 = b % R 0 := by simpa [mixedRadixPlace] using hdig 0
      have hhi := hih.1 (a / R 0) (Nat.div_lt_of_lt_mul ha) (b / R 0) (Nat.div_lt_of_lt_mul hb) fun r => by simpa only [hds] using hdig (Fin.succ r)
      have hae := Nat.div_add_mod a (R 0); rw [h0, hhi] at hae; linarith [Nat.div_add_mod b (R 0)]
    · -- 2. Existence realizing prescribed digits.
      intro dig hdig
      rcases hih.2.1 (fun r => dig (Fin.succ r)) (fun r => hdig (Fin.succ r)) with ⟨a', ha', ha'_d⟩
      have h0 : dig 0 < R 0 := hdig 0; set a := dig 0 + R 0 * a'
      have halt : a < mixedRadixPlace R (n + 1) := by
        rw [hP_s n]; calc dig 0 + R 0 * a' < R 0 + R 0 * a' := Nat.add_lt_add_right h0 _
          _ = R 0 * (a' + 1) := by ring
          _ ≤ R 0 * mixedRadixPlace R' n := Nat.mul_le_mul_left _ ha'
      have hmod : a % R 0 = dig 0 := by dsimp only [a]; rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h0]
      refine ⟨a, halt, Fin.cases (by simpa [mixedRadixPlace] using hmod)
        fun r => by rw [hds, show a / R 0 = a' by dsimp only [a]; rw [Nat.add_mul_div_left _ _ hR0p, Nat.div_eq_of_lt h0, zero_add]]; exact ha'_d r⟩
    · -- 3. Lexicographic order characterization.
      intro a ha b hb; rw [hP_s n] at ha hb
      have ha' := Nat.div_lt_of_lt_mul ha; have hb' := Nat.div_lt_of_lt_mul hb
      have hlex : a < b ↔ a / R 0 < b / R 0 ∨ (a / R 0 = b / R 0 ∧ a % R 0 < b % R 0) := by
        have hae := Nat.div_add_mod a (R 0); have hbe := Nat.div_add_mod b (R 0)
        have := Nat.mod_lt a hR0p; have := Nat.mod_lt b hR0p
        constructor
        · intro hlt
          by_cases hq : a / R 0 = b / R 0
          · exact Or.inr ⟨hq, by rw [hq] at hae; omega⟩
          · left; by_contra hge; have hm := Nat.mul_le_mul_left (R 0) (by omega : b / R 0 + 1 ≤ a / R 0); rw [Nat.mul_add, Nat.mul_one] at hm; omega
        · rintro (hlt | ⟨hq, hm⟩)
          · have hm' := Nat.mul_le_mul_left (R 0) hlt; rw [Nat.mul_succ] at hm'; omega
          · rw [hq] at hae; omega
      rw [hlex, hih.2.2.1 (a / R 0) ha' (b / R 0) hb']
      refine ⟨fun h => ?_, fun ⟨d, hd_lt, hd_eq⟩ => ?_⟩
      · rcases h with ⟨d', hlt, heq⟩ | ⟨hq, hm⟩
        · exact ⟨Fin.succ d', by rw [hds, hds]; exact hlt, fun j hj => by cases j using Fin.cases with | zero => simp at hj | succ j' => rw [hds, hds]; exact heq j' (Nat.lt_of_succ_lt_succ hj)⟩
        · exact ⟨0, by simpa [mixedRadixPlace] using hm, fun j hj => by cases j using Fin.cases with | zero => simp at hj | succ j' => rw [hds, hds, hq]⟩
      · cases d using Fin.cases with
        | zero => exact Or.inr ⟨hih.1 _ ha' _ hb' fun j' => by simpa only [hds] using hd_eq (Fin.succ j') (Nat.zero_lt_succ _), by simpa [mixedRadixPlace] using hd_lt⟩
        | succ d' => exact Or.inl ⟨d', by simpa only [hds] using hd_lt, fun j' hj' => by simpa only [hds] using hd_eq (Fin.succ j') (Nat.succ_lt_succ hj')⟩
    · -- 4. Carry-sequence equivalence and uniqueness.
      intro a ha b hb v hv c₀ hc₀ ct hct; rw [hP_s n] at ha hb hv ⊢
      set a₀ := a % R 0; set a' := a / R 0; set b₀ := b % R 0; set b' := b / R 0; set v₀ := v % R 0; set v' := v / R 0
      have hae : a = a₀ + R 0 * a' := (Nat.mod_add_div a (R 0)).symm
      have hbe : b = b₀ + R 0 * b' := (Nat.mod_add_div b (R 0)).symm
      have hve : v = v₀ + R 0 * v' := (Nat.mod_add_div v (R 0)).symm
      have ha0 := Nat.mod_lt a hR0p; have hb0 := Nat.mod_lt b hR0p; have hv0 := Nat.mod_lt v hR0p
      have ha' := Nat.div_lt_of_lt_mul ha; have hb' := Nat.div_lt_of_lt_mul hb; have hv' := Nat.div_lt_of_lt_mul hv
      refine ⟨⟨fun heq => ?_, fun ⟨η, hη0, hηl, hηs⟩ => ?_⟩, fun η₁ η₂ h10 h1s h20 h2s => ?_⟩
      · set c₁ := (a₀ + b₀ + c₀) / R 0
        have hc₁ : c₁ ≤ 1 := by have := Nat.div_lt_of_lt_mul (by omega : a₀ + b₀ + c₀ < R 0 * 2); omega
        have hrem : (a₀ + b₀ + c₀) % R 0 = v₀ := by
          have hl : (a + b + c₀) % R 0 = (a₀ + b₀ + c₀) % R 0 := by rw [show a + b + c₀ = (a₀ + b₀ + c₀) + R 0 * (a' + b') by rw [hae, hbe]; ring, Nat.add_mul_mod_self_left]
          have hr : (v + ct * (R 0 * mixedRadixPlace R' n)) % R 0 = v₀ := by rw [show v + ct * (R 0 * mixedRadixPlace R' n) = v₀ + R 0 * (v' + ct * mixedRadixPlace R' n) by rw [hve]; ring, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hv0]
          rw [← hl, congrArg (· % R 0) heq, hr]
        have hst0 : a₀ + b₀ + c₀ = v₀ + c₁ * R 0 := by have := Nat.div_add_mod (a₀ + b₀ + c₀) (R 0); rw [hrem, Nat.mul_comm (R 0)] at this; dsimp only [c₁]; linarith
        have hhi : a' + b' + c₁ = v' + ct * mixedRadixPlace R' n := Nat.eq_of_mul_eq_mul_left hR0p (Nat.add_left_cancel (by
          calc v₀ + R 0 * (a' + b' + c₁) = (v₀ + c₁ * R 0) + R 0 * (a' + b') := by ring
            _ = (a₀ + b₀ + c₀) + R 0 * (a' + b') := by rw [← hst0]
            _ = a + b + c₀ := by rw [hae, hbe]; ring
            _ = v + ct * (R 0 * mixedRadixPlace R' n) := heq
            _ = v₀ + R 0 * (v' + ct * mixedRadixPlace R' n) := by rw [hve]; ring))
        rcases (hih.2.2.2 a' ha' b' hb' v' hv' c₁ hc₁ ct hct).1.mp hhi with ⟨η', h0', hl', hs'⟩
        refine ⟨Fin.cons c₀ η', by simp, by rw [← Fin.succ_last, Fin.cons_succ, hl'], Fin.cases ?_ fun r' => by simp only [Fin.cons_succ, Fin.castSucc_succ, hds]; exact hs' r'⟩
        simp only [Fin.cons_succ, Fin.val_zero, mixedRadixPlace, Finset.range_zero, Finset.prod_empty, Nat.div_one, Fin.castSucc_zero, Fin.cons_zero, h0']; exact ⟨hc₁, hst0⟩
      · have h0 := hηs 0; simp only [Fin.val_zero, mixedRadixPlace, Finset.range_zero, Finset.prod_empty, Nat.div_one, Fin.castSucc_zero, hη0] at h0
        have hhi := (hih.2.2.2 a' ha' b' hb' v' hv' (η (Fin.succ 0)) h0.1 ct hct).1.mpr
          ⟨fun i => η (Fin.succ i), rfl, hηl, fun r => by have hr := hηs (Fin.succ r); simp only [hds, Fin.castSucc_succ] at hr; exact hr⟩
        calc a + b + c₀ = (a₀ + b₀ + c₀) + R 0 * (a' + b') := by rw [hae, hbe]; ring
          _ = (v₀ + η (Fin.succ 0) * R 0) + R 0 * (a' + b') := by rw [h0.2]
          _ = v₀ + R 0 * (a' + b' + η (Fin.succ 0)) := by ring
          _ = v₀ + R 0 * (v' + ct * mixedRadixPlace R' n) := by rw [hhi]
          _ = v + ct * (R 0 * mixedRadixPlace R' n) := by rw [hve]; ring
      · have h01 := h1s 0; have h02 := h2s 0
        simp only [Fin.val_zero, mixedRadixPlace, Finset.range_zero, Finset.prod_empty, Nat.div_one, Fin.castSucc_zero, h10, h20] at h01 h02
        have hs0 : η₁ (Fin.succ 0) = η₂ (Fin.succ 0) := Nat.eq_of_mul_eq_mul_right hR0p (by omega)
        have ht := (hih.2.2.2 a' ha' b' hb' v' hv' (η₁ (Fin.succ 0)) h01.1 ct hct).2 (fun i => η₁ (Fin.succ i)) (fun i => η₂ (Fin.succ i)) rfl
          (fun r => by have hr := h1s (Fin.succ r); simp only [hds, Fin.castSucc_succ] at hr; exact hr) hs0.symm
          (fun r => by have hr := h2s (Fin.succ r); simp only [hds, Fin.castSucc_succ] at hr; exact hr)
        exact funext (Fin.cases (h10.trans h20.symm) fun i' => congrFun ht i')

section
set_option autoImplicit false

/-- Extracts the D-tuple of residue digits modulo M_pred d + 1 from a natural number written in the
mixed-radix filler bases (M_pred d + 1) * f. -/
noncomputable def mrModVec :
    ∀ (D : ℕ), ∀ (M_pred : Fin D → ℕ), ℕ → ℕ → ∀ (d : Fin D), ZMod (M_pred d + (1 : ℕ)) :=
  fun (D : ℕ) (M_pred : Fin D → ℕ) (f : ℕ) (a : ℕ) (d : Fin D) => (((a / mrPlace D (fun (t : Fin D) =>
    (M_pred t + (1 : ℕ)) * f) (Fin.val d)) % (M_pred d + (1 : ℕ)) : ℕ) : ZMod (M_pred d + (1 : ℕ)))

end

section
set_option autoImplicit false

/-- Basic algebraic identities for mixed-radix place values: initial value 1, single-step
recurrence, full product, positivity, divisibility, and head-tail shifting. -/
theorem mrPlace_props :
    ∀ (D : ℕ), ∀ (B : Fin D → ℕ), mrPlace D B (0 : ℕ) = (1 : ℕ) ∧
      (∀ (d : Fin D), mrPlace D B (Fin.val d + (1 : ℕ)) = mrPlace D B (Fin.val d) * B d) ∧
      mrPlace D B D = Finset.prod (Finset.univ : Finset (Fin D)) B ∧ ((∀ (d : Fin D), (1 : ℕ) ≤ B d) →
      ∀ (k : ℕ), (1 : ℕ) ≤ mrPlace D B k) ∧ (∀ (k₁ : ℕ), ∀ (k₂ : ℕ), k₁ ≤ k₂ →
      mrPlace D B k₁ ∣ mrPlace D B k₂) ∧ (∀ (B' : Fin (D + (1 : ℕ)) → ℕ),
      ∀ (k : ℕ), mrPlace (D + (1 : ℕ)) B' (k + (1 : ℕ)) =
      B' (0 : Fin (D + (1 : ℕ))) * mrPlace D (fun (d : Fin D) => B' (Fin.succ d)) k) :=
  by
  intro D B
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- k = 0 has empty filter
    unfold mrPlace
    have hemp : Finset.filter (fun (t : Fin D) => t.val < 0) Finset.univ = ∅ := by
      ext t; simp
    rw [hemp, Finset.prod_empty]
  · -- step from d.val to d.val + 1 inserts d
    intro d
    unfold mrPlace
    have hset : Finset.filter (fun (t : Fin D) => t.val < d.val + 1) Finset.univ =
        insert d (Finset.filter (fun (t : Fin D) => t.val < d.val) Finset.univ) := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    have hnot : d ∉ Finset.filter (fun (t : Fin D) => t.val < d.val) Finset.univ := by
      simp
    rw [hset, Finset.prod_insert hnot, mul_comm]
  · -- k = D recovers the full product
    unfold mrPlace
    have hall : Finset.filter (fun (t : Fin D) => t.val < D) Finset.univ = Finset.univ := by
      ext t; simp
    rw [hall]
  · -- positivity when all bases ≥ 1
    intro hB k
    unfold mrPlace
    exact Nat.one_le_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr (fun t _ => by have := hB t; omega))
  · -- divisibility for k₁ ≤ k₂
    intro k₁ k₂ hle
    unfold mrPlace
    apply Finset.prod_dvd_prod_of_subset
    intro t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
    omega
  · -- shifting Fin (D + 1) by extracting coordinate 0
    intro B' k
    unfold mrPlace
    let S : Finset (Fin D) := Finset.filter (fun (t : Fin D) => t.val < k) Finset.univ
    have hset : Finset.filter (fun (t : Fin (D + 1)) => t.val < k + 1) Finset.univ =
        insert (0 : Fin (D + 1)) (S.map ⟨Fin.succ, Fin.succ_injective D⟩) := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_map,
        Function.Embedding.coeFn_mk, S]
      cases t using Fin.cases with
      | zero => simp
      | succ r =>
        simp only [Fin.val_succ, Fin.succ_ne_zero, false_or, Fin.succ_inj, exists_eq_right]
        omega
    have hnot : (0 : Fin (D + 1)) ∉ S.map ⟨Fin.succ, Fin.succ_injective D⟩ := by
      simp
    rw [hset, Finset.prod_insert hnot, Finset.prod_map]
    rfl

end

section
set_option autoImplicit false

/-- Counts the filler-digit pairs in [0, f)^2 at coordinate d satisfying the first-filler predicate
Pred d and solving the filler carry equation induced by target v, carry vector β, and residue tuple
x. -/
noncomputable def mrPredFiberCount :
    ∀ (D : ℕ), ∀ (M_pred : Fin D → ℕ), ℕ → ℕ → (Fin D → Bool) →
      (∀ (d : Fin D), ZMod (M_pred d + (1 : ℕ))) → (Fin D → ℕ → Prop) → Fin D → ℕ :=
  fun (D : ℕ) (M_pred : Fin D → ℕ) (f : ℕ) (v : ℕ) (β : Fin D →
    Bool) (x : ∀ (d : Fin D), ZMod (M_pred d + (1 : ℕ))) (Pred : Fin D → ℕ →
    Prop) (d : Fin D) => Set.ncard (Set.ofPred (fun (q : Prod ℕ ℕ) => Prod.fst q < f ∧ Prod.snd q < f ∧
    Pred d (Prod.fst q) ∧ Prod.fst q + Prod.snd q + (ZMod.val (x d) + ZMod.val (((((v / mrPlace D (fun
    (t : Fin D) => (M_pred t + (1 : ℕ)) * f) (Fin.val d)) % (M_pred d + (1 : ℕ)) : ℕ) : ZMod (M_pred d +
    (1 : ℕ))) - ((cond ((Fin.cons false β : Fin (D + (1 : ℕ)) →
    Bool) (Fin.castSucc d)) (1 : ℕ) (0 : ℕ) : ℕ) : ZMod (M_pred d + (1 : ℕ)))) - x d) + cond
    ((Fin.cons false β : Fin (D + (1 : ℕ)) → Bool) (Fin.castSucc d)) (1 : ℕ) (0 : ℕ)) / (M_pred d +
    (1 : ℕ)) = ((v / mrPlace D (fun (t : Fin D) => (M_pred t + (1 : ℕ)) * f) (Fin.val d)) % ((M_pred d +
    (1 : ℕ)) * f)) / (M_pred d + (1 : ℕ)) + cond (β d) (1 : ℕ) (0 : ℕ) * f))

end

/-- For any dimension d ≥ 1, modulus P = p + 1, filler factor f ≥ 2, and subset A ⊆ (ZMod P)^d,
lifting A to [0, (P f)^d) by matching each base-(P f) digit modulo P multiplies its cardinality by
f^d. -/
theorem fillerBuffer_lift_ncard :
    ∀ (d : ℕ), 1 ≤ d → ∀ (p : ℕ), ∀ (f : ℕ), 2 ≤ f → ∀ (A : Set (Fin d →
      ZMod (p + 1))), Set.ncard (Set.ofPred (fun (a : ℕ) => a < ((p + 1) * f) ^ d ∧
      fillerModVec d p f a ∈ A)) = f ^ d * Set.ncard A := by
  intro d hd p f hf A
  let P : ℕ := p + 1
  set B : ℕ := P * f with hB_def
  have hPp : 0 < P := Nat.succ_pos p
  have hB2 : 2 ≤ B := by have h1 : 1 ≤ P := hPp; nlinarith
  have hBp : 0 < B := by omega
  set S_nat : Set ℕ := Set.ofPred (fun a : ℕ => a < B ^ d ∧ fillerModVec d p f a ∈ A)
  have hSf : S_nat.Finite := (Set.finite_lt_nat (B ^ d)).subset (fun a ha => ha.1)
  have hAf : A.Finite := Set.toFinite A
  change Set.ncard S_nat = f ^ d * Set.ncard A
  rw [Set.ncard_eq_toFinset_card S_nat hSf, Set.ncard_eq_toFinset_card A hAf]
  have hpc : (hAf.toFinset ×ˢ (Finset.univ : Finset (Fin d → Fin f))).card = f ^ d * hAf.toFinset.card := by
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, mul_comm]
  rw [← hpc]
  let decF : ℕ → Fin d → Fin f := fun a r => ⟨((a / B ^ r.val) % B) / P, Nat.div_lt_of_lt_mul (by rw [← hB_def]; exact Nat.mod_lt (a / B ^ r.val) hBp)⟩
  apply Finset.card_bij (fun a ha => (fillerModVec d p f a, decF a))
  · intro a ha; exact Finset.mem_product.mpr ⟨(Set.Finite.mem_toFinset hAf).mpr ((Set.Finite.mem_toFinset hSf).mp ha).2, Finset.mem_univ (decF a)⟩
  · intro a₁ ha₁ a₂ ha₂ heq
    have hlt1 := ((Set.Finite.mem_toFinset hSf).mp ha₁).1
    have hlt2 := ((Set.Finite.mem_toFinset hSf).mp ha₂).1
    rw [← (base_digits_encode_decode B hB2 d).1 a₁ hlt1, ← (base_digits_encode_decode B hB2 d).1 a₂ hlt2]
    apply Finset.sum_congr rfl
    intro r hr
    have hm1 := congrFun (congrArg Prod.fst heq) r
    have hm2 : (a₁ / B ^ r.val) % P = (a₂ / B ^ r.val) % P := by
      have h1 := (ZMod.natCast_eq_natCast_iff' ((a₁ / B ^ r.val) % P) ((a₂ / B ^ r.val) % P) P).mp hm1
      rwa [Nat.mod_eq_of_lt (Nat.mod_lt (a₁ / B ^ r.val) hPp), Nat.mod_eq_of_lt (Nat.mod_lt (a₂ / B ^ r.val) hPp)] at h1
    have hm3 : ((a₁ / B ^ r.val) % B) % P = ((a₂ / B ^ r.val) % B) % P := by
      rw [hB_def, Nat.mod_mul_right_mod, Nat.mod_mul_right_mod]; exact hm2
    have hd1 : ((a₁ / B ^ r.val) % B) / P = ((a₂ / B ^ r.val) % B) / P := congrArg Fin.val (congrFun (congrArg Prod.snd heq) r)
    rw [← Nat.div_add_mod ((a₁ / B ^ r.val) % B) P, ← Nat.div_add_mod ((a₂ / B ^ r.val) % B) P, hd1, hm3]
  · intro xj hxj; rcases xj with ⟨x, j⟩
    have hxA := (Set.Finite.mem_toFinset hAf).mp (Finset.mem_product.mp hxj).1
    let c : Fin d → ℕ := fun r => (x r).val + P * (j r).val
    have hc_lt : ∀ r, c r < B := fun r => by
      have hv : (x r).val < P := ZMod.val_lt (x r); have hj : (j r).val + 1 ≤ f := (j r).isLt
      have hm := Nat.mul_le_mul_left P hj; dsimp only [c]; rw [hB_def]; linarith
    set a := Finset.univ.sum (fun r : Fin d => c r * B ^ r.val)
    have hap := (base_digits_encode_decode B hB2 d).2 c hc_lt
    have hm : fillerModVec d p f a = x := funext (fun r => by
      have h1 : (a / B ^ r.val) % P = (x r).val := by
        rw [← Nat.mod_mul_right_mod (a / B ^ r.val) P f, ← hB_def, hap.2 r]
        dsimp only [c]; rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ZMod.val_lt (x r))]
      dsimp only [fillerModVec]; rw [← hB_def, h1, ZMod.natCast_zmod_val])
    have hf' : decF a = j := funext (fun r => Fin.ext (by
      dsimp only [decF]; rw [hap.2 r]; dsimp only [c]
      rw [Nat.add_mul_div_left (x r).val (j r).val hPp, Nat.div_eq_of_lt (ZMod.val_lt (x r)), zero_add]))
    exact ⟨a, (Set.Finite.mem_toFinset hSf).mpr ⟨hap.1, by rw [hm]; exact hxA⟩, Prod.ext hm hf'⟩

section
set_option autoImplicit false

/-- For any mixed-radix base vector B with B d ≥ 2 and operands a, b, v < mrPlace D B D, addition
with carry holds if and only if there is a unique digit-by-digit carry sequence, which when c₀ = 0
equals the partial-sum quotient carry at every prefix place value. -/
theorem mixedRadix_add_carry_iff :
    ∀ (D : ℕ), ∀ (B : Fin D → ℕ), (∀ (d : Fin D), (2 : ℕ) ≤ B d) → ∀ (a : ℕ), a < mrPlace D B D →
      ∀ (b : ℕ), b < mrPlace D B D → ∀ (v : ℕ), v < mrPlace D B D → ∀ (c₀ : ℕ), c₀ ≤ (1 : ℕ) →
      ∀ (c_top : ℕ), c_top ≤ (1 : ℕ) → (a + b + c₀ = v + c_top * mrPlace D B D ↔
      ∃ (η : Fin (D + (1 : ℕ)) → ℕ), η (0 : Fin (D + (1 : ℕ))) = c₀ ∧ η (Fin.last D) = c_top ∧
      (∀ (d : Fin D), η (Fin.succ d) ≤ (1 : ℕ) ∧ (a / mrPlace D B (Fin.val d)) % B d + (b / mrPlace D B
      (Fin.val d)) % B d + η (Fin.castSucc d) = (v / mrPlace D B (Fin.val d)) % B d + η
      (Fin.succ d) * B d)) ∧ (∀ (η₁ : Fin (D + (1 : ℕ)) → ℕ), ∀ (η₂ : Fin (D + (1 : ℕ)) →
      ℕ), η₁ (0 : Fin (D + (1 : ℕ))) = c₀ → (∀ (d : Fin D), η₁ (Fin.succ d) ≤ (1 : ℕ) ∧
      (a / mrPlace D B (Fin.val d)) % B d + (b / mrPlace D B (Fin.val d)) % B d + η₁ (Fin.castSucc d) =
      (v / mrPlace D B (Fin.val d)) % B d + η₁ (Fin.succ d) * B d) → η₂ (0 : Fin (D + (1 : ℕ))) = c₀ →
      (∀ (d : Fin D), η₂ (Fin.succ d) ≤ (1 : ℕ) ∧ (a / mrPlace D B (Fin.val d)) % B d + (b / mrPlace D B
      (Fin.val d)) % B d + η₂ (Fin.castSucc d) = (v / mrPlace D B (Fin.val d)) % B d + η₂
      (Fin.succ d) * B d) → η₁ = η₂) ∧ (c₀ = (0 : ℕ) → a + b = v + c_top * mrPlace D B D →
      ∀ (d : Fin D), (a / mrPlace D B (Fin.val d)) % B d + (b / mrPlace D B (Fin.val d)) % B d +
      (a % mrPlace D B (Fin.val d) + b % mrPlace D B (Fin.val d)) / mrPlace D B (Fin.val d) =
      (v / mrPlace D B (Fin.val d)) % B d + ((a % mrPlace D B (Fin.val d + (1 : ℕ)) + b % mrPlace D B
      (Fin.val d + (1 : ℕ))) / mrPlace D B (Fin.val d + (1 : ℕ))) * B d ∧
      (a % mrPlace D B (Fin.val d + (1 : ℕ)) + b % mrPlace D B (Fin.val d + (1 : ℕ))) / mrPlace D B
      (Fin.val d + (1 : ℕ)) ≤ (1 : ℕ)) :=
  by
  intro D B hB a ha b hb v hv c₀ hc₀ c_top hc_top
  -- First prove iff and uniqueness by induction on D
  have hmain : ∀ (n : ℕ) (B : Fin n → ℕ), (∀ d, 2 ≤ B d) →
      ∀ (a b v c₀ c_top : ℕ), a < mrPlace n B n → b < mrPlace n B n → v < mrPlace n B n →
      c₀ ≤ 1 → c_top ≤ 1 →
      (a + b + c₀ = v + c_top * mrPlace n B n ↔
        ∃ η : Fin (n + 1) → ℕ, η 0 = c₀ ∧ η (Fin.last n) = c_top ∧
          ∀ d : Fin n, η (Fin.succ d) ≤ 1 ∧
            (a / mrPlace n B d.val) % B d + (b / mrPlace n B d.val) % B d + η (Fin.castSucc d) =
              (v / mrPlace n B d.val) % B d + η (Fin.succ d) * B d) ∧
      (∀ η₁ η₂ : Fin (n + 1) → ℕ, η₁ 0 = c₀ →
        (∀ d : Fin n, η₁ (Fin.succ d) ≤ 1 ∧
          (a / mrPlace n B d.val) % B d + (b / mrPlace n B d.val) % B d + η₁ (Fin.castSucc d) =
            (v / mrPlace n B d.val) % B d + η₁ (Fin.succ d) * B d) →
        η₂ 0 = c₀ →
        (∀ d : Fin n, η₂ (Fin.succ d) ≤ 1 ∧
          (a / mrPlace n B d.val) % B d + (b / mrPlace n B d.val) % B d + η₂ (Fin.castSucc d) =
            (v / mrPlace n B d.val) % B d + η₂ (Fin.succ d) * B d) →
        η₁ = η₂) := by
    intro n; induction n with
    | zero =>
      intro B _ a b v c₀ c_top ha hb hv _ _
      have h0 : mrPlace 0 B 0 = 1 := (mrPlace_props 0 B).1
      rw [h0] at ha hb hv ⊢
      exact ⟨⟨fun heq => ⟨fun _ => c₀, rfl, by dsimp; omega, fun d => Fin.elim0 d⟩,
        fun ⟨η, hη0, hηl, _⟩ => by rw [show (0 : Fin 1) = Fin.last 0 from rfl] at hη0; omega⟩,
        fun η₁ η₂ h10 _ h20 _ => funext (fun i => by rw [Fin.eq_zero i, h10, h20])⟩
    | succ m ih =>
      intro B hB a b v c₀ c_top ha hb hv hc₀ hc_top
      let B' : Fin m → ℕ := fun r => B (Fin.succ r)
      have hB' : ∀ r, 2 ≤ B' r := fun r => hB (Fin.succ r)
      have hB0p : 0 < B 0 := by have := hB 0; omega
      have hsh : ∀ k, mrPlace (m + 1) B (k + 1) = B 0 * mrPlace m B' k := fun k => (mrPlace_props m B').2.2.2.2.2 B k
      have hp0 : mrPlace (m + 1) B 0 = 1 := (mrPlace_props (m + 1) B).1
      set a₀ := a % B 0; set a' := a / B 0; set b₀ := b % B 0; set b' := b / B 0; set v₀ := v % B 0; set v' := v / B 0
      have hae : a = a₀ + B 0 * a' := (Nat.mod_add_div a (B 0)).symm
      have hbe : b = b₀ + B 0 * b' := (Nat.mod_add_div b (B 0)).symm
      have hve : v = v₀ + B 0 * v' := (Nat.mod_add_div v (B 0)).symm
      have ha0 : a₀ < B 0 := Nat.mod_lt a hB0p; have hb0 : b₀ < B 0 := Nat.mod_lt b hB0p; have hv0 : v₀ < B 0 := Nat.mod_lt v hB0p
      have ha' : a' < mrPlace m B' m := by rw [hsh m] at ha; exact Nat.div_lt_of_lt_mul ha
      have hb' : b' < mrPlace m B' m := by rw [hsh m] at hb; exact Nat.div_lt_of_lt_mul hb
      have hv' : v' < mrPlace m B' m := by rw [hsh m] at hv; exact Nat.div_lt_of_lt_mul hv
      have hds : ∀ x (r : Fin m), (x / mrPlace (m + 1) B (Fin.succ r).val) % B (Fin.succ r) = ((x / B 0) / mrPlace m B' r.val) % B' r :=
        fun x r => by rw [Fin.val_succ, hsh r.val, Nat.div_div_eq_div_mul]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · intro heq
        set c₁ := (a₀ + b₀ + c₀) / B 0 with hc₁_def
        have hc₁ : c₁ ≤ 1 := by have := Nat.div_lt_of_lt_mul (by omega : a₀ + b₀ + c₀ < B 0 * 2); omega
        have hrem : (a₀ + b₀ + c₀) % B 0 = v₀ := by
          have hl : (a + b + c₀) % B 0 = (a₀ + b₀ + c₀) % B 0 := by
            rw [show a + b + c₀ = (a₀ + b₀ + c₀) + B 0 * (a' + b') from by rw [hae, hbe]; ring, Nat.add_mul_mod_self_left]
          have hr : (v + c_top * mrPlace (m + 1) B (m + 1)) % B 0 = v₀ := by
            rw [show v + c_top * mrPlace (m + 1) B (m + 1) = v₀ + B 0 * (v' + c_top * mrPlace m B' m) from by rw [hve, hsh m]; ring,
              Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hv0]
          rw [← hl, congrArg (· % B 0) heq, hr]
        have hst0 : a₀ + b₀ + c₀ = v₀ + c₁ * B 0 := by have h := Nat.div_add_mod (a₀ + b₀ + c₀) (B 0); rw [← hc₁_def, hrem] at h; linarith
        have hhi : a' + b' + c₁ = v' + c_top * mrPlace m B' m :=
          Nat.eq_of_mul_eq_mul_left hB0p (Nat.add_left_cancel (by
            calc v₀ + B 0 * (a' + b' + c₁) = (v₀ + c₁ * B 0) + B 0 * (a' + b') := by ring
              _ = a + b + c₀ := by rw [← hst0, hae, hbe]; ring
              _ = v₀ + B 0 * (v' + c_top * mrPlace m B' m) := by rw [heq, hve, hsh m]; ring))
        rcases (ih B' hB' a' b' v' c₁ c_top ha' hb' hv' hc₁ hc_top).1.mp hhi with ⟨η', h0', hl', hs'⟩
        let η : Fin (m + 2) → ℕ := Fin.cons c₀ η'
        exact ⟨η, by simp [η], by dsimp only [η]; rw [← Fin.succ_last, Fin.cons_succ, hl'],
          Fin.cases (by simp only [η, Fin.cons_succ, Fin.val_zero, hp0, Nat.div_one, Fin.castSucc_zero, Fin.cons_zero, h0']; exact ⟨hc₁, hst0⟩)
            (fun r => by simp only [η, Fin.cons_succ, Fin.castSucc_succ, hds]; exact hs' r)⟩
      · rintro ⟨η, hη0, hηl, hηs⟩
        set η' : Fin (m + 1) → ℕ := fun i => η (Fin.succ i)
        have h0 := hηs 0; simp only [Fin.val_zero, hp0, Nat.div_one, Fin.castSucc_zero, hη0] at h0
        have hhi : a' + b' + η' 0 = v' + c_top * mrPlace m B' m :=
          (ih B' hB' a' b' v' (η' 0) c_top ha' hb' hv' h0.1 hc_top).1.mpr ⟨η', rfl, hηl, fun r => by
            have hr := hηs (Fin.succ r); simp only [hds, Fin.castSucc_succ] at hr; exact hr⟩
        calc a + b + c₀ = (a₀ + b₀ + c₀) + B 0 * (a' + b') := by rw [hae, hbe]; ring
          _ = (v₀ + η' 0 * B 0) + B 0 * (a' + b') := by rw [h0.2]
          _ = v₀ + B 0 * (v' + c_top * mrPlace m B' m) := by rw [← hhi]; ring
          _ = v + c_top * mrPlace (m + 1) B (m + 1) := by rw [hve, hsh m]; ring
      · intro η₁ η₂ h10 h1s h20 h2s
        have h01 := h1s 0; have h02 := h2s 0
        simp only [Fin.val_zero, hp0, Nat.div_one, Fin.castSucc_zero, h10, h20] at h01 h02
        have hs0 : η₁ (Fin.succ 0) = η₂ (Fin.succ 0) := Nat.eq_of_mul_eq_mul_right hB0p (by omega)
        have ht := (ih B' hB' a' b' v' (η₁ (Fin.succ 0)) c_top ha' hb' hv' h01.1 hc_top).2
          (fun i => η₁ (Fin.succ i)) (fun i => η₂ (Fin.succ i)) rfl
          (fun r => by have hr := h1s (Fin.succ r); simp only [hds, Fin.castSucc_succ] at hr; exact hr) hs0.symm
          (fun r => by have hr := h2s (Fin.succ r); simp only [hds, Fin.castSucc_succ] at hr; exact hr)
        exact funext (Fin.cases (h10.trans h20.symm) (fun i' => congrFun ht i'))
  have hm := hmain D B hB a b v c₀ c_top ha hb hv hc₀ hc_top
  refine ⟨hm.1, hm.2, ?_⟩
  -- Explicit prefix quotient carry recurrence when c₀ = 0
  intro hc0 heq d
  let mp := mrPlace D B
  have hPpos : ∀ k, 0 < mp k := fun k => (mrPlace_props D B).2.2.2.1 (fun t => by have := hB t; omega) k
  have hstep : mp (d.val + 1) = mp d.val * B d := (mrPlace_props D B).2.1 d
  have hmod_mul : ∀ x P M : ℕ, 0 < P → 0 < M → x % (P * M) = x % P + P * ((x / P) % M) := by
    intro x P M hP hM
    have h1 : x = x % P + P * ((x / P) % M) + (P * M) * (x / (P * M)) := by
      have hdiv : x / P = (x / P) % M + M * (x / (P * M)) := by rw [← Nat.div_div_eq_div_mul, add_comm]; exact (Nat.div_add_mod _ M).symm
      calc x = x % P + P * (x / P) := (Nat.mod_add_div x P).symm
        _ = x % P + P * ((x / P) % M + M * (x / (P * M))) := by congr 2
        _ = _ := by ring
    have hlt : x % P + P * ((x / P) % M) < P * M := by
      have := Nat.mod_lt x hP; have := Nat.mul_le_mul_left P (Nat.mod_lt (x / P) hM); linarith
    conv_lhs => rw [h1]; rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
  have hpref : ∀ k ≤ D, a % mp k + b % mp k = v % mp k + ((a % mp k + b % mp k) / mp k) * mp k ∧
      (a % mp k + b % mp k) / mp k ≤ 1 := by
    intro k hk; have hPk := hPpos k
    rcases (mrPlace_props D B).2.2.2.2.1 k D hk with ⟨q', hq'⟩
    have hmod_eq : (a % mp k + b % mp k) % mp k = v % mp k := by
      rw [Nat.add_mod_mod, Nat.mod_add_mod, heq, show v + c_top * mp D = v + mp k * (c_top * q') by dsimp only [mp]; rw [hq']; ring, Nat.add_mul_mod_self_left]
    have h1 := Nat.div_add_mod (a % mp k + b % mp k) (mp k); rw [hmod_eq] at h1
    have := Nat.div_lt_of_lt_mul (by have := Nat.mod_lt a hPk; have := Nat.mod_lt b hPk; omega : a % mp k + b % mp k < mp k * 2)
    exact ⟨by linarith, by omega⟩
  have hp1 := hpref d.val (Nat.le_of_lt d.isLt); have hp2 := hpref (d.val + 1) d.isLt
  have hBdp : 0 < B d := by have := hB d; omega
  have hPdp := hPpos d.val
  have hma := hmod_mul a (mp d.val) (B d) hPdp hBdp
  have hmb := hmod_mul b (mp d.val) (B d) hPdp hBdp
  have hmv := hmod_mul v (mp d.val) (B d) hPdp hBdp
  refine ⟨?_, hp2.2⟩
  apply Nat.eq_of_mul_eq_mul_left hPdp
  apply Nat.add_left_cancel (n := v % mp d.val)
  calc v % mp d.val + mp d.val * ((a / mp d.val) % B d + (b / mp d.val) % B d + (a % mp d.val + b % mp d.val) / mp d.val)
      = (v % mp d.val + ((a % mp d.val + b % mp d.val) / mp d.val) * mp d.val) +
        mp d.val * ((a / mp d.val) % B d) + mp d.val * ((b / mp d.val) % B d) := by ring
    _ = (a % mp d.val + mp d.val * ((a / mp d.val) % B d)) + (b % mp d.val + mp d.val * ((b / mp d.val) % B d)) := by rw [← hp1.1]; ring
    _ = a % mp (d.val + 1) + b % mp (d.val + 1) := by rw [hstep, ← hma, ← hmb]
    _ = v % mp (d.val + 1) + ((a % mp (d.val + 1) + b % mp (d.val + 1)) / mp (d.val + 1)) * mp (d.val + 1) := hp2.1
    _ = (v % mp d.val + mp d.val * ((v / mp d.val) % B d)) +
        ((a % mp (d.val + 1) + b % mp (d.val + 1)) / mp (d.val + 1)) * (mp d.val * B d) := by rw [hstep, hmv]
    _ = v % mp d.val + mp d.val * ((v / mp d.val) % B d + ((a % mp (d.val + 1) + b % mp (d.val + 1)) / mp (d.val + 1)) * B d) := by ring

end

section
set_option autoImplicit false

/-- For any mixed-radix base vector B with every B d ≥ 2, digit extraction and place-value summation
form mutually inverse bijections between natural numbers below mrPlace D B D and tuples with c d < B
d. -/
theorem mixedRadix_encode_decode :
    ∀ (D : ℕ), ∀ (B : Fin D → ℕ), (∀ (d : Fin D), (2 : ℕ) ≤ B d) → (∀ (a : ℕ), a < mrPlace D B D →
      Finset.sum (Finset.univ : Finset (Fin D)) (fun (d : Fin D) =>
      ((a / mrPlace D B (Fin.val d)) % B d) * mrPlace D B (Fin.val d)) = a) ∧ (∀ (c : Fin D →
      ℕ), (∀ (d : Fin D), c d < B d) → Finset.sum (Finset.univ : Finset (Fin D)) (fun (d : Fin D) =>
      c d * mrPlace D B (Fin.val d)) < mrPlace D B D ∧ (∀ (d : Fin D),
      ((Finset.sum (Finset.univ : Finset (Fin D)) (fun (t : Fin D) =>
      c t * mrPlace D B (Fin.val t))) / mrPlace D B (Fin.val d)) % B d = c d)) :=
  by
  intro D
  induction D with
  | zero =>
    intro B _
    have h0 : mrPlace 0 B 0 = 1 := (mrPlace_props 0 B).1
    exact ⟨fun a ha => by rw [h0] at ha; simp; omega,
      fun c _ => ⟨by rw [h0]; simp, fun d => Fin.elim0 d⟩⟩
  | succ n ih =>
    intro B hB
    let B' : Fin n → ℕ := fun r => B (Fin.succ r)
    have hB' : ∀ r : Fin n, 2 ≤ B' r := fun r => hB (Fin.succ r)
    have hB0p : 0 < B 0 := by have := hB 0; omega
    have hsh : ∀ k, mrPlace (n + 1) B (k + 1) = B 0 * mrPlace n B' k := fun k => (mrPlace_props n B').2.2.2.2.2 B k
    have hp0 : mrPlace (n + 1) B 0 = 1 := (mrPlace_props (n + 1) B).1
    have ihB := ih B' hB'
    constructor
    · intro a ha
      rw [Fin.sum_univ_succ]
      have ha' : a / B 0 < mrPlace n B' n := by
        rw [hsh n] at ha; exact Nat.div_lt_of_lt_mul ha
      have ht : ∀ r : Fin n, ((a / mrPlace (n + 1) B (Fin.succ r).val) % B (Fin.succ r)) * mrPlace (n + 1) B (Fin.succ r).val =
          B 0 * ((((a / B 0) / mrPlace n B' r.val) % B' r) * mrPlace n B' r.val) := fun r => by
        rw [Fin.val_succ, hsh r.val, Nat.div_div_eq_div_mul]; dsimp only [B']; ring
      simp only [Fin.val_zero, hp0, Nat.div_one, mul_one]
      rw [Finset.sum_congr rfl (fun r _ => ht r), ← Finset.mul_sum, ihB.1 (a / B 0) ha', add_comm]
      exact Nat.div_add_mod a (B 0)
    · intro c hc
      have ihc := ihB.2 (fun r => c (Fin.succ r)) (fun r => hc (Fin.succ r))
      set S' := Finset.univ.sum (fun r : Fin n => c (Fin.succ r) * mrPlace n B' r.val)
      have hS : Finset.univ.sum (fun d : Fin (n + 1) => c d * mrPlace (n + 1) B d.val) = c 0 + B 0 * S' := by
        rw [Fin.sum_univ_succ]; simp only [Fin.val_zero, hp0, mul_one, Fin.val_succ]
        rw [Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl (fun r _ => by rw [hsh r.val]; ring)
      rw [hS]
      have hlt : c 0 + B 0 * S' < mrPlace (n + 1) B (n + 1) := by
        rw [hsh n]
        have hc0 := hc 0
        have hle := Nat.mul_le_mul_left (B 0) ihc.1
        linarith
      refine ⟨hlt, fun d => Fin.cases ?_ ?_ d⟩
      · simp only [Fin.val_zero, hp0, Nat.div_one]
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hc 0)]
      · intro r
        have hd1 : (c 0 + B 0 * S') / B 0 = S' := by
          rw [Nat.add_mul_div_left (c 0) S' hB0p, Nat.div_eq_of_lt (hc 0), zero_add]
        simp only [Fin.val_succ]
        rw [hsh r.val, ← Nat.div_div_eq_div_mul, hd1]
        exact ihc.2 r

end

end Erdos66

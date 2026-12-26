module

public import Erdos66.Planes.Parabolas

/-! # Choosing the slopes and the prime progression for sixteen planes -/

@[expose] public section

namespace Erdos66

/-- For every count N and lower bound B, there exists a strictly increasing family of N primes all
strictly greater than B. -/
theorem exists_strictlyIncreasing_primes_gt :
    ∀ (N : ℕ), ∀ (B : ℕ), ∃ (P : Fin N → ℕ), (∀ (i : Fin N), Nat.Prime (P i) ∧ B < P i) ∧
      (∀ (i : Fin N), ∀ (j : Fin N), Fin.val i < Fin.val j → P i < P j) := by
  intro N
  induction N with
  | zero =>
    intro B
    exact ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ n ih =>
    intro B
    rcases ih B with ⟨P, hP_pr, hP_inc⟩
    let bound : ℕ := if h : n = 0 then B + 1 else P ⟨n - 1, Nat.sub_lt (Nat.pos_of_ne_zero h) Nat.zero_lt_one⟩ + 1
    rcases Nat.exists_infinite_primes bound with ⟨q, hq_ge, hq_pr⟩
    have hq_gt_B : B < q := by
      have hq' : (if h : n = 0 then B + 1 else P ⟨n - 1, Nat.sub_lt (Nat.pos_of_ne_zero h) Nat.zero_lt_one⟩ + 1) ≤ q := hq_ge
      by_cases hn : n = 0
      · rw [dite_eq_left hn] at hq'; omega
      · rw [dite_eq_right hn] at hq'
        have hl := (hP_pr ⟨n - 1, Nat.sub_lt (Nat.pos_of_ne_zero hn) Nat.zero_lt_one⟩).2; omega
    have hq_gt_P : ∀ i : Fin n, P i < q := by
      intro i
      have hn : n ≠ 0 := by have hi := i.isLt; omega
      have hq' : (if h : n = 0 then B + 1 else P ⟨n - 1, Nat.sub_lt (Nat.pos_of_ne_zero h) Nat.zero_lt_one⟩ + 1) ≤ q := hq_ge
      rw [dite_eq_right hn] at hq'
      by_cases hi : i.val = n - 1
      · have heq : i = ⟨n - 1, Nat.sub_lt (Nat.pos_of_ne_zero hn) Nat.zero_lt_one⟩ := Fin.ext hi
        rw [heq]; omega
      · have hltP := hP_inc i ⟨n - 1, Nat.sub_lt (Nat.pos_of_ne_zero hn) Nat.zero_lt_one⟩ (by have h := i.isLt; simp only; omega)
        omega
    let P' : Fin (n + 1) → ℕ := Fin.snoc P q
    exists P'
    constructor
    · intro i
      exact Fin.lastCases (by simp only [P', Fin.snoc_last]; exact ⟨hq_pr, hq_gt_B⟩)
        (fun i' => by simp only [P', Fin.snoc_castSucc]; exact hP_pr i') i
    · intro i j
      have hjl : i.val < (Fin.last n).val → P' i < P' (Fin.last n) :=
        Fin.lastCases (fun h => False.elim (Nat.lt_irrefl n h))
          (fun i' h => by simp only [P', Fin.snoc_castSucc, Fin.snoc_last]; exact hq_gt_P i') i
      have hjc : ∀ j' : Fin n, i.val < (Fin.castSucc j').val → P' i < P' (Fin.castSucc j') := fun j' =>
        Fin.lastCases (fun h => by simp only [Fin.val_last, Fin.val_castSucc] at h; have hj' := j'.isLt; omega)
          (fun i' h => by simp only [P', Fin.snoc_castSucc]; exact hP_inc i' j' h) i
      exact Fin.lastCases hjl hjc j

/-- Given any finite list of residue-modulus pairs with positive, pairwise coprime moduli, there
exists a positive natural number simultaneously congruent to each residue modulo its corresponding
modulus. -/
theorem nat_crt_list :
    ∀ (L : List (Prod ℕ ℕ)), (∀ (x : Prod ℕ ℕ), x ∈ L → 1 ≤ Prod.snd x) → (∀ (i : Fin (List.length L)),
      ∀ (j : Fin (List.length L)), i ≠ j → Nat.Coprime (Prod.snd (List.get L i)) (Prod.snd
      (List.get L j))) → ∃ (a : ℕ), 1 ≤ a ∧ (∀ (x : Prod ℕ ℕ), x ∈ L →
      Nat.ModEq (Prod.snd x) a (Prod.fst x)) := by
  intro L
  induction L with
  | nil =>
    intro hpos hcop
    exact ⟨1, le_refl 1, fun x hx => False.elim (List.not_mem_nil hx)⟩
  | cons hd tl ih =>
    intro hpos hcop
    have hpos_tl : ∀ x ∈ tl, 1 ≤ x.2 := fun x hx => hpos x (List.mem_cons_of_mem hd hx)
    have hcop_tl : ∀ (i j : Fin tl.length), i ≠ j → Nat.Coprime (tl.get i).2 (tl.get j).2 := fun i j hij =>
      hcop (Fin.succ i) (Fin.succ j) (fun h => hij (Fin.succ_injective tl.length h))
    rcases ih hpos_tl hcop_tl with ⟨a', ha'_pos, ha'_mod⟩
    set M : ℕ := (tl.map Prod.snd).prod
    have hM_pos : 1 ≤ M := by
      have haux : ∀ xs : List (ℕ × ℕ), (∀ x ∈ xs, 1 ≤ x.2) → 1 ≤ (xs.map Prod.snd).prod := by
        intro xs; induction xs with
        | nil => intro h; simp
        | cons y ys ihy =>
          intro h; simp only [List.map_cons, List.prod_cons]
          exact Nat.mul_pos (h y List.mem_cons_self) (ihy (fun z hz => h z (List.mem_cons_of_mem y hz)))
      exact haux tl hpos_tl
    have hcop_hd_M : Nat.Coprime hd.2 M := by
      have hall : ∀ x ∈ tl, Nat.Coprime hd.2 x.2 := by
        intro x hx; rcases List.mem_iff_get.mp hx with ⟨i, rfl⟩
        exact hcop 0 (Fin.succ i) (Fin.succ_ne_zero i).symm
      have haux : ∀ xs : List (ℕ × ℕ), (∀ x ∈ xs, Nat.Coprime hd.2 x.2) → Nat.Coprime hd.2 (xs.map Prod.snd).prod := by
        intro xs; induction xs with
        | nil => intro h; simp
        | cons y ys ihy =>
          intro h; simp only [List.map_cons, List.prod_cons]
          exact (h y List.mem_cons_self).mul_right (ihy (fun z hz => h z (List.mem_cons_of_mem y hz)))
      exact haux tl hall
    let cr := Nat.chineseRemainder hcop_hd_M hd.1 a'
    have hmul : 1 ≤ hd.2 * M := Nat.mul_pos (hpos hd List.mem_cons_self) hM_pos
    exists cr.val + hd.2 * M
    constructor
    · omega
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hxtl
      · exact Nat.ModEq.trans (by rw [Nat.ModEq, Nat.add_mul_mod_self_left]) cr.property.1
      · have hdvd : x.2 ∣ M := List.dvd_prod (List.mem_map.mpr ⟨x, hxtl, rfl⟩)
        have hM : Nat.ModEq M (cr.val + hd.2 * M) a' :=
          Nat.ModEq.trans (by rw [Nat.ModEq, Nat.add_mul_mod_self_right]) cr.property.2
        exact (Nat.ModEq.of_dvd hdvd hM).trans (ha'_mod x hxtl)

/-- If every prime divisor r of a positive natural number u satisfies jacobiSym (r : ℤ) p = 1 modulo
an odd prime p, then jacobiSym (u : ℤ) p = 1. -/
theorem jacobiSym_nat_eq_one_of_primes :
    ∀ (p : ℕ), Nat.Prime p → p ≠ 2 → ∀ (u : ℕ), 1 ≤ u → (∀ (r : ℕ), Nat.Prime r → u % r = 0 →
      jacobiSym (r : ℤ) p = (1 : ℤ)) → jacobiSym (u : ℤ) p = (1 : ℤ) := by
  intro p hp hp2 u
  induction u using Nat.strong_induction_on with
  | ind u ih =>
    intro hu hpr
    by_cases hu1 : u = 1
    · subst hu1; simp [jacobiSym.one_left]
    · set r := Nat.minFac u
      have hr : Nat.Prime r := Nat.minFac_prime hu1
      have hdvd : r ∣ u := Nat.minFac_dvd u
      have hu_eq : u = r * (u / r) := (Nat.mul_div_cancel' hdvd).symm
      have hq_pos : 1 ≤ u / r := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) hr.pos
      have hjac_q : jacobiSym ((u / r : ℕ) : ℤ) p = 1 := ih (u / r) (Nat.div_lt_self (by omega) hr.one_lt) hq_pos
        (fun q hq hm => hpr q hq (Nat.mod_eq_zero_of_dvd (dvd_trans (Nat.dvd_of_mod_eq_zero hm) (Nat.div_dvd_of_dvd hdvd))))
      rw [hu_eq, Nat.cast_mul, jacobiSym.mul_left, hpr r hr (Nat.mod_eq_zero_of_dvd hdvd), hjac_q, mul_one]

/-- Every prime and every product of two distinct primes is at least 2 and not divisible by any
square d² with d ≥ 2. -/
theorem nat_sqfree_prime_and_prod2 :
    (∀ (p1 : ℕ), Nat.Prime p1 → 2 ≤ p1 ∧ (∀ (d : ℕ), 2 ≤ d → p1 % (d * d) ≠ 0)) ∧ (∀ (p1 : ℕ),
      ∀ (p2 : ℕ), Nat.Prime p1 → Nat.Prime p2 → p1 ≠ p2 → 2 ≤ p1 * p2 ∧ (∀ (d : ℕ), 2 ≤ d →
      (p1 * p2) % (d * d) ≠ 0)) := by
  constructor
  · intro p1 hp1
    exact ⟨hp1.two_le, fun d hd hmod => by
      have hdvd : d * d ∣ p1 := Nat.dvd_of_mod_eq_zero hmod
      have hdd_eq : d * d = p1 := Or.resolve_left (hp1.eq_one_or_self_of_dvd (d * d) hdvd) (by nlinarith)
      rcases hp1.eq_one_or_self_of_dvd d (dvd_trans (dvd_mul_right d d) hdvd) with h1 | h2
      · omega
      · subst h2; nlinarith⟩
  · intro p1 p2 hp1 hp2 hne
    exact ⟨by have h1 := hp1.two_le; have h2 := hp2.two_le; nlinarith, fun d hd hmod => by
      have hdvd : d * d ∣ p1 * p2 := Nat.dvd_of_mod_eq_zero hmod
      set r := Nat.minFac d
      have hr : Nat.Prime r := Nat.minFac_prime (by omega)
      have hr2 : r * r ∣ p1 * p2 := dvd_trans (Nat.mul_dvd_mul (Nat.minFac_dvd d) (Nat.minFac_dvd d)) hdvd
      rcases hr.dvd_mul.mp (dvd_trans (dvd_mul_right r r) hr2) with h1 | h2
      · have heq := (Nat.prime_dvd_prime_iff_eq hr hp1).mp h1; subst heq
        exact hne ((Nat.prime_dvd_prime_iff_eq hr hp2).mp (Nat.dvd_of_mul_dvd_mul_left hr.pos hr2))
      · have heq := (Nat.prime_dvd_prime_iff_eq hr hp2).mp h2; subst heq
        rw [mul_comm p1 r] at hr2
        exact hne ((Nat.prime_dvd_prime_iff_eq hr hp1).mp (Nat.dvd_of_mul_dvd_mul_left hr.pos hr2)).symm⟩

/-- For any δ ∈ (0, 1/2), constructs recursive 16-plane parameters m_i = r_i^4 ≥ 2 and k_i = r_i^3 =
⌈m_i^(3/4)⌉ satisfying positive flatness lower bounds L_i > 0, upper bounds U_i < 2 m_i, product
flatness ratio ∏_i (U_i / L_i) ≤ 1 + δ/20, collision-fraction budget ∑_i ((4 k_i + 12) / L_i) ∏_j
(U_j / L_j) ≤ δ/20, and labeled-tree exponent budget ∑_i (2 N_i / k_i²) ≤ δ/4. -/
theorem hierarchical_plane_params :
    ∀ (δ : ℝ), (0 : ℝ) < δ → δ < (1 : ℝ) / (2 : ℝ) → ∃ (m : Fin 16 → ℕ), ∃ (k : Fin 16 →
      ℕ), (∀ (i : Fin 16), 2 ≤ m i ∧ k i = Nat.ceil (Real.rpow ((m i : ℕ) : ℝ) ((3 : ℝ) / (4 : ℝ)))) ∧
      ∀ (L : Fin 16 → ℝ), (∀ (i : Fin 16), L i = ((m i : ℕ) : ℝ) - ((8 : ℝ) * Real.sqrt
      (((m i : ℕ) : ℝ) * Real.log ((m i : ℕ) : ℝ)) + (6 : ℝ))) → ∀ (U_b : Fin 16 →
      ℝ), (∀ (i : Fin 16), U_b i = ((m i : ℕ) : ℝ) + ((8 : ℝ) * Real.sqrt (((m i : ℕ) : ℝ) * Real.log
      ((m i : ℕ) : ℝ)) + (6 : ℝ))) → ∀ (N_nd : Fin 16 → ℕ), (∀ (i : Fin 16), N_nd i =
      (2 : ℕ) ^ (50 : ℕ) * Finset.prod (Finset.filter (fun (j : Fin 16) => Fin.val j ≤
      Fin.val i) (Finset.univ : Finset (Fin 16))) (fun (j : Fin 16) => (2 : ℕ) * m j)) →
      (∀ (i : Fin 16), (0 : ℝ) < L i ∧ U_b i < (2 : ℝ) * ((m i : ℕ) : ℝ)) ∧
      Finset.prod (Finset.univ : Finset (Fin 16)) (fun (i : Fin 16) => U_b i / L i) ≤
      (1 : ℝ) + δ / (20 : ℝ) ∧ Finset.sum (Finset.univ : Finset (Fin 16)) (fun (i : Fin 16) =>
      (((4 * k i + 12 : ℕ) : ℝ) / L i) * Finset.prod (Finset.univ : Finset (Fin 16)) (fun
      (j : Fin 16) => U_b j / L j)) ≤ δ / (20 : ℝ) ∧ Finset.sum (Finset.univ : Finset (Fin 16)) (fun
      (i : Fin 16) => (((2 * N_nd i : ℕ) : ℝ) / (((k i) ^ (2 : ℕ) : ℕ) : ℝ))) ≤ δ / (4 : ℝ) := by
  intro δ hδ_pos hδ_lt
  set B₀ : ℕ := Nat.ceil (1 / δ) + 1
  have hB0_ge3 : 3 ≤ B₀ := by
    have h1 : (2 : ℝ) < 1 / δ := by rw [lt_div_iff₀ hδ_pos]; linarith
    have : 2 < Nat.ceil (1 / δ) := Nat.cast_lt.mp (lt_of_lt_of_le h1 (Nat.le_ceil _))
    omega
  have hB0_rpos : (0 : ℝ) < B₀ := by exact_mod_cast (by omega : 0 < B₀)
  have hB0_inv : (1 : ℝ) / B₀ < δ := by
    have hgt : 1 / δ < (B₀ : ℝ) := by have := Nat.le_ceil (1 / δ); simp only [B₀, Nat.cast_add, Nat.cast_one]; linarith
    rw [div_lt_iff₀ hB0_rpos]; linarith [(div_lt_iff₀ hδ_pos).mp hgt]
  -- Define r_seq inductively by r_seq 0 = 2^58 * B₀ and r_seq (n + 1) = 2 * (r_seq n)^5.
  obtain ⟨r_seq, hr0, hrs⟩ : ∃ r_seq : ℕ → ℕ, r_seq 0 = 2 ^ 58 * B₀ ∧ ∀ n, r_seq (n + 1) = 2 * r_seq n ^ 5 :=
    ⟨fun n => Nat.iterate (fun x => 2 * x ^ 5) n (2 ^ 58 * B₀), rfl,
     fun n => Function.iterate_succ_apply' (fun x => 2 * x ^ 5) n (2 ^ 58 * B₀)⟩
  have hbase_pos : 0 < 2 ^ 58 * B₀ := Nat.mul_pos (pow_pos (by norm_num) 58) (by omega)
  have hr_ge : ∀ n, 2 ^ 58 * B₀ ≤ r_seq n := fun n => by
    induction n with
    | zero => rw [hr0]
    | succ n ih => rw [hrs]; have := Nat.le_self_pow (by omega : 5 ≠ 0) (r_seq n); omega
  have hr_prod : ∀ n, r_seq n = 2 ^ 58 * B₀ * (Finset.range n).prod (fun j => 2 * r_seq j ^ 4) := fun n => by
    induction n with
    | zero => simp [hr0]
    | succ n ih => rw [Finset.prod_range_succ, ← mul_assoc, ← ih, hrs]; ring
  let r : Fin 16 → ℕ := fun i => r_seq i.val
  let m : Fin 16 → ℕ := fun i => r i ^ 4
  let k : Fin 16 → ℕ := fun i => r i ^ 3
  have hr_lb : ∀ i, 2 ^ 58 * B₀ ≤ r i := fun i => hr_ge i.val
  have hm_ge2 : ∀ i, 2 ≤ m i := fun i => by
    have h2 : 2 ≤ 2 ^ 58 := Nat.le_self_pow (by omega) 2
    have hri : 2 ≤ r i := le_trans (by have := Nat.mul_le_mul h2 (by omega : 1 ≤ B₀); omega) (hr_lb i)
    exact le_trans (by norm_num : 2 ≤ 2 ^ 4) (Nat.pow_le_pow_left hri 4)
  have hk_ceil : ∀ i, k i = Nat.ceil (((m i : ℕ) : ℝ) ^ ((3 : ℝ) / 4)) := fun i => by
    have hr_nn : (0 : ℝ) ≤ r i := Nat.cast_nonneg _
    have hrew : ((m i : ℕ) : ℝ) ^ ((3 : ℝ) / 4) = ((k i : ℕ) : ℝ) := by
      dsimp only [m, k]; rw [Nat.cast_pow, Nat.cast_pow]
      calc ((r i : ℝ) ^ (4 : ℕ)) ^ ((3 : ℝ) / 4)
          = ((r i : ℝ) ^ ((4 : ℕ) : ℝ)) ^ ((3 : ℝ) / 4) := by rw [Real.rpow_natCast]
        _ = (r i : ℝ) ^ (((4 : ℕ) : ℝ) * (3 / 4)) := (Real.rpow_mul hr_nn _ _).symm
        _ = (r i : ℝ) ^ ((3 : ℕ) : ℝ) := by congr 1; norm_num
        _ = (r i : ℝ) ^ (3 : ℕ) := Real.rpow_natCast _ 3
    rw [hrew, Nat.ceil_natCast]
  refine ⟨m, k, fun i => ⟨hm_ge2 i, hk_ceil i⟩, fun L hL U_b hU N_nd hN => ?_⟩
  -- Opaque constants C58 = 2^58 and η = 22 / (C58 * B₀) keep arithmetic fast.
  obtain ⟨C58, hC58⟩ : ∃ C58 : ℝ, C58 = (2 : ℝ) ^ (58 : ℕ) := ⟨_, rfl⟩
  have h258_pos : (0 : ℝ) < C58 := by rw [hC58]; exact pow_pos (by norm_num) 58
  have hden_pos : (0 : ℝ) < C58 * B₀ := mul_pos h258_pos hB0_rpos
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = 22 / (C58 * B₀) := ⟨_, rfl⟩
  have hη_pos : 0 < η := by rw [hη]; exact div_pos (by norm_num) hden_pos
  have hη_lt : η < δ / 2000 := by
    have h258 : (44000 : ℝ) < C58 := by rw [hC58]; norm_num
    have h2 : 22 / C58 < 1 / 2000 := by rw [div_lt_div_iff₀ h258_pos (by norm_num)]; linarith
    calc η = (22 / C58) * (1 / B₀) := by rw [hη]; ring
      _ ≤ (1 / 2000) * (1 / B₀) := mul_le_mul_of_nonneg_right h2.le (by positivity)
      _ < (1 / 2000) * δ := mul_lt_mul_of_pos_left hB0_inv (by norm_num)
      _ = δ / 2000 := by ring
  have hri_ge : ∀ i, C58 * B₀ ≤ (r i : ℝ) := fun i => by
    rw [hC58]; simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using (Nat.cast_le (α := ℝ)).mpr (hr_lb i)
  have hri_ge1 : ∀ i, (1 : ℝ) ≤ r i := fun i => by
    have h21 : (1 : ℝ) ≤ C58 := by rw [hC58]; norm_num
    have hB1 : (1 : ℝ) ≤ B₀ := by exact_mod_cast (by omega : 1 ≤ B₀)
    nlinarith [hri_ge i]
  -- Bound flatness error E_i = 8 √(m_i log m_i) + 6 ≤ η m_i.
  have hE_le : ∀ i, 8 * Real.sqrt ((m i : ℝ) * Real.log (m i)) + 6 ≤ η * m i := fun i => by
    have h1 := hri_ge1 i; have hnn : (0 : ℝ) ≤ r i := by linarith
    have hm_eq : (m i : ℝ) = (r i : ℝ) ^ 4 := by dsimp only [m]; rw [Nat.cast_pow]
    have hlog_m : Real.log (m i : ℝ) = 4 * Real.log (r i) := by rw [hm_eq, Real.log_pow]; ring
    have hrad : (m i : ℝ) * Real.log (m i) ≤ (2 * (r i : ℝ) ^ 3) ^ 2 := by
      rw [hlog_m, hm_eq]
      have hlr : Real.log (r i : ℝ) ≤ r i := Real.log_le_self hnn
      have hstep1 : (r i : ℝ) ^ 4 * (4 * Real.log (r i)) ≤ 4 * (r i : ℝ) ^ 5 := by
        nlinarith [pow_nonneg hnn 4]
      have hstep2 : (r i : ℝ) ^ 5 ≤ (r i : ℝ) ^ 6 := by nlinarith [pow_nonneg hnn 5]
      nlinarith [show (2 * (r i : ℝ) ^ 3) ^ 2 = 4 * (r i : ℝ) ^ 6 by ring]
    have hsq : Real.sqrt ((m i : ℝ) * Real.log (m i)) ≤ 2 * (r i : ℝ) ^ 3 :=
      le_trans (Real.sqrt_le_sqrt hrad) (le_of_eq (Real.sqrt_sq (by positivity)))
    have hr3_ge1 : (1 : ℝ) ≤ (r i : ℝ) ^ 3 := one_le_pow₀ h1
    have hdiv : 22 * (r i : ℝ) ^ 3 ≤ η * m i := by
      rw [hm_eq, hη, div_mul_eq_mul_div, le_div_iff₀ hden_pos]
      nlinarith [mul_le_mul_of_nonneg_left (hri_ge i) (pow_nonneg hnn 3)]
    linarith
  -- Deduce L_i ≥ (1 - η) m_i ≥ m_i/2 > 0, U_i ≤ (1 + η) m_i < 2 m_i, and U_i/L_i ≤ 1 + 3 η.
  have hLU : ∀ i, (1 - η) * m i ≤ L i ∧ (m i : ℝ) / 2 ≤ L i ∧ 0 < L i ∧ U_b i < 2 * m i ∧ U_b i / L i ≤ 1 + 3 * η := fun i => by
    have hmp : (0 : ℝ) < m i := by exact_mod_cast (by have := hm_ge2 i; omega : 0 < m i)
    have hE := hE_le i
    have hL1 : (1 - η) * m i ≤ L i := by rw [hL i]; linarith
    have hL2 : (m i : ℝ) / 2 ≤ L i := by
      have : (1 / 2 : ℝ) * m i ≤ (1 - η) * m i := mul_le_mul_of_nonneg_right (by linarith) hmp.le
      linarith
    have hU1 : U_b i ≤ (1 + η) * m i := by rw [hU i]; linarith
    refine ⟨hL1, hL2, by linarith, by linarith [mul_lt_mul_of_pos_right (by linarith : 1 + η < 2) hmp], ?_⟩
    rw [div_le_iff₀ (by linarith)]
    have hsq : 3 * η * η ≤ η := le_trans (mul_le_mul_of_nonneg_right (by linarith : (3 : ℝ) * η ≤ 1) hη_pos.le) (by linarith)
    have hcoef : 1 + η ≤ (1 + 3 * η) * (1 - η) := by linarith [show (1 + 3 * η) * (1 - η) = 1 + 2 * η - 3 * η * η by ring]
    have hm1 := mul_le_mul_of_nonneg_right hcoef hmp.le
    have hm2 := mul_le_mul_of_nonneg_left hL1 (by linarith : (0 : ℝ) ≤ 1 + 3 * η)
    linarith [show ((1 + 3 * η) * (1 - η)) * m i = (1 + 3 * η) * ((1 - η) * m i) by ring]
  -- Product flatness ratio ∏ (U_i / L_i) ≤ (1 + 3 η)^16 ≤ 1 + 63 η < 1 + δ/20.
  have hprod_le : Finset.univ.prod (fun i : Fin 16 => U_b i / L i) ≤ 1 + δ / 20 := by
    have hpow : Finset.univ.prod (fun i : Fin 16 => U_b i / L i) ≤ (1 + 3 * η) ^ 16 := by
      calc Finset.univ.prod (fun i : Fin 16 => U_b i / L i)
          ≤ Finset.univ.prod (fun _ : Fin 16 => 1 + 3 * η) :=
            Finset.prod_le_prod₀ (fun i _ => div_nonneg (by rw [hU i]; have := (hLU i).2.2.1; rw [hL i] at this; linarith [Real.sqrt_nonneg ((m i : ℝ) * Real.log (m i))]) (hLU i).2.2.1.le)
              (fun i _ => (hLU i).2.2.2.2)
        _ = (1 + 3 * η) ^ 16 := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    set x := 3 * η
    have hx2 : x ^ 2 ≤ (1 / 1000 : ℝ) * x := by rw [sq]; exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have h2 : (1 + x) ^ 2 ≤ 1 + (21 / 10 : ℝ) * x := by linarith [show (1 + x) ^ 2 = 1 + 2 * x + x ^ 2 by ring]
    have h4 : (1 + x) ^ 4 ≤ 1 + (45 / 10 : ℝ) * x := by
      have : (1 + x) ^ 4 ≤ (1 + (21 / 10 : ℝ) * x) ^ 2 := by
        rw [show (1 + x) ^ 4 = ((1 + x) ^ 2) ^ 2 by ring]; exact pow_le_pow_left₀ (sq_nonneg _) h2 2
      linarith [show (1 + (21 / 10 : ℝ) * x) ^ 2 = 1 + 42 / 10 * x + 441 / 100 * x ^ 2 by ring]
    have h8 : (1 + x) ^ 8 ≤ 1 + 10 * x := by
      have : (1 + x) ^ 8 ≤ (1 + (45 / 10 : ℝ) * x) ^ 2 := by
        rw [show (1 + x) ^ 8 = ((1 + x) ^ 4) ^ 2 by ring]; exact pow_le_pow_left₀ (pow_nonneg (by linarith) 4) h4 2
      linarith [show (1 + (45 / 10 : ℝ) * x) ^ 2 = 1 + 9 * x + 2025 / 100 * x ^ 2 by ring]
    have h16 : (1 + x) ^ 16 ≤ (1 + 10 * x) ^ 2 := by
      rw [show (1 + x) ^ 16 = ((1 + x) ^ 8) ^ 2 by ring]; exact pow_le_pow_left₀ (pow_nonneg (by linarith) 8) h8 2
    linarith [show (1 + 10 * x) ^ 2 = 1 + 20 * x + 100 * x ^ 2 by ring]
  -- Collision-fraction budget ≤ δ/20.
  have hcol_le : Finset.univ.sum (fun i : Fin 16 => (((4 * k i + 12 : ℕ) : ℝ) / L i) * Finset.univ.prod (fun j => U_b j / L j)) ≤ δ / 20 := by
    have hpn : 0 ≤ Finset.univ.prod (fun j : Fin 16 => U_b j / L j) :=
      Finset.prod_nonneg fun j _ => div_nonneg (by rw [hU j]; have := (hLU j).2.2.1; rw [hL j] at this; linarith [Real.sqrt_nonneg ((m j : ℝ) * Real.log (m j))]) (hLU j).2.2.1.le
    have hterm : ∀ i : Fin 16, (((4 * k i + 12 : ℕ) : ℝ) / L i) * Finset.univ.prod (fun j => U_b j / L j) ≤ δ / 320 := fun i => by
      have h1 := hri_ge1 i; have hLp := (hLU i).2.2.1; have hLh := (hLU i).2.1
      have hnum : ((4 * k i + 12 : ℕ) : ℝ) ≤ 16 * (r i : ℝ) ^ 3 := by
        push_cast; dsimp only [k]; rw [Nat.cast_pow]; linarith [one_le_pow₀ (n := 3) h1]
      have hfr : ((4 * k i + 12 : ℕ) : ℝ) / L i ≤ 32 / r i := by
        rw [div_le_div_iff₀ hLp (by linarith)]
        have hm_eq : (m i : ℝ) = (r i : ℝ) ^ 4 := by dsimp only [m]; rw [Nat.cast_pow]
        rw [hm_eq] at hLh
        have hm1 := mul_le_mul_of_nonneg_right hnum (by linarith : (0 : ℝ) ≤ r i)
        have hm2 := mul_le_mul_of_nonneg_left hLh (by norm_num : (0 : ℝ) ≤ 32)
        linarith [show 16 * (r i : ℝ) ^ 3 * r i = 32 * ((r i : ℝ) ^ 4 / 2) by ring]
      have h32 : 32 / (r i : ℝ) ≤ δ / 640 := by
        have h1' : 32 / (r i : ℝ) ≤ 32 / (C58 * B₀) := div_le_div_of_nonneg_left (by norm_num) hden_pos (hri_ge i)
        have h2' : 32 / C58 ≤ 1 / 640 := by rw [div_le_div_iff₀ h258_pos (by norm_num), hC58]; norm_num
        calc 32 / (r i : ℝ) ≤ (32 / C58) * (1 / B₀) := by rw [show 32 / (C58 * B₀) = (32 / C58) * (1 / B₀) by ring] at h1'; exact h1'
          _ ≤ (1 / 640) * (1 / B₀) := mul_le_mul_of_nonneg_right h2' (by positivity)
          _ ≤ (1 / 640) * δ := mul_le_mul_of_nonneg_left hB0_inv.le (by norm_num)
          _ = δ / 640 := by ring
      have hfn : 0 ≤ ((4 * k i + 12 : ℕ) : ℝ) / L i := div_nonneg (Nat.cast_nonneg _) hLp.le
      linarith [mul_le_mul (le_trans hfr h32) (by linarith : Finset.univ.prod (fun j : Fin 16 => U_b j / L j) ≤ 2) hpn (by linarith)]
    calc Finset.univ.sum (fun i : Fin 16 => (((4 * k i + 12 : ℕ) : ℝ) / L i) * Finset.univ.prod (fun j => U_b j / L j))
        ≤ Finset.univ.sum (fun _ : Fin 16 => δ / 320) := Finset.sum_le_sum fun i _ => hterm i
      _ = δ / 20 := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; norm_num; ring
  -- Labeled-tree exponent budget: 64 * B₀ * (2 * N_nd i) = (r i)^5, so 2 N_nd i / k_i^2 ≤ δ/64.
  have htree_le : Finset.univ.sum (fun i : Fin 16 => ((2 * N_nd i : ℕ) : ℝ) / (((k i) ^ 2 : ℕ) : ℝ)) ≤ δ / 4 := by
    have hterm : ∀ i : Fin 16, ((2 * N_nd i : ℕ) : ℝ) / (((k i) ^ 2 : ℕ) : ℝ) ≤ δ / 64 := fun i => by
      have hpe : (Finset.univ.filter fun j : Fin 16 => j.val ≤ i.val).prod (fun j => 2 * m j) =
          (Finset.range (i.val + 1)).prod (fun n => 2 * r_seq n ^ 4) :=
        Finset.prod_nbij Fin.val (fun j hj => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hj).2))
          (fun _ _ _ _ h => Fin.ext h)
          (fun n hn => ⟨⟨n, by have := Finset.mem_range.mp hn; have := i.isLt; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; have := Finset.mem_range.mp hn; omega⟩, rfl⟩) (fun _ _ => rfl)
      have hN_id : 64 * B₀ * (2 * N_nd i) = r i ^ 5 := by
        rw [hN i, hpe, Finset.prod_range_succ]
        have := hr_prod i.val
        have hs : 64 * B₀ * (2 * (2 ^ 50 * ((Finset.range i.val).prod (fun n => 2 * r_seq n ^ 4) * (2 * r_seq i.val ^ 4)))) =
            (2 ^ 58 * B₀ * (Finset.range i.val).prod (fun n => 2 * r_seq n ^ 4)) * r_seq i.val ^ 4 := by ring
        rw [hs, ← this]; dsimp only [r]; ring
      have hc : (64 : ℝ) * B₀ * ((2 * N_nd i : ℕ) : ℝ) = (r i : ℝ) ^ 5 := by
        simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using congrArg (Nat.cast (R := ℝ)) hN_id
      have hk2 : (((k i) ^ 2 : ℕ) : ℝ) = (r i : ℝ) ^ 6 := by dsimp only [k]; rw [Nat.cast_pow, Nat.cast_pow]; ring
      have hk2p : (0 : ℝ) < (((k i) ^ 2 : ℕ) : ℝ) := by rw [hk2]; exact pow_pos (by linarith [hri_ge1 i]) 6
      have hval : ((2 * N_nd i : ℕ) : ℝ) / (((k i) ^ 2 : ℕ) : ℝ) ≤ 1 / (64 * B₀) := by
        rw [div_le_div_iff₀ hk2p (by positivity), hk2, one_mul]
        have h1 := mul_le_mul_of_nonneg_left (hri_ge1 i) (pow_nonneg (by linarith [hri_ge1 i] : (0 : ℝ) ≤ r i) 5)
        linarith [show (r i : ℝ) ^ 5 * (r i : ℝ) = (r i : ℝ) ^ 6 by ring,
                  show ((2 * N_nd i : ℕ) : ℝ) * (64 * (B₀ : ℝ)) = 64 * B₀ * ((2 * N_nd i : ℕ) : ℝ) by ring]
      calc ((2 * N_nd i : ℕ) : ℝ) / (((k i) ^ 2 : ℕ) : ℝ) ≤ (1 / 64) * (1 / B₀) := by rw [show (1 : ℝ) / (64 * B₀) = (1 / 64) * (1 / B₀) by ring] at hval; exact hval
        _ ≤ (1 / 64) * δ := mul_le_mul_of_nonneg_left hB0_inv.le (by norm_num)
        _ = δ / 64 := by ring
    calc Finset.univ.sum (fun i : Fin 16 => ((2 * N_nd i : ℕ) : ℝ) / (((k i) ^ 2 : ℕ) : ℝ))
        ≤ Finset.univ.sum (fun _ : Fin 16 => δ / 64) := Finset.sum_le_sum fun i _ => hterm i
      _ = δ / 4 := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; norm_num; ring
  exact ⟨fun i => ⟨(hLU i).2.2.1, (hLU i).2.2.2.1⟩, hprod_le, hcol_le, htree_le⟩

/-- For any k-tuple of slope counts m_i ≥ 2, there exist positive base offsets t_i and pairwise
distinct odd primes q_{i, s} > m_i such that each q_{i, s} divides t_i + s to the exact first power
and divides no other slope t_{i'} + s' across all planes. -/
theorem ap_multiPlane_private_primes_t :
    ∀ (k : ℕ), ∀ (m : Fin k → ℕ), (∀ (i : Fin k), 2 ≤ m i) → ∃ (t : Fin k → ℕ),
      ∃ (q : ∀ (i : Fin k), Fin (m i) → ℕ), (∀ (i : Fin k), 1 ≤ t i) ∧ (∀ (i : Fin k),
      ∀ (s : Fin (m i)), Nat.Prime (q i s) ∧ 2 < q i s ∧ m i < q i s) ∧ (∀ (i : Fin k),
      ∀ (s : Fin (m i)), ∀ (i' : Fin k), ∀ (s' : Fin (m i')), i ≠ i' → q i s ≠ q i' s') ∧
      (∀ (i : Fin k), ∀ (s : Fin (m i)), ∀ (s' : Fin (m i)), s ≠ s' → q i s ≠ q i s') ∧ (∀ (i : Fin k),
      ∀ (s : Fin (m i)), (t i + Fin.val s) % q i s = 0 ∧ (t i + Fin.val s) % (q i s * q i s) ≠ 0) ∧
      (∀ (i : Fin k), ∀ (s : Fin (m i)), ∀ (s' : Fin (m i)), s ≠ s' → (t i + Fin.val s') % q i s ≠ 0) ∧
      (∀ (i : Fin k), ∀ (s : Fin (m i)), ∀ (i' : Fin k), ∀ (s' : Fin (m i')), i ≠ i' →
      (t i' + Fin.val s') % q i s ≠ 0) := by
  intro k m hm
  set M_max : ℕ := max 2 (Finset.sup Finset.univ m)
  have hM2 : 2 ≤ M_max := le_max_left 2 (Finset.sup Finset.univ m)
  have hMg : ∀ i : Fin k, m i ≤ M_max := fun i =>
    le_trans (Finset.le_sup (f := m) (Finset.mem_univ i)) (le_max_right 2 (Finset.sup Finset.univ m))
  rcases exists_strictlyIncreasing_primes_gt (k * (M_max + 1)) M_max with ⟨P, hP_pr, hP_inc⟩
  let idx : ∀ i : Fin k, Fin (m i) → Fin (k * (M_max + 1)) := fun i s =>
    ⟨i.val * (M_max + 1) + s.val, by
      have hi : i.val + 1 ≤ k := i.isLt
      have hs : s.val < M_max + 1 := Nat.lt_succ_of_le (le_trans (Nat.le_of_lt s.isLt) (hMg i))
      have hmul := Nat.mul_le_mul_right (M_max + 1) hi; nlinarith⟩
  let q : ∀ i : Fin k, Fin (m i) → ℕ := fun i s => P (idx i s)
  have hP_inj : Function.Injective P := by
    intro a b hab
    rcases lt_trichotomy a.val b.val with h | h | h
    · exact False.elim ((ne_of_lt (hP_inc a b h)) hab)
    · exact Fin.ext h
    · exact False.elim ((ne_of_gt (hP_inc b a h)) hab)
  have hq_pr : ∀ i s, Nat.Prime (q i s) ∧ 2 < q i s ∧ m i < q i s := fun i s =>
    ⟨(hP_pr (idx i s)).1, lt_of_le_of_lt hM2 (hP_pr (idx i s)).2, lt_of_le_of_lt (hMg i) (hP_pr (idx i s)).2⟩
  have hq_ne_i : ∀ i s i' s', i ≠ i' → q i s ≠ q i' s' := by
    intro i s i' s' hne heq
    have hv : i.val * (M_max + 1) + s.val = i'.val * (M_max + 1) + s'.val := congrArg Fin.val (hP_inj heq)
    have hs : s.val < M_max + 1 := Nat.lt_succ_of_le (le_trans (Nat.le_of_lt s.isLt) (hMg i))
    have hs' : s'.val < M_max + 1 := Nat.lt_succ_of_le (le_trans (Nat.le_of_lt s'.isLt) (hMg i'))
    have hd1 : (i.val * (M_max + 1) + s.val) / (M_max + 1) = i.val := by
      rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left s.val i.val (Nat.succ_pos M_max), Nat.div_eq_of_lt hs, Nat.zero_add]
    have hd2 : (i'.val * (M_max + 1) + s'.val) / (M_max + 1) = i'.val := by
      rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left s'.val i'.val (Nat.succ_pos M_max), Nat.div_eq_of_lt hs', Nat.zero_add]
    exact hne (Fin.ext (by rw [← hd1, hv, hd2]))
  have hq_ne_s : ∀ i s s', s ≠ s' → q i s ≠ q i s' := fun i s s' hne heq =>
    hne (Fin.ext (by have hv : i.val * (M_max + 1) + s.val = i.val * (M_max + 1) + s'.val := congrArg Fin.val (hP_inj heq); omega))
  -- Build each t i by CRT over all private primes.
  let Pair := Sigma (fun j : Fin k => Fin (m j))
  have ht_exists : ∀ i : Fin k, ∃ ti : ℕ, 1 ≤ ti ∧
      (∀ s : Fin (m i), Nat.ModEq (q i s * q i s) ti (q i s - s.val)) ∧
      (∀ i' s', i' ≠ i → Nat.ModEq (q i' s') ti 1) := by
    intro i
    let allPairs : List Pair := (Finset.univ : Finset Pair).toList
    have hnodup : allPairs.Nodup := Finset.nodup_toList Finset.univ
    let mkCong : Pair → ℕ × ℕ := fun p => if p.1 = i then (q p.1 p.2 - p.2.val, q p.1 p.2 * q p.1 p.2) else (1, q p.1 p.2)
    let L := allPairs.map mkCong
    have hL_pos : ∀ x ∈ L, 1 ≤ x.2 := by
      intro x hx; rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩
      dsimp only [mkCong]
      by_cases h : p.1 = i
      · simp only [h, ↓reduceIte]; exact Nat.mul_pos (hq_pr p.1 p.2).1.pos (hq_pr p.1 p.2).1.pos
      · simp only [h, ↓reduceIte]; exact (hq_pr p.1 p.2).1.pos
    have hL_cop : ∀ (a b : Fin L.length), a ≠ b → Nat.Coprime (L.get a).2 (L.get b).2 := by
      intro a b hab
      have hlen : L.length = allPairs.length := List.length_map mkCong
      let a' : Fin allPairs.length := ⟨a.val, by omega⟩
      let b' : Fin allPairs.length := ⟨b.val, by omega⟩
      have hne_p : allPairs.get a' ≠ allPairs.get b' := fun h => by
        have hv : a'.val = b'.val := congrArg Fin.val ((List.nodup_iff_injective_get.mp hnodup) h)
        exact hab (Fin.ext hv)
      have hga : L.get a = mkCong (allPairs.get a') := by simp [L, a']
      have hgb : L.get b = mkCong (allPairs.get b') := by simp [L, b']
      rw [hga, hgb]
      have hq_ne : q (allPairs.get a').1 (allPairs.get a').2 ≠ q (allPairs.get b').1 (allPairs.get b').2 := by
        rcases ha : allPairs.get a' with ⟨p1, p2⟩
        rcases hb : allPairs.get b' with ⟨r1, r2⟩
        rw [ha, hb] at hne_p
        by_cases h1 : p1 = r1
        · subst h1; exact hq_ne_s p1 p2 r2 (fun h => hne_p (by subst h; rfl))
        · exact hq_ne_i p1 p2 r1 r2 h1
      have hcop := (Nat.coprime_primes (hq_pr (allPairs.get a').1 (allPairs.get a').2).1 (hq_pr (allPairs.get b').1 (allPairs.get b').2).1).mpr hq_ne
      dsimp only [mkCong]
      by_cases ha1 : (allPairs.get a').1 = i <;> by_cases hb1 : (allPairs.get b').1 = i <;> simp only [ha1, hb1, ↓reduceIte]
      · exact (hcop.mul_right hcop).mul_left (hcop.mul_right hcop)
      · exact hcop.mul_left hcop
      · exact hcop.mul_right hcop
      · exact hcop
    rcases nat_crt_list L hL_pos hL_cop with ⟨ti, hti_pos, hti_mod⟩
    have hmem : ∀ p : Pair, mkCong p ∈ L := fun p => List.mem_map.mpr ⟨p, Finset.mem_toList.mpr (Finset.mem_univ p), rfl⟩
    exact ⟨ti, hti_pos, fun s => by simpa [mkCong] using hti_mod (mkCong ⟨i, s⟩) (hmem ⟨i, s⟩),
      fun i' s' hne => by simpa [mkCong, hne] using hti_mod (mkCong ⟨i', s'⟩) (hmem ⟨i', s'⟩)⟩
  let t : Fin k → ℕ := fun i => Classical.choose (ht_exists i)
  have ht_spec := fun i => Classical.choose_spec (ht_exists i)
  have hexact : ∀ i s, (t i + s.val) % q i s = 0 ∧ (t i + s.val) % (q i s * q i s) ≠ 0 := by
    intro i s
    have hs_lt : s.val < q i s := lt_trans s.isLt (hq_pr i s).2.2
    have hadd : Nat.ModEq (q i s * q i s) (t i + s.val) (q i s) := by
      have h1 := ((ht_spec i).2.1 s).add_right s.val
      rwa [Nat.sub_add_cancel (Nat.le_of_lt hs_lt)] at h1
    have hq_mod : (t i + s.val) % q i s = 0 := by
      have h1 := Nat.ModEq.of_dvd (dvd_mul_right (q i s) (q i s)) hadd
      rwa [Nat.ModEq, Nat.mod_self] at h1
    have hq2_ndiv : (t i + s.val) % (q i s * q i s) ≠ 0 := by
      have hlt : q i s < q i s * q i s := by have h1 := (hq_pr i s).1.one_lt; nlinarith
      rw [Nat.ModEq, Nat.mod_eq_of_lt hlt] at hadd; rw [hadd]; omega
    exact ⟨hq_mod, hq2_ndiv⟩
  have hndiv_s : ∀ i s s', s ≠ s' → (t i + s'.val) % q i s ≠ 0 := by
    intro i s s' hne hdiv
    have hd1 : q i s ∣ t i + s.val := Nat.dvd_of_mod_eq_zero (hexact i s).1
    have hd2 : q i s ∣ t i + s'.val := Nat.dvd_of_mod_eq_zero hdiv
    have hs := s.isLt; have hs' := s'.isLt; have hq := (hq_pr i s).2.2
    rcases lt_trichotomy s.val s'.val with h | h | h
    · have hsub : q i s ∣ s'.val - s.val := by
        have hd : (t i + s'.val) - (t i + s.val) = s'.val - s.val := by omega
        rw [← hd]; exact Nat.dvd_sub hd2 hd1
      exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) hsub
    · exact hne (Fin.ext h)
    · have hsub : q i s ∣ s.val - s'.val := by
        have hd : (t i + s.val) - (t i + s'.val) = s.val - s'.val := by omega
        rw [← hd]; exact Nat.dvd_sub hd1 hd2
      exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) hsub
  have hndiv_i : ∀ (i : Fin k) (s : Fin (m i)) (i' : Fin k) (s' : Fin (m i')), i ≠ i' → (t i' + s'.val) % q i s ≠ 0 := by
    intro i s i' s' hne
    have hadd := ((ht_spec i').2.2 i s hne).add_right s'.val
    have hlt : 1 + s'.val < q i s := by
      have h1 := s'.isLt; have h2 := hMg i'; have h3 : M_max < q i s := (hP_pr (idx i s)).2; omega
    rw [Nat.ModEq, Nat.mod_eq_of_lt hlt] at hadd; rw [hadd]; omega
  exact ⟨t, q, fun i => (ht_spec i).1, hq_pr, hq_ne_i, hq_ne_s, hexact, hndiv_s, hndiv_i⟩

/-- For a plane of m ≥ 2 slopes t + s with isolated private primes q_s and ±1 signs ε_s, constructs
a finite list of squarefree generators n_j ≥ 2 from the prime divisors of ∏_s (t + s) (taking
residue primes directly and pairing nonresidue private primes against one fixed base nonresidue
prime) together with distinct witness primes π_j isolating each generator's valuation and yielding
Jacobi symbol +1 for every generator. -/
theorem ap_plane_generator_basis :
    ∀ (m : ℕ), 2 ≤ m → ∀ (ε : Fin m → ℤ), (∀ (s : Fin m), ε s = (1 : ℤ) ∨ ε s = -(1 : ℤ)) →
      ∀ (t : ℕ), 1 ≤ t → ∀ (q : Fin m → ℕ), (∀ (s : Fin m), Nat.Prime (q s)) → (∀ (s : Fin m),
      ∀ (s' : Fin m), s ≠ s' → q s ≠ q s') → (∀ (s : Fin m), (t + Fin.val s) % q s = 0 ∧
      (t + Fin.val s) % (q s * q s) ≠ 0) → ∃ (b : ℕ), ∃ (n : Fin b → ℕ), ∃ (pi : Fin b →
      ℕ), (∀ (j : Fin b), Nat.Prime (pi j) ∧ pi j ∈ (Finset.prod (Finset.univ : Finset (Fin m)) (fun
      (r : Fin m) => t + Fin.val r)).primeFactors) ∧ (∀ (j : Fin b), ∀ (j' : Fin b), j ≠ j' →
      pi j ≠ pi j') ∧ (∀ (j : Fin b), 2 ≤ n j ∧ (∀ (d : ℕ), 2 ≤ d → n j % (d * d) ≠ 0)) ∧
      (∀ (j : Fin b), (n j).factorization (pi j) = 1 ∧ (∀ (j' : Fin b), j' ≠ j →
      (n j').factorization (pi j) = 0)) ∧ (∀ (j : Fin b), ∀ (r : ℕ), Nat.Prime r → n j % r = 0 →
      (Finset.prod (Finset.univ : Finset (Fin m)) (fun (s : Fin m) => t + Fin.val s)) % r = 0) ∧
      (∀ (p : ℕ), Nat.Prime p → p ≠ 2 → (∀ (s : Fin m), jacobiSym (q s : ℤ) p = ε s) →
      (∀ (r : ℕ), Nat.Prime r → (Finset.prod (Finset.univ : Finset (Fin m)) (fun (s : Fin m) =>
      t + Fin.val s)) % r = 0 → (∀ (s : Fin m), ε s = -(1 : ℤ) → r ≠ q s) →
      jacobiSym (r : ℤ) p = (1 : ℤ)) → ∀ (j : Fin b), jacobiSym (n j : ℤ) p = (1 : ℤ)) ∧
      (∀ (r : ℕ), r ∈ (Finset.prod (Finset.univ : Finset (Fin m)) (fun (s : Fin m) =>
      t + Fin.val s)).primeFactors → (∃ (j : Fin b), pi j = r) ∨
      (r ∈ Finset.image q (Finset.filter (fun (s : Fin m) => ε s =
      -(1 : ℤ)) (Finset.univ : Finset (Fin m))) ∧ ∀ (w : ℕ),
      w ∈ Finset.image q (Finset.filter (fun (s : Fin m) => ε s =
      -(1 : ℤ)) (Finset.univ : Finset (Fin m))) → w ≠ r → ∃ (j : Fin b), pi j = w ∧ n j = w * r)) ∧
      (∀ (w₀ : ℕ), w₀ ∈ Finset.image q (Finset.filter (fun (s : Fin m) => ε s =
      -(1 : ℤ)) (Finset.univ : Finset (Fin m))) → (∀ (j : Fin b), pi j ≠ w₀) →
      (∀ (j : Fin b), (pi j ∈ Finset.image q (Finset.filter (fun (s : Fin m) => ε s =
      -(1 : ℤ)) (Finset.univ : Finset (Fin m))) → (n j).factorization w₀ = 1) ∧
      (pi j ∉ Finset.image q (Finset.filter (fun (s : Fin m) => ε s =
      -(1 : ℤ)) (Finset.univ : Finset (Fin m))) → (n j).factorization w₀ = 0)) ∧
      (∀ (w : ℕ), w ∈ Finset.image q (Finset.filter (fun (s : Fin m) => ε s =
      -(1 : ℤ)) (Finset.univ : Finset (Fin m))) → w ≠ w₀ → ∃ (j : Fin b), pi j = w)) := by
  intro m hm ε hε t ht q hq_pr hq_inj hq_exact
  set P_i : ℕ := Finset.univ.prod (fun r : Fin m => t + r.val)
  have hP_ne : P_i ≠ 0 := Nat.ne_of_gt (Finset.prod_pos (fun r hr => by omega))
  set S_all : Finset ℕ := P_i.primeFactors
  set NegPriv : Finset ℕ := Finset.image q (Finset.filter (fun s : Fin m => ε s = -(1 : ℤ)) Finset.univ)
  have hNeg_sub : NegPriv ⊆ S_all := by
    intro w hw; rcases Finset.mem_image.mp hw with ⟨s, hs, rfl⟩
    exact Nat.mem_primeFactors.mpr ⟨hq_pr s, dvd_trans (Nat.dvd_of_mod_eq_zero (hq_exact s).1)
      (Finset.dvd_prod_of_mem (fun x : Fin m => t + x.val) (Finset.mem_univ s)), hP_ne⟩
  have hNeg_pr : ∀ w ∈ NegPriv, Nat.Prime w := fun w hw => by rcases Finset.mem_image.mp hw with ⟨s, hs, rfl⟩; exact hq_pr s
  set Res : Finset ℕ := S_all \ NegPriv
  have hRes_pr : ∀ r ∈ Res, Nat.Prime r := fun r hr => (Nat.mem_primeFactors.mp (Finset.mem_sdiff.mp hr).1).1
  by_cases hne : NegPriv.Nonempty
  · set w₀ := NegPriv.min' hne
    have hw₀_mem : w₀ ∈ NegPriv := Finset.min'_mem NegPriv hne
    have hw₀_pr : Nat.Prime w₀ := hNeg_pr w₀ hw₀_mem
    set L_res := Res.toList
    set L_neg := (NegPriv.erase w₀).toList
    set L_pi := L_res ++ L_neg with hL_pi
    set L_gen := L_res ++ L_neg.map (fun w => w * w₀) with hL_gen
    have hlen : L_gen.length = L_pi.length := by simp [hL_gen, hL_pi]
    have hnodup : L_pi.Nodup := List.nodup_append.mpr ⟨Finset.nodup_toList Res, Finset.nodup_toList (NegPriv.erase w₀),
      fun a ha b hb hab => (Finset.mem_sdiff.mp (Finset.mem_toList.mp ha)).2 (Finset.mem_erase.mp (Finset.mem_toList.mp (hab ▸ hb))).2⟩
    let b := L_pi.length
    let pi : Fin b → ℕ := fun j => L_pi.get j
    let n : Fin b → ℕ := fun j => L_gen.get ⟨j.val, by omega⟩
    have hcase : ∀ j : Fin b, (j.val < L_res.length → pi j ∈ Res ∧ n j = pi j) ∧
        (L_res.length ≤ j.val → pi j ∈ NegPriv.erase w₀ ∧ n j = pi j * w₀) := by
      intro j; constructor
      · intro hlt
        have h1 : pi j = L_res.get ⟨j.val, hlt⟩ := by simp only [pi, hL_pi, List.get_eq_getElem]; exact List.getElem_append_left hlt
        have h2 : n j = L_res.get ⟨j.val, hlt⟩ := by simp only [n, hL_gen, List.get_eq_getElem]; exact List.getElem_append_left hlt
        exact ⟨Finset.mem_toList.mp (h1 ▸ List.get_mem L_res ⟨j.val, hlt⟩), h2.trans h1.symm⟩
      · intro hge
        have hsub : j.val - L_res.length < L_neg.length := by have hj := j.isLt; simp only [b, hL_pi, List.length_append] at hj; omega
        have h1 : pi j = L_neg.get ⟨j.val - L_res.length, hsub⟩ := by simp only [pi, hL_pi, List.get_eq_getElem]; exact List.getElem_append_right hge
        have h2 : n j = (L_neg.get ⟨j.val - L_res.length, hsub⟩) * w₀ := by
          simp only [n, hL_gen, List.get_eq_getElem]; rw [List.getElem_append_right hge, List.getElem_map]
        exact ⟨Finset.mem_toList.mp (h1 ▸ List.get_mem L_neg ⟨j.val - L_res.length, hsub⟩), by rw [h2, h1]⟩
    have hpi_pr : ∀ j : Fin b, Nat.Prime (pi j) ∧ pi j ∈ S_all := fun j => by
      by_cases h : j.val < L_res.length
      · have hm := ((hcase j).1 h).1; exact ⟨hRes_pr (pi j) hm, (Finset.mem_sdiff.mp hm).1⟩
      · have hm := (Finset.mem_erase.mp ((hcase j).2 (by omega)).1).2; exact ⟨hNeg_pr (pi j) hm, hNeg_sub hm⟩
    have hpi_inj : ∀ j j' : Fin b, j ≠ j' → pi j ≠ pi j' := fun j j' hne' heq =>
      hne' ((List.nodup_iff_injective_get.mp hnodup) heq)
    have hpi_ne_w0 : ∀ j : Fin b, pi j ≠ w₀ := fun j => by
      by_cases h : j.val < L_res.length
      · intro heq; exact (Finset.mem_sdiff.mp ((hcase j).1 h).1).2 (heq ▸ hw₀_mem)
      · exact (Finset.mem_erase.mp ((hcase j).2 (by omega)).1).1
    have hsqf : ∀ j : Fin b, 2 ≤ n j ∧ (∀ d : ℕ, 2 ≤ d → n j % (d * d) ≠ 0) := fun j => by
      by_cases h : j.val < L_res.length
      · rw [((hcase j).1 h).2]; exact nat_sqfree_prime_and_prod2.1 (pi j) (hpi_pr j).1
      · rw [((hcase j).2 (by omega)).2]; exact nat_sqfree_prime_and_prod2.2 (pi j) w₀ (hpi_pr j).1 hw₀_pr (hpi_ne_w0 j)
    have hval_pi : ∀ j : Fin b, (n j).factorization (pi j) = 1 ∧ (∀ j' : Fin b, j' ≠ j → (n j').factorization (pi j) = 0) := by
      intro j
      have hv : ∀ j' : Fin b, (n j').factorization (pi j) = (pi j').factorization (pi j) := fun j' => by
        by_cases h : j'.val < L_res.length
        · rw [((hcase j').1 h).2]
        · rw [((hcase j').2 (by omega)).2, Nat.factorization_mul (hpi_pr j').1.ne_zero hw₀_pr.ne_zero, FunLike.coe_add, Pi.add_apply]
          rw [Nat.factorization_eq_zero_of_not_dvd (fun hd => hpi_ne_w0 j ((Nat.prime_dvd_prime_iff_eq (hpi_pr j).1 hw₀_pr).mp hd)), add_zero]
      exact ⟨by rw [hv j, (hpi_pr j).1.factorization_self], fun j' hjj => by
        rw [hv j']
        exact Nat.factorization_eq_zero_of_not_dvd (fun hd => hpi_inj j j' (Ne.symm hjj) ((Nat.prime_dvd_prime_iff_eq (hpi_pr j).1 (hpi_pr j').1).mp hd))⟩
    have hdvd_Pi : ∀ j r, Nat.Prime r → n j % r = 0 → P_i % r = 0 := by
      intro j r hr hmod
      have hd := Nat.dvd_of_mod_eq_zero hmod
      by_cases h : j.val < L_res.length
      · rw [((hcase j).1 h).2] at hd
        rw [(Nat.prime_dvd_prime_iff_eq hr (hpi_pr j).1).mp hd]
        exact Nat.mod_eq_zero_of_dvd (Nat.dvd_of_mem_primeFactors (hpi_pr j).2)
      · rw [((hcase j).2 (by omega)).2] at hd
        rcases hr.dvd_mul.mp hd with h1 | h2
        · rw [(Nat.prime_dvd_prime_iff_eq hr (hpi_pr j).1).mp h1]
          exact Nat.mod_eq_zero_of_dvd (Nat.dvd_of_mem_primeFactors (hpi_pr j).2)
        · rw [(Nat.prime_dvd_prime_iff_eq hr hw₀_pr).mp h2]
          exact Nat.mod_eq_zero_of_dvd (Nat.dvd_of_mem_primeFactors (hNeg_sub hw₀_mem))
    have hjac_n : ∀ p, Nat.Prime p → p ≠ 2 → (∀ s, jacobiSym (q s : ℤ) p = ε s) →
        (∀ r, Nat.Prime r → P_i % r = 0 → (∀ s, ε s = -(1 : ℤ) → r ≠ q s) → jacobiSym (r : ℤ) p = 1) →
        ∀ j : Fin b, jacobiSym (n j : ℤ) p = 1 := by
      intro p hp hp2 hq hres j
      by_cases h : j.val < L_res.length
      · rw [((hcase j).1 h).2]
        exact hres (pi j) (hpi_pr j).1 (Nat.mod_eq_zero_of_dvd (Nat.dvd_of_mem_primeFactors (hpi_pr j).2))
          (fun s hs heq => (Finset.mem_sdiff.mp ((hcase j).1 h).1).2 (Finset.mem_image.mpr ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs⟩, heq.symm⟩))
      · rw [((hcase j).2 (by omega)).2, Nat.cast_mul, jacobiSym.mul_left]
        rcases Finset.mem_image.mp (Finset.mem_erase.mp ((hcase j).2 (by omega)).1).2 with ⟨s1, hs1, h1⟩
        rcases Finset.mem_image.mp hw₀_mem with ⟨s0, hs0, h0⟩
        rw [← h1, ← h0, hq s1, hq s0, (Finset.mem_filter.mp hs1).2, (Finset.mem_filter.mp hs0).2]; norm_num
    have hcover : ∀ r ∈ S_all, (∃ j : Fin b, pi j = r) ∨ (r ∈ NegPriv ∧ ∀ w ∈ NegPriv, w ≠ r → ∃ j : Fin b, pi j = w ∧ n j = w * r) := by
      intro r hr
      by_cases hrw : r = w₀
      · right; subst hrw
        exact ⟨hw₀_mem, fun w hw hne_w => by
          have hw_in : w ∈ L_neg := Finset.mem_toList.mpr (Finset.mem_erase.mpr ⟨hne_w, hw⟩)
          rcases List.mem_iff_get.mp hw_in with ⟨idx, hidx⟩
          let j : Fin b := ⟨L_res.length + idx.val, by simp only [b, hL_pi, List.length_append]; have hi := idx.isLt; omega⟩
          have hpi_j : pi j = w := by
            have h1 : pi j = L_neg.get ⟨j.val - L_res.length, by simp only [j]; have hi := idx.isLt; omega⟩ := by
              simp only [pi, hL_pi, List.get_eq_getElem]; exact List.getElem_append_right (by simp [j])
            rw [h1, show (⟨j.val - L_res.length, by simp only [j]; have hi := idx.isLt; omega⟩ : Fin L_neg.length) = idx from Fin.ext (by simp [j]), hidx]
          exact ⟨j, hpi_j, by rw [((hcase j).2 (by simp [j])).2, hpi_j]⟩⟩
      · left
        have hin : r ∈ L_pi := by
          rw [hL_pi, List.mem_append]
          by_cases hn : r ∈ NegPriv
          · exact Or.inr (Finset.mem_toList.mpr (Finset.mem_erase.mpr ⟨hrw, hn⟩))
          · exact Or.inl (Finset.mem_toList.mpr (Finset.mem_sdiff.mpr ⟨hr, hn⟩))
        rcases List.mem_iff_get.mp hin with ⟨j, hj⟩; exact ⟨j, hj⟩
    have hw0_sp : ∀ w₁ ∈ NegPriv, (∀ j : Fin b, pi j ≠ w₁) →
        (∀ j : Fin b, (pi j ∈ NegPriv → (n j).factorization w₁ = 1) ∧ (pi j ∉ NegPriv → (n j).factorization w₁ = 0)) ∧
        (∀ w ∈ NegPriv, w ≠ w₁ → ∃ j : Fin b, pi j = w) := by
      intro w₁ hw₁ hnot
      have hw₁_eq : w₁ = w₀ := by
        by_contra hne1
        rcases List.mem_iff_get.mp (List.mem_append_right L_res (Finset.mem_toList.mpr (Finset.mem_erase.mpr ⟨hne1, hw₁⟩))) with ⟨j, hj⟩
        exact hnot j hj
      subst hw₁_eq
      constructor
      · intro j
        have h0p : (pi j).factorization w₀ = 0 :=
          Nat.factorization_eq_zero_of_not_dvd (fun hd => hpi_ne_w0 j ((Nat.prime_dvd_prime_iff_eq hw₀_pr (hpi_pr j).1).mp hd).symm)
        by_cases h : j.val < L_res.length
        · have hnin : pi j ∉ NegPriv := (Finset.mem_sdiff.mp ((hcase j).1 h).1).2
          exact ⟨fun hin => False.elim (hnin hin), fun _h => by rw [((hcase j).1 h).2, h0p]⟩
        · have hin : pi j ∈ NegPriv := (Finset.mem_erase.mp ((hcase j).2 (by omega)).1).2
          exact ⟨fun _h => by rw [((hcase j).2 (by omega)).2, Nat.factorization_mul (hpi_pr j).1.ne_zero hw₀_pr.ne_zero, FunLike.coe_add, Pi.add_apply, h0p, hw₀_pr.factorization_self, zero_add],
            fun hnin => False.elim (hnin hin)⟩
      · intro w hw hne_w
        rcases List.mem_iff_get.mp (List.mem_append_right L_res (Finset.mem_toList.mpr (Finset.mem_erase.mpr ⟨hne_w, hw⟩))) with ⟨j, hj⟩
        exact ⟨j, hj⟩
    exact ⟨b, n, pi, hpi_pr, hpi_inj, hsqf, hval_pi, hdvd_Pi, hjac_n, hcover, hw0_sp⟩
  · have hNeg_emp : NegPriv = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    set L_res := S_all.toList
    let b := L_res.length
    let n : Fin b → ℕ := fun j => L_res.get j
    have hpr_n : ∀ j : Fin b, Nat.Prime (n j) ∧ n j ∈ S_all := fun j =>
      let hm := Finset.mem_toList.mp (List.get_mem L_res j); ⟨(Nat.mem_primeFactors.mp hm).1, hm⟩
    have hinj_n : ∀ j j' : Fin b, j ≠ j' → n j ≠ n j' := fun j j' hne' heq =>
      hne' ((List.nodup_iff_injective_get.mp (Finset.nodup_toList S_all)) heq)
    exact ⟨b, n, n, hpr_n, hinj_n, fun j => nat_sqfree_prime_and_prod2.1 (n j) (hpr_n j).1,
      fun j => ⟨(hpr_n j).1.factorization_self, fun j' hjj =>
        Nat.factorization_eq_zero_of_not_dvd (fun hd => hinj_n j j' (Ne.symm hjj) ((Nat.prime_dvd_prime_iff_eq (hpr_n j).1 (hpr_n j').1).mp hd))⟩,
      fun j r hr hm => by
        rw [(Nat.prime_dvd_prime_iff_eq hr (hpr_n j).1).mp (Nat.dvd_of_mod_eq_zero hm)]
        exact Nat.mod_eq_zero_of_dvd (Nat.dvd_of_mem_primeFactors (hpr_n j).2),
      fun p hp hp2 hq hres j => hres (n j) (hpr_n j).1 (Nat.mod_eq_zero_of_dvd (Nat.dvd_of_mem_primeFactors (hpr_n j).2))
        (fun s hs heq => by
          have hm : n j ∈ NegPriv := Finset.mem_image.mpr ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs⟩, heq.symm⟩
          rw [hNeg_emp] at hm; exact Finset.notMem_empty (n j) hm),
      fun r hr => Or.inl (by rcases List.mem_iff_get.mp (Finset.mem_toList.mpr hr) with ⟨j, hj⟩; exact ⟨j, hj⟩),
      fun w₀ hw₀ => by rw [hNeg_emp] at hw₀; exact False.elim (Finset.notMem_empty w₀ hw₀)⟩

/-- For a plane of m ≥ 2 slopes t + s with isolated private primes q_s and ±1 signs ε_s, produces
squarefree generators n_j ≥ 2 with no nonempty subproduct a perfect square, all prime factors
dividing P = ∏_s (t + s), all Jacobi symbols +1, and such that every four-index cross-ratio with ε_s
ε_{t'} = ε_{s₀} ε_{t₀} equals c² ∏_{j ∈ I} n_j after clearing denominators by (P²)². -/
theorem ap_plane_generators_and_ratios :
    ∀ (m : ℕ), 2 ≤ m → ∀ (ε : Fin m → ℤ), (∀ (s : Fin m), ε s = (1 : ℤ) ∨ ε s = -(1 : ℤ)) →
      ∀ (t : ℕ), 1 ≤ t → ∀ (q : Fin m → ℕ), (∀ (s : Fin m), Nat.Prime (q s)) → (∀ (s : Fin m),
      ∀ (s' : Fin m), s ≠ s' → q s ≠ q s') → (∀ (s : Fin m), (t + Fin.val s) % q s = 0 ∧
      (t + Fin.val s) % (q s * q s) ≠ 0) → (∀ (s : Fin m), ∀ (s' : Fin m), s ≠ s' →
      (t + Fin.val s') % q s ≠ 0) → ∃ (b : ℕ), ∃ (n : Fin b → ℕ), (∀ (j : Fin b), 2 ≤ n j ∧
      (∀ (d : ℕ), 2 ≤ d → n j % (d * d) ≠ 0)) ∧ (∀ (S : Finset (Fin b)), (∃ (j : Fin b), j ∈ S) →
      ∀ (r : ℕ), Finset.prod S n ≠ r ^ 2) ∧ (∀ (j : Fin b), ∀ (r : ℕ), Nat.Prime r → n j % r = 0 →
      (Finset.prod (Finset.univ : Finset (Fin m)) (fun (s : Fin m) => t + Fin.val s)) % r = 0) ∧
      (∀ (p : ℕ), Nat.Prime p → p ≠ 2 → (∀ (s : Fin m), jacobiSym (q s : ℤ) p = ε s) →
      (∀ (r : ℕ), Nat.Prime r → (Finset.prod (Finset.univ : Finset (Fin m)) (fun (s : Fin m) =>
      t + Fin.val s)) % r = 0 → (∀ (s : Fin m), ε s = -(1 : ℤ) → r ≠ q s) →
      jacobiSym (r : ℤ) p = (1 : ℤ)) → ∀ (j : Fin b), jacobiSym (n j : ℤ) p = (1 : ℤ)) ∧ (∀ (s : Fin m),
      ∀ (t' : Fin m), ∀ (s₀ : Fin m), ∀ (t₀ : Fin m), ε s * ε t' = ε s₀ * ε t₀ → ∃ (c : ℕ),
      ∃ (I : Finset (Fin b)), 1 ≤ c ∧ c ^ 2 * ((t + Fin.val s) * (t + Fin.val t₀)) * Finset.prod I n =
      ((Finset.prod (Finset.univ : Finset (Fin m)) (fun (r : Fin m) =>
      t + Fin.val r)) ^ 2) ^ 2 * ((t + Fin.val t') * (t + Fin.val s₀))) := by
  intro m hm ε hε t ht q hq_pr hq_inj hq_exact hq_ndiv
  set P_i : ℕ := Finset.univ.prod (fun r : Fin m => t + r.val) with hP_i
  have hP_ne : P_i ≠ 0 := Nat.ne_of_gt (Finset.prod_pos (fun r hr => by omega))
  have hu_ne : ∀ r : Fin m, t + r.val ≠ 0 := fun r => by omega
  have hu_dvd : ∀ r : Fin m, t + r.val ∣ P_i := fun r => Finset.dvd_prod_of_mem (fun x : Fin m => t + x.val) (Finset.mem_univ r)
  have hfact_prod : ∀ {α : Type} [DecidableEq α] (S : Finset α) (f : α → ℕ) (r : ℕ),
      (∀ x ∈ S, f x ≠ 0) → (S.prod f).factorization r = S.sum (fun x => (f x).factorization r) := by
    intro α inst S f r hne
    induction S using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, Nat.factorization_mul (hne a (Finset.mem_insert_self a s))
        (Finset.prod_ne_zero_iff.mpr (fun x hx => hne x (Finset.mem_insert_of_mem hx))),
        FunLike.coe_add, Pi.add_apply, ih (fun x hx => hne x (Finset.mem_insert_of_mem hx))]
  have hval_q_u : ∀ s r : Fin m, (t + r.val).factorization (q s) = if r = s then 1 else 0 := by
    intro s r; by_cases hrs : r = s
    · subst hrs; simp only [↓reduceIte]
      have h1 : 1 ≤ (t + r.val).factorization (q r) :=
        ((hq_pr r).pow_dvd_iff_le_factorization (hu_ne r)).mp (by simpa using Nat.dvd_of_mod_eq_zero (hq_exact r).1)
      have h2 : (t + r.val).factorization (q r) < 2 := by
        by_contra hge
        have hd : q r ^ 2 ∣ t + r.val := ((hq_pr r).pow_dvd_iff_le_factorization (hu_ne r)).mpr (by omega)
        rw [sq] at hd; exact (hq_exact r).2 (Nat.mod_eq_zero_of_dvd hd)
      omega
    · simp only [hrs, ↓reduceIte]
      exact Nat.factorization_eq_zero_of_not_dvd (fun hd => hq_ndiv s r (Ne.symm hrs) (Nat.mod_eq_zero_of_dvd hd))
  have hval_q_Pi : ∀ s : Fin m, P_i.factorization (q s) = 1 := fun s => by
    rw [hP_i, hfact_prod Finset.univ (fun r : Fin m => t + r.val) (q s) (fun r hr => hu_ne r)]
    simp only [hval_q_u s, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  set S_all := P_i.primeFactors
  set NegIdx := Finset.filter (fun s : Fin m => ε s = -(1 : ℤ)) Finset.univ
  set NegPriv := Finset.image q NegIdx
  rcases ap_plane_generator_basis m hm ε hε t ht q hq_pr hq_inj hq_exact with
    ⟨b, n, pi, hpi_pr, hpi_inj, hn_sqf, hn_val_raw, hn_dvd_Pi, hn_jac, hS_cover, hw0_spec⟩
  have hn_val : ∀ j j' : Fin b, (n j').factorization (pi j) = if j' = j then 1 else 0 := fun j j' => by
    by_cases h : j' = j
    · subst h; simp only [↓reduceIte, (hn_val_raw j').1]
    · simp only [h, ↓reduceIte, (hn_val_raw j).2 j' h]
  have hn_ne : ∀ j : Fin b, n j ≠ 0 := fun j => by have h := (hn_sqf j).1; omega
  have hno_sq : ∀ S : Finset (Fin b), (∃ j, j ∈ S) → ∀ r : ℕ, S.prod n ≠ r ^ 2 := by
    intro S ⟨j0, hj0⟩ r heq
    have hprod_ne : S.prod n ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun j hj => hn_ne j)
    have hvl : (S.prod n).factorization (pi j0) = 1 := by
      rw [hfact_prod S n (pi j0) (fun j hj => hn_ne j)]; simp only [hn_val j0, Finset.sum_ite_eq', hj0, ↓reduceIte]
    have hvr : (r ^ 2).factorization (pi j0) = 2 * r.factorization (pi j0) := by
      rw [Nat.factorization_pow, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    have hv := congrArg (fun x : ℕ => x.factorization (pi j0)) heq
    rw [hvl, hvr] at hv; omega
  have hratio : ∀ s t' s₀ t₀ : Fin m, ε s * ε t' = ε s₀ * ε t₀ →
      ∃ c : ℕ, ∃ I : Finset (Fin b), 1 ≤ c ∧ c ^ 2 * ((t + s.val) * (t + t₀.val)) * I.prod n = (P_i ^ 2) ^ 2 * ((t + t'.val) * (t + s₀.val)) := by
    intro s t' s₀ t₀ hsign
    let us := t + s.val; let ut' := t + t'.val; let us₀ := t + s₀.val; let ut₀ := t + t₀.val
    set U4 := us * ut' * us₀ * ut₀
    set I : Finset (Fin b) := Finset.filter (fun j : Fin b => U4.factorization (pi j) % 2 = 1) Finset.univ
    set A := (P_i ^ 2) ^ 2 * (ut' * us₀) with hA_def
    set B := (us * ut₀) * I.prod n with hB_def
    have hA_ne : A ≠ 0 := mul_ne_zero (pow_ne_zero 2 (pow_ne_zero 2 hP_ne)) (mul_ne_zero (hu_ne t') (hu_ne s₀))
    have hB_ne : B ≠ 0 := mul_ne_zero (mul_ne_zero (hu_ne s) (hu_ne t₀)) (Finset.prod_ne_zero_iff.mpr (fun j hj => hn_ne j))
    have hA_v : ∀ r, A.factorization r = 4 * P_i.factorization r + ut'.factorization r + us₀.factorization r := fun r => by
      rw [hA_def, ← pow_mul, Nat.factorization_mul (pow_ne_zero 4 hP_ne) (mul_ne_zero (hu_ne t') (hu_ne s₀)),
        Nat.factorization_pow, Nat.factorization_mul (hu_ne t') (hu_ne s₀),
        FunLike.coe_add, Pi.add_apply, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]; ring
    have hU_v : ∀ r, U4.factorization r = us.factorization r + ut'.factorization r + us₀.factorization r + ut₀.factorization r := fun r => by
      rw [Nat.factorization_mul (mul_ne_zero (mul_ne_zero (hu_ne s) (hu_ne t')) (hu_ne s₀)) (hu_ne t₀),
        Nat.factorization_mul (mul_ne_zero (hu_ne s) (hu_ne t')) (hu_ne s₀), Nat.factorization_mul (hu_ne s) (hu_ne t'),
        FunLike.coe_add, Pi.add_apply, FunLike.coe_add, Pi.add_apply, FunLike.coe_add, Pi.add_apply]
    have hB_v : ∀ r, B.factorization r = us.factorization r + ut₀.factorization r + (I.prod n).factorization r := fun r => by
      rw [hB_def, Nat.factorization_mul (mul_ne_zero (hu_ne s) (hu_ne t₀)) (Finset.prod_ne_zero_iff.mpr (fun u hu => hn_ne u)),
        Nat.factorization_mul (hu_ne s) (hu_ne t₀), FunLike.coe_add, Pi.add_apply, FunLike.coe_add, Pi.add_apply]
    have h4 : ∀ a b c d : ℤ, (a = 1 ∨ a = -1) → (b = 1 ∨ b = -1) → (c = 1 ∨ c = -1) → (d = 1 ∨ d = -1) → a * b = c * d →
        ((if a = -1 then 1 else 0) + (if b = -1 then 1 else 0) + (if c = -1 then 1 else 0) + (if d = -1 then 1 else 0)) % 2 = 0 ∧
        (if a = -1 then 1 else 0) + (if b = -1 then 1 else 0) + (if c = -1 then 1 else 0) + (if d = -1 then 1 else 0) ≤ 4 := by
      intro a b c d ha hb hc hd hab
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;> rcases hd with rfl | rfl <;>
        (first | (norm_num; done) | (exfalso; norm_num at hab))
    have hpi_ok : ∀ j : Fin b, B.factorization (pi j) ≤ A.factorization (pi j) ∧ (A.factorization (pi j) - B.factorization (pi j)) % 2 = 0 := by
      intro j
      have hIp : (I.prod n).factorization (pi j) = U4.factorization (pi j) % 2 := by
        rw [hfact_prod I n (pi j) (fun u hu => hn_ne u)]; simp only [hn_val j, Finset.sum_ite_eq']
        by_cases hj : j ∈ I
        · simp only [hj, ↓reduceIte]; exact (Finset.mem_filter.mp hj).2.symm
        · simp only [hj, ↓reduceIte]; have hnot : U4.factorization (pi j) % 2 ≠ 1 := fun h => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩); omega
      have hs_le : us.factorization (pi j) ≤ P_i.factorization (pi j) := (Nat.factorization_le_iff_dvd (hu_ne s) hP_ne).mpr (hu_dvd s) (pi j)
      have ht0_le : ut₀.factorization (pi j) ≤ P_i.factorization (pi j) := (Nat.factorization_le_iff_dvd (hu_ne t₀) hP_ne).mpr (hu_dvd t₀) (pi j)
      have h1 := hA_v (pi j); have h2 := hB_v (pi j); have h3 := hU_v (pi j); omega
    have hAB : ∀ r, B.factorization r ≤ A.factorization r ∧ (A.factorization r - B.factorization r) % 2 = 0 := by
      intro r
      by_cases hr_pr : Nat.Prime r
      · by_cases hr_S : r ∈ S_all
        · rcases hS_cover r hr_S with ⟨j, rfl⟩ | ⟨hr_neg, hr_rest⟩
          · exact hpi_ok j
          · by_cases hex : ∃ j : Fin b, pi j = r
            · rcases hex with ⟨j, rfl⟩; exact hpi_ok j
            · push Not at hex
              have hsp := hw0_spec r hr_neg hex
              have hsp1 : ∀ j : Fin b, (n j).factorization r = if pi j ∈ NegPriv then 1 else 0 := fun j => by
                by_cases hm' : pi j ∈ NegPriv
                · simp only [hm', ↓reduceIte, (hsp.1 j).1 hm']
                · simp only [hm', ↓reduceIte, (hsp.1 j).2 hm']
              set K := (I.prod n).factorization r with hK_def
              have hK_eq : K = (NegPriv.erase r).sum (fun w => U4.factorization w % 2) := by
                rw [hK_def, hfact_prod I n r (fun u hu => hn_ne u)]
                simp only [hsp1]
                have hlhs : I.sum (fun j => if pi j ∈ NegPriv then 1 else 0) = (I.filter (fun j => pi j ∈ NegPriv)).card := by
                  rw [Finset.sum_boole, Nat.cast_id]
                have hrhs : (NegPriv.erase r).sum (fun w => U4.factorization w % 2) =
                    ((NegPriv.erase r).filter (fun w => U4.factorization w % 2 = 1)).card := by
                  have h01 : ∀ w ∈ NegPriv.erase r, U4.factorization w % 2 = if U4.factorization w % 2 = 1 then 1 else 0 := by
                    intro w hw; have hlt := Nat.mod_lt (U4.factorization w) (by omega : 0 < 2)
                    by_cases h1 : U4.factorization w % 2 = 1
                    · simp only [h1, ↓reduceIte]
                    · simp only [h1, ↓reduceIte]; omega
                  rw [Finset.sum_congr rfl h01, Finset.sum_boole, Nat.cast_id]
                rw [hlhs, hrhs]
                apply Finset.card_bij (fun j hj => pi j)
                · intro j hj; have hj1 := Finset.mem_filter.mp hj
                  exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hex j, hj1.2⟩, (Finset.mem_filter.mp hj1.1).2⟩
                · intro j1 h1 j2 h2 heq; by_contra hne; exact hpi_inj j1 j2 hne heq
                · intro w hw; have hw1 := Finset.mem_filter.mp hw; have hw2 := Finset.mem_erase.mp hw1.1
                  rcases hsp.2 w hw2.2 hw2.1 with ⟨j, hj⟩
                  exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ j, by rw [hj]; exact hw1.2⟩, by rw [hj]; exact hw2.2⟩, hj⟩
              have hsum_neg : NegPriv.sum (fun w => U4.factorization w) =
                  (if ε s = -1 then 1 else 0) + (if ε t' = -1 then 1 else 0) + (if ε s₀ = -1 then 1 else 0) + (if ε t₀ = -1 then 1 else 0) := by
                rw [Finset.sum_image (fun x1 h1 x2 h2 heq => by by_contra hne; exact hq_inj x1 x2 hne heq)]
                have ht4 : ∀ x : Fin m, U4.factorization (q x) =
                    (if s = x then 1 else 0) + (if t' = x then 1 else 0) + (if s₀ = x then 1 else 0) + (if t₀ = x then 1 else 0) := fun x => by
                  rw [hU_v (q x), hval_q_u x s, hval_q_u x t', hval_q_u x s₀, hval_q_u x t₀]
                simp only [ht4, Finset.sum_add_distrib, Finset.sum_ite_eq, NegIdx, Finset.mem_filter, Finset.mem_univ, true_and]
              have hsum4 := h4 (ε s) (ε t') (ε s₀) (ε t₀) (hε s) (hε t') (hε s₀) (hε t₀) hsign
              rw [← hsum_neg] at hsum4
              have hsplit := (Finset.add_sum_erase NegPriv (fun w => U4.factorization w) hr_neg).symm
              have hK_le : K ≤ (NegPriv.erase r).sum (fun w => U4.factorization w) := by
                rw [hK_eq]; exact Finset.sum_le_sum (fun w hw => Nat.mod_le (U4.factorization w) 2)
              have hK_m2 : K % 2 = ((NegPriv.erase r).sum (fun w => U4.factorization w)) % 2 := by
                rw [hK_eq]; exact (Finset.sum_nat_mod (NegPriv.erase r) 2 (fun w => U4.factorization w)).symm
              have hr_Pi : P_i.factorization r = 1 := by rcases Finset.mem_image.mp hr_neg with ⟨sr, hsr, rfl⟩; exact hval_q_Pi sr
              have h1 := hA_v r; have h2 := hB_v r; have h3 := hU_v r; omega
        · have hnd : ¬ (r ∣ P_i) := fun hd => hr_S (Nat.mem_primeFactors.mpr ⟨hr_pr, hd, hP_ne⟩)
          have hPi0 : P_i.factorization r = 0 := Nat.factorization_eq_zero_of_not_dvd hnd
          have hu0 : ∀ x : Fin m, (t + x.val).factorization r = 0 := fun x => Nat.factorization_eq_zero_of_not_dvd (fun hd => hnd (dvd_trans hd (hu_dvd x)))
          have hn0 : ∀ j : Fin b, (n j).factorization r = 0 := fun j =>
            Nat.factorization_eq_zero_of_not_dvd (fun hd => hnd (Nat.dvd_of_mod_eq_zero (hn_dvd_Pi j r hr_pr (Nat.mod_eq_zero_of_dvd hd))))
          have hA0 : A.factorization r = 0 := by rw [hA_v r, hPi0, hu0 t', hu0 s₀]
          have hB0 : B.factorization r = 0 := by rw [hB_v r, hfact_prod I n r (fun u hu => hn_ne u), hu0 s, hu0 t₀]; simp [hn0]
          rw [hA0, hB0]; exact ⟨le_refl 0, rfl⟩
      · rw [Nat.factorization_eq_zero_of_not_prime A hr_pr, Nat.factorization_eq_zero_of_not_prime B hr_pr]; exact ⟨le_refl 0, rfl⟩
    set c : ℕ := A.primeFactors.prod (fun r => r ^ ((A.factorization r - B.factorization r) / 2)) with hc_def
    have hc_pos : 1 ≤ c := Finset.prod_pos (fun r hr => pow_pos (Nat.prime_of_mem_primeFactors hr).pos ((A.factorization r - B.factorization r) / 2))
    have hc_v : ∀ r, c.factorization r = (A.factorization r - B.factorization r) / 2 := by
      intro r
      rw [hc_def, hfact_prod A.primeFactors (fun x => x ^ ((A.factorization x - B.factorization x) / 2)) r
        (fun x hx => pow_ne_zero ((A.factorization x - B.factorization x) / 2) (Nat.prime_of_mem_primeFactors hx).ne_zero)]
      have hterm : ∀ x ∈ A.primeFactors, (x ^ ((A.factorization x - B.factorization x) / 2)).factorization r =
          if x = r then (A.factorization r - B.factorization r) / 2 else 0 := by
        intro x hx; have hx_pr := Nat.prime_of_mem_primeFactors hx
        rw [Nat.factorization_pow, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
        by_cases hxr : x = r
        · subst hxr; simp only [↓reduceIte, hx_pr.factorization_self, mul_one]
        · simp only [hxr, ↓reduceIte]
          have h0 : x.factorization r = 0 := by
            by_cases hr_pr : Nat.Prime r
            · exact Nat.factorization_eq_zero_of_not_dvd (fun hd => hxr ((Nat.prime_dvd_prime_iff_eq hr_pr hx_pr).mp hd).symm)
            · exact Nat.factorization_eq_zero_of_not_prime x hr_pr
          rw [h0, mul_zero]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
      by_cases hrA : r ∈ A.primeFactors
      · simp only [hrA, ↓reduceIte]
      · simp only [hrA, ↓reduceIte]
        have hA0 : A.factorization r = 0 := by
          by_cases hr_pr : Nat.Prime r
          · exact Nat.factorization_eq_zero_of_not_dvd (fun hd => hrA (Nat.mem_primeFactors.mpr ⟨hr_pr, hd, hA_ne⟩))
          · exact Nat.factorization_eq_zero_of_not_prime A hr_pr
        rw [hA0]; simp
    have hmul : c ^ 2 * B = A := by
      apply Nat.eq_of_factorization_eq (mul_ne_zero (pow_ne_zero 2 (Nat.ne_of_gt hc_pos)) hB_ne) hA_ne
      intro r
      rw [Nat.factorization_mul (pow_ne_zero 2 (Nat.ne_of_gt hc_pos)) hB_ne, Nat.factorization_pow,
        FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, hc_v r]
      have hcond := hAB r; omega
    exact ⟨c, I, hc_pos, by calc c ^ 2 * (us * ut₀) * I.prod n = c ^ 2 * B := by rw [hB_def]; ring
      _ = A := hmul
      _ = (P_i ^ 2) ^ 2 * (ut' * us₀) := hA_def⟩
  exact ⟨b, n, hn_sqf, hno_sq, hn_dvd_Pi, hn_jac, hratio⟩

/-- For every odd prime r, there exists a natural number c with 1 ≤ c < r, coprime to r, whose
Jacobi symbol modulo r equals -1. -/
theorem exists_zmod_nonsquare_of_odd_prime :
    ∀ (r : ℕ), Nat.Prime r → r ≠ 2 → ∃ (c : ℕ), 1 ≤ c ∧ c < r ∧ Nat.Coprime c r ∧
      jacobiSym (c : ℤ) r = -(1 : ℤ) := by
  intro r hr hr2
  have hrFact : Fact (Nat.Prime r) := Fact.mk hr
  have hnot_inj : ¬ Function.Injective (fun x : ZMod r => x ^ 2) := by
    intro hinj
    have h1eq : (1 : ZMod r) = -(1 : ZMod r) := hinj (by simp)
    have h2z : (2 : ZMod r) = 0 := by
      calc (2 : ZMod r) = 1 + 1 := by ring
        _ = 1 + (-1) := by rw [← h1eq]
        _ = 0 := by ring
    exact zmod_two_ne_zero_of_odd_prime r hr hr2 h2z
  have hnot_surj : ¬ Function.Surjective (fun x : ZMod r => x ^ 2) :=
    fun hs => hnot_inj (Finite.injective_iff_surjective.mpr hs)
  rw [Function.Surjective] at hnot_surj
  push Not at hnot_surj
  rcases hnot_surj with ⟨u, hu⟩
  set c : ℕ := ZMod.val u with hc_def
  have hc_lt : c < r := ZMod.val_lt u
  have hc_pos : 1 ≤ c := by
    by_contra h0
    have hc0 : c = 0 := by omega
    have hu0 : u = 0 := by
      have hv := ZMod.natCast_zmod_val u
      rw [← hc_def, hc0, Nat.cast_zero] at hv; exact hv.symm
    exact hu 0 (by simp [hu0])
  have hcop : Nat.Coprime c r := by
    rw [Nat.coprime_comm]
    exact hr.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hc_pos hc_lt)
  have hjac : jacobiSym (c : ℤ) r = -(1 : ℤ) := by
    have hcard := zmod_square_root_ncard_eq_jacobi r hr hr2 u
    have hempty : Set.ofPred (fun t : ZMod r => t ^ 2 = u) = ∅ := by
      ext t; simp only [Set.mem_empty_iff_false, iff_false]; exact hu t
    rw [hempty, Set.ncard_empty, Nat.cast_zero, ← hc_def] at hcard
    linarith
  exact ⟨c, hc_pos, hc_lt, hcop, hjac⟩

/-- Given positive slopes t_i + s with isolated private odd primes q_{i, s} and any prescribed ±1
sign table ε_{i, s}, there exists a reduced congruence class a₀ modulo M₀ (with 8 ∣ M₀ and gcd(a₀,
M₀) = 1) such that for every prime p ≡ a₀ [MOD M₀], every slope t_i + s and private prime q_{i, s}
has Jacobi symbol ε_{i, s} mod p, and every other prime divisor of ∏_{i, s} (t_i + s) is a quadratic
residue mod p. -/
theorem ap_multiPlane_qr_congruence :
    ∀ (k : ℕ), ∀ (m : Fin k → ℕ), (∀ (i : Fin k), 2 ≤ m i) → ∀ (ε : ∀ (i : Fin k), Fin (m i) →
      ℤ), (∀ (i : Fin k), ∀ (s : Fin (m i)), ε i s = (1 : ℤ) ∨ ε i s = -(1 : ℤ)) → ∀ (t : Fin k →
      ℕ), (∀ (i : Fin k), 1 ≤ t i) → ∀ (q : ∀ (i : Fin k), Fin (m i) → ℕ), (∀ (i : Fin k),
      ∀ (s : Fin (m i)), Nat.Prime (q i s) ∧ 2 < q i s ∧ m i < q i s) → (∀ (i : Fin k),
      ∀ (s : Fin (m i)), ∀ (i' : Fin k), ∀ (s' : Fin (m i')), i ≠ i' → q i s ≠ q i' s') →
      (∀ (i : Fin k), ∀ (s : Fin (m i)), ∀ (s' : Fin (m i)), s ≠ s' → q i s ≠ q i s') → (∀ (i : Fin k),
      ∀ (s : Fin (m i)), (t i + Fin.val s) % q i s = 0 ∧ (t i + Fin.val s) % (q i s * q i s) ≠ 0) →
      (∀ (i : Fin k), ∀ (s : Fin (m i)), ∀ (s' : Fin (m i)), s ≠ s' → (t i + Fin.val s') % q i s ≠ 0) →
      (∀ (i : Fin k), ∀ (s : Fin (m i)), ∀ (i' : Fin k), ∀ (s' : Fin (m i')), i ≠ i' →
      (t i' + Fin.val s') % q i s ≠ 0) → ∃ (a₀ : ℕ), ∃ (M₀ : ℕ), 1 ≤ M₀ ∧ M₀ % 8 = 0 ∧
      Nat.Coprime a₀ M₀ ∧ (∀ (i : Fin k), ∀ (s : Fin (m i)), ∀ (r : ℕ), Nat.Prime r →
      (t i + Fin.val s) % r = 0 → M₀ % r = 0) ∧ (∀ (p : ℕ), Nat.Prime p → Nat.ModEq M₀ p a₀ → p ≠ 2 ∧
      jacobiSym (2 : ℤ) p = (1 : ℤ) ∧ (∀ (i : Fin k), ∀ (s : Fin (m i)), jacobiSym (q i s : ℤ) p =
      ε i s) ∧ (∀ (i : Fin k), ∀ (s : Fin (m i)), ∀ (r : ℕ), Nat.Prime r → (t i + Fin.val s) % r = 0 →
      (∀ (i' : Fin k), ∀ (s' : Fin (m i')), ε i' s' = -(1 : ℤ) → r ≠ q i' s') →
      jacobiSym (r : ℤ) p = (1 : ℤ)) ∧ (∀ (i : Fin k), ∀ (s : Fin (m i)),
      jacobiSym ((t i + Fin.val s : ℕ) : ℤ) p = ε i s)) := by
  intro k m hm ε hε t ht q hq_pr hq_ne_i hq_ne_s hq_exact hq_ndiv_s hq_ndiv_i
  set P_tot : ℕ := Finset.univ.prod (fun i : Fin k => Finset.univ.prod (fun s : Fin (m i) => t i + s.val))
  have hP_pos : 0 < P_tot := Finset.prod_pos (fun i hi => Finset.prod_pos (fun s hs => Nat.add_pos_left (ht i) s.val))
  set P_all : Finset ℕ := P_tot.primeFactors.erase 2
  have hodd : ∀ r ∈ P_all, Nat.Prime r ∧ r ≠ 2 := fun r hr => by
    rw [Finset.mem_erase, Nat.mem_primeFactors] at hr; exact ⟨hr.2.1, hr.1⟩
  have hdvd_P : ∀ (i : Fin k) (s : Fin (m i)) (r : ℕ), Nat.Prime r → (t i + s.val) % r = 0 → r = 2 ∨ r ∈ P_all := by
    intro i s r hr hmod
    by_cases hr2 : r = 2
    · exact Or.inl hr2
    · right; rw [Finset.mem_erase, Nat.mem_primeFactors]
      have hd1 : r ∣ t i + s.val := Nat.dvd_of_mod_eq_zero hmod
      have hd2 := Finset.dvd_prod_of_mem (fun s' : Fin (m i) => t i + s'.val) (Finset.mem_univ s)
      have hd3 := Finset.dvd_prod_of_mem (fun j : Fin k => Finset.univ.prod (fun s' : Fin (m j) => t j + s'.val)) (Finset.mem_univ i)
      exact ⟨hr2, hr, dvd_trans hd1 (dvd_trans hd2 hd3), Nat.ne_of_gt hP_pos⟩
  have hq_in : ∀ i s, q i s ∈ P_all := fun i s =>
    Or.resolve_left (hdvd_P i s (q i s) (hq_pr i s).1 (hq_exact i s).1) (by have h := (hq_pr i s).2.1; omega)
  set M₀ : ℕ := 8 * P_all.prod (fun r => r) with hM₀_def
  have hM₀_pos : 1 ≤ M₀ := Nat.mul_pos (by omega) (Finset.prod_pos (fun r hr => (hodd r hr).1.pos))
  let isNeg : ℕ → Prop := fun r => ∃ i s, r = q i s ∧ ε i s = -(1 : ℤ)
  have htex : ∀ r ∈ P_all, ∃ c : ℕ, Nat.Coprime c r ∧ (isNeg r → jacobiSym (c : ℤ) r = -(1 : ℤ)) ∧ (¬ isNeg r → jacobiSym (c : ℤ) r = 1) := by
    intro r hr
    by_cases hn : isNeg r
    · rcases exists_zmod_nonsquare_of_odd_prime r (hodd r hr).1 (hodd r hr).2 with ⟨c, h1, h2, hcop, hjac⟩
      exact ⟨c, hcop, fun h => hjac, fun h => False.elim (h hn)⟩
    · exact ⟨1, Nat.coprime_one_left r, fun h => False.elim (hn h), fun h => by simp [jacobiSym.one_left]⟩
  let target : ℕ → ℕ := fun r => if h : r ∈ P_all then Classical.choose (htex r h) else 1
  have htspec : ∀ r (hr : r ∈ P_all), Nat.Coprime (target r) r ∧ (isNeg r → jacobiSym (target r : ℤ) r = -(1 : ℤ)) ∧ (¬ isNeg r → jacobiSym (target r : ℤ) r = 1) :=
    fun r hr => by simpa only [target, hr, ↓reduceDIte] using Classical.choose_spec (htex r hr)
  let L_all : List (ℕ × ℕ) := (1, 8) :: P_all.toList.map (fun r => (target r, r))
  have hL_pos : ∀ x ∈ L_all, 1 ≤ x.2 := by
    intro x hx; rcases List.mem_cons.mp hx with rfl | htl
    · omega
    · rcases List.mem_map.mp htl with ⟨r, hr, rfl⟩; exact (hodd r (Finset.mem_toList.mp hr)).1.pos
  have hL_cop : ∀ (a b : Fin L_all.length), a ≠ b → Nat.Coprime (L_all.get a).2 (L_all.get b).2 := by
    have hnodup : P_all.toList.Nodup := Finset.nodup_toList P_all
    have hcop8 : ∀ r ∈ P_all, Nat.Coprime 8 r := fun r hr => by
      have h2 := (Nat.coprime_primes Nat.prime_two (hodd r hr).1).mpr (hodd r hr).2.symm
      have h8 : (8 : ℕ) = 2 ^ 3 := by norm_num
      rw [h8]; exact h2.pow_left 3
    intro a b
    have h0 : ∀ b1 : Fin L_all.length, (0 : Fin L_all.length) ≠ b1 → Nat.Coprime (L_all.get 0).2 (L_all.get b1).2 :=
      Fin.cases (fun h => False.elim (h rfl)) (fun b' h => by
        let ib : Fin P_all.toList.length := ⟨b'.val, by have hb := b'.isLt; simp only [List.length_map] at hb; omega⟩
        have hgb : (L_all.get (Fin.succ b')).2 = P_all.toList.get ib := by simp [L_all, ib]
        rw [show (L_all.get 0).2 = 8 from rfl, hgb]
        exact hcop8 (P_all.toList.get ib) (Finset.mem_toList.mp (List.get_mem P_all.toList ib)))
    have hS : ∀ a' : Fin (P_all.toList.map (fun r => (target r, r))).length, ∀ b1 : Fin L_all.length,
        Fin.succ a' ≠ b1 → Nat.Coprime (L_all.get (Fin.succ a')).2 (L_all.get b1).2 := fun a' =>
      Fin.cases (fun h => by
        let ia : Fin P_all.toList.length := ⟨a'.val, by have ha := a'.isLt; simp only [List.length_map] at ha; omega⟩
        have hga : (L_all.get (Fin.succ a')).2 = P_all.toList.get ia := by simp [L_all, ia]
        rw [hga, show (L_all.get 0).2 = 8 from rfl]
        exact (hcop8 (P_all.toList.get ia) (Finset.mem_toList.mp (List.get_mem P_all.toList ia))).symm)
      (fun b' h => by
        let ia : Fin P_all.toList.length := ⟨a'.val, by have ha := a'.isLt; simp only [List.length_map] at ha; omega⟩
        let ib : Fin P_all.toList.length := ⟨b'.val, by have hb := b'.isLt; simp only [List.length_map] at hb; omega⟩
        have hiab : ia ≠ ib := fun heq => by
          have hv : ia.val = ib.val := congrArg Fin.val heq
          exact h (congrArg Fin.succ (Fin.ext hv))
        have hga : (L_all.get (Fin.succ a')).2 = P_all.toList.get ia := by simp [L_all, ia]
        have hgb : (L_all.get (Fin.succ b')).2 = P_all.toList.get ib := by simp [L_all, ib]
        rw [hga, hgb]
        have hne : P_all.toList.get ia ≠ P_all.toList.get ib := fun heq => hiab ((List.nodup_iff_injective_get.mp hnodup) heq)
        exact (Nat.coprime_primes (hodd (P_all.toList.get ia) (Finset.mem_toList.mp (List.get_mem P_all.toList ia))).1
          (hodd (P_all.toList.get ib) (Finset.mem_toList.mp (List.get_mem P_all.toList ib))).1).mpr hne)
    exact Fin.cases h0 hS a b
  rcases nat_crt_list L_all hL_pos hL_cop with ⟨a₀, ha₀_pos, ha₀_mod⟩
  have ha₀_8 : Nat.ModEq 8 a₀ 1 := ha₀_mod (1, 8) List.mem_cons_self
  have ha₀_r : ∀ r ∈ P_all, Nat.ModEq r a₀ (target r) := fun r hr =>
    ha₀_mod (target r, r) (List.mem_cons_of_mem (1, 8) (List.mem_map.mpr ⟨r, Finset.mem_toList.mpr hr, rfl⟩))
  have hcop_a₀ : Nat.Coprime a₀ M₀ := by
    rw [hM₀_def]
    apply Nat.Coprime.mul_right
    · rw [Nat.Coprime, Nat.ModEq.gcd_eq ha₀_8]; exact Nat.coprime_one_left 8
    · exact Nat.Coprime.prod_right (fun r hr => by rw [Nat.Coprime, Nat.ModEq.gcd_eq (ha₀_r r hr)]; exact (htspec r hr).1)
  have hM₀_dvd : ∀ (i : Fin k) (s : Fin (m i)) (r : ℕ), Nat.Prime r → (t i + s.val) % r = 0 → M₀ % r = 0 := by
    intro i s r hr hmod
    rcases hdvd_P i s r hr hmod with rfl | hmem
    · rw [hM₀_def]; exact Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left (by decide : 2 ∣ 8) (P_all.prod (fun r' => r')))
    · rw [hM₀_def]; exact Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun r' => r') hmem) 8)
  have hqr_all : ∀ p, Nat.Prime p → Nat.ModEq M₀ p a₀ → p ≠ 2 ∧ jacobiSym (2 : ℤ) p = 1 ∧
      (∀ (i : Fin k) (s : Fin (m i)), jacobiSym (q i s : ℤ) p = ε i s) ∧
      (∀ (i : Fin k) (s : Fin (m i)) (r : ℕ), Nat.Prime r → (t i + s.val) % r = 0 → (∀ (i' : Fin k) (s' : Fin (m i')), ε i' s' = -(1 : ℤ) → r ≠ q i' s') → jacobiSym (r : ℤ) p = 1) ∧
      (∀ (i : Fin k) (s : Fin (m i)), jacobiSym ((t i + s.val : ℕ) : ℤ) p = ε i s) := by
    intro p hp hp_mod
    have hp8 : p % 8 = 1 :=
      (Nat.ModEq.of_dvd (by rw [hM₀_def]; exact dvd_mul_right 8 (P_all.prod (fun r => r))) hp_mod).trans ha₀_8
    have hp4 : p % 4 = 1 := by omega
    have hp2 : p ≠ 2 := by omega
    have hjac2 : jacobiSym (2 : ℤ) p = 1 := by
      have hpz8 : (p : ZMod 8) = 1 := (ZMod.natCast_eq_natCast_iff' p 1 8).mpr hp8
      rw [jacobiSym.at_two (Nat.odd_iff.mpr (by omega)), hpz8]; rfl
    have hjac_P : ∀ r ∈ P_all, jacobiSym (r : ℤ) p = jacobiSym (target r : ℤ) r := by
      intro r hr
      have hpr := hodd r hr
      have hr_odd : Odd r := Nat.odd_iff.mpr (Or.resolve_left hpr.1.eq_two_or_odd hpr.2)
      rw [(jacobiSym.quadratic_reciprocity_one_mod_four hp4 hr_odd).symm]
      have hrdvd : r ∣ M₀ := by rw [hM₀_def]; exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun r' => r') hr) 8
      have hpm : Nat.ModEq r p (target r) := (Nat.ModEq.of_dvd hrdvd hp_mod).trans (ha₀_r r hr)
      have hpmZ : (p : ℤ) % (r : ℤ) = (target r : ℤ) % (r : ℤ) := by
        rw [← Int.natCast_emod, ← Int.natCast_emod]; exact congrArg (fun n : ℕ => (n : ℤ)) hpm
      rw [jacobiSym.mod_left (p : ℤ) r, hpmZ, ← jacobiSym.mod_left (target r : ℤ) r]
    have hjac_q : ∀ i s, jacobiSym (q i s : ℤ) p = ε i s := by
      intro i s
      rw [hjac_P (q i s) (hq_in i s)]
      rcases hε i s with hpos1 | hneg1
      · have hnot : ¬ isNeg (q i s) := by
          rintro ⟨i', s', heq, hneg'⟩
          by_cases hi : i = i'
          · subst hi; by_cases hs : s = s'
            · subst hs; omega
            · exact hq_ne_s i s s' hs heq
          · exact hq_ne_i i s i' s' hi heq
        rw [(htspec (q i s) (hq_in i s)).2.2 hnot, hpos1]
      · rw [(htspec (q i s) (hq_in i s)).2.1 ⟨i, s, rfl, hneg1⟩, hneg1]
    have hjac_res : ∀ (i : Fin k) (s : Fin (m i)) (r : ℕ), Nat.Prime r → (t i + s.val) % r = 0 → (∀ (i' : Fin k) (s' : Fin (m i')), ε i' s' = -(1 : ℤ) → r ≠ q i' s') → jacobiSym (r : ℤ) p = 1 := by
      intro i s r hr hmod hne
      rcases hdvd_P i s r hr hmod with rfl | hmem
      · exact hjac2
      · rw [hjac_P r hmem]
        exact (htspec r hmem).2.2 (fun ⟨i', s', hreq, hn⟩ => hne i' s' hn hreq)
    have hjac_ts : ∀ (i : Fin k) (s : Fin (m i)), jacobiSym ((t i + s.val : ℕ) : ℤ) p = ε i s := by
      intro i s
      have hqd : q i s ∣ t i + s.val := Nat.dvd_of_mod_eq_zero (hq_exact i s).1
      set u' := (t i + s.val) / q i s
      have hsp : t i + s.val = q i s * u' := (Nat.mul_div_cancel' hqd).symm
      have hu'_pos : 1 ≤ u' := Nat.div_pos (Nat.le_of_dvd (Nat.add_pos_left (ht i) s.val) hqd) (hq_pr i s).1.pos
      have hu'_jac : jacobiSym (u' : ℤ) p = 1 := by
        apply jacobiSym_nat_eq_one_of_primes p hp hp2 u' hu'_pos
        intro r hr hm
        have hrd : r ∣ u' := Nat.dvd_of_mod_eq_zero hm
        have hrts : r ∣ t i + s.val := by rw [hsp]; exact dvd_mul_of_dvd_right hrd (q i s)
        apply hjac_res i s r hr (Nat.mod_eq_zero_of_dvd hrts)
        intro i' s' hn hreq; subst hreq
        by_cases hi : i = i'
        · subst hi; by_cases hs : s = s'
          · subst hs
            have hq2 : q i s * q i s ∣ t i + s.val := by rw [hsp]; exact Nat.mul_dvd_mul_left (q i s) hrd
            exact (hq_exact i s).2 (Nat.mod_eq_zero_of_dvd hq2)
          · exact hq_ndiv_s i s' s (Ne.symm hs) (Nat.mod_eq_zero_of_dvd hrts)
        · exact hq_ndiv_i i' s' i s (Ne.symm hi) (Nat.mod_eq_zero_of_dvd hrts)
      rw [hsp, Nat.cast_mul, jacobiSym.mul_left, hjac_q i s, hu'_jac, mul_one]
    exact ⟨hp2, hjac2, hjac_q, hjac_res, hjac_ts⟩
  exact ⟨a₀, M₀, hM₀_pos, by rw [hM₀_def]; exact Nat.mul_mod_right 8 (P_all.prod (fun r => r)), hcop_a₀, hM₀_dvd, hqr_all⟩

end Erdos66

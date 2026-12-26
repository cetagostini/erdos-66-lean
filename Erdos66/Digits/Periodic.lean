module

public import Erdos66.Digits.Cyclic
public import Erdos66.Digits.MixedRadix

/-! # Primes, period lengths and boundary contributions -/

@[expose] public section

namespace Erdos66

section
set_option autoImplicit false

/-- From bounded-multiplicative prime intervals in an arithmetic progression, selects for every
sufficiently large Q a prime p in the progression whose 48-digit modulus q satisfies K_min ≤ Q / q <
2 C_m^32 K_min together with (log Q)^5 ≤ (log p)^6 and log p ≤ log Q. -/
theorem ap_prime_select_48block :
    ∀ (m : Fin 16 → ℕ), (∀ (i : Fin 16), (2 : ℕ) ≤ m i) → ∀ (f : ℕ), (2 : ℕ) ≤ f →
      ∀ (K_min : ℕ), (4 : ℕ) ≤ K_min → ∀ (P_min : ℕ), ∀ (P_extra : ℕ), ∀ (a₀ : ℕ),
      ∀ (M₀ : ℕ), (1 : ℕ) ≤ M₀ → ∀ (C_m : ℝ), (1 : ℝ) < C_m → ∀ (N_m : ℕ), (∀ (N : ℕ), N_m ≤ N →
      ∃ (p : ℕ), Nat.Prime p ∧ Nat.ModEq M₀ p a₀ ∧ N < p ∧ (p : ℝ) ≤ C_m * (N : ℝ)) →
      ∃ (Q₀ : ℕ), (3 : ℕ) ≤ Q₀ ∧ ∀ (Q : ℕ), Q₀ ≤ Q → ∃ (p : ℕ), Nat.Prime p ∧ Nat.ModEq M₀ p a₀ ∧
      P_min ≤ p ∧ P_extra ≤ p ∧ (∀ (i : Fin 16), m i ≤ p) ∧ ∀ (q_vec : ℕ), q_vec = (p * f) ^ (32 : ℕ) →
      ∀ (q_cls : ℕ), q_cls = Finset.prod (Finset.univ : Finset (Fin 16)) (fun (i : Fin 16) => m i * f) →
      ∀ (q : ℕ), q = q_vec * q_cls → K_min ≤ Q / q ∧ ((Q / q : ℕ) : ℝ) < (2 : ℝ) * C_m ^ (32 : ℕ) *
      (K_min : ℝ) ∧ (Real.log (Q : ℝ)) ^ (5 : ℕ) ≤ (Real.log (p : ℝ)) ^ (6 : ℕ) ∧
      (0 : ℝ) ≤ Real.log (p : ℝ) ∧ Real.log (p : ℝ) ≤ Real.log (Q : ℝ) ∧
      (Q : ℝ) ≤ ((2 : ℝ) * C_m ^ (32 : ℕ) * (K_min : ℝ) + (2 : ℝ)) * ((f ^ (32 : ℕ) * q_cls : ℕ) : ℝ) *
      ((p : ℝ) ^ (32 : ℕ)) :=
  by
  intro m hm f hf K_min hKmin P_min P_extra a₀ M₀ hM₀ C_m hCm N_m hAP
  let q_cls0 := Finset.prod Finset.univ (fun i : Fin 16 => m i * f)
  let M_const := f ^ 32 * q_cls0
  have hMconst_pos : 1 ≤ M_const := Nat.mul_pos (Nat.one_le_pow 32 f (by omega))
    (Nat.one_le_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr (fun i _ => by have := hm i; positivity)))
  have hCm_pos : (0 : ℝ) < C_m := by linarith
  have hKp : (0 : ℝ) < (K_min : ℝ) := by exact_mod_cast (by omega : 0 < K_min)
  have hMp : (0 : ℝ) < (M_const : ℝ) := by exact_mod_cast (by omega : 0 < M_const)
  let K_hi : ℝ := 2 * C_m ^ 32 * (K_min : ℝ); let m_max := Finset.sup Finset.univ m
  let P_req : ℕ := max (max P_min P_extra) (max N_m (max m_max (max 2 (max (Nat.ceil ((K_hi + 1) * (M_const : ℝ))) (Nat.ceil (Real.exp ((33 : ℝ) ^ 5)))))))
  let Q₀ : ℕ := max 3 (Nat.ceil ((K_min : ℝ) * (M_const : ℝ) * (C_m * ((P_req + 1 : ℕ) : ℝ)) ^ 32) + 1)
  refine ⟨Q₀, le_max_left 3 _, fun Q hQ => ?_⟩
  have hQ_ge3 : 3 ≤ Q := le_trans (le_max_left 3 _) hQ
  have hQ_ge : (K_min : ℝ) * (M_const : ℝ) * (C_m * ((P_req + 1 : ℕ) : ℝ)) ^ 32 ≤ (Q : ℝ) :=
    le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (le_trans (Nat.le_succ _) (le_trans (le_max_right _ _) hQ)))
  let R : ℝ := (Q : ℝ) / ((K_min : ℝ) * (M_const : ℝ))
  let X : ℝ := C_m⁻¹ * Real.rpow R ((1 : ℝ) / 32)
  have hRp : 0 < R := div_pos (by exact_mod_cast (by omega : 0 < Q)) (mul_pos hKp hMp)
  have hX_ge : ((P_req + 1 : ℕ) : ℝ) ≤ X := by
    have hA_pos : 0 < C_m * ((P_req + 1 : ℕ) : ℝ) := by positivity
    have h1 := Real.rpow_le_rpow (pow_nonneg (le_of_lt hA_pos) 32)
      ((le_div_iff₀ (mul_pos hKp hMp)).mpr (by linarith) : (C_m * ((P_req + 1 : ℕ) : ℝ)) ^ 32 ≤ R) (by norm_num : (0 : ℝ) ≤ 1 / 32)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hA_pos), show ((32 : ℕ) : ℝ) * ((1 : ℝ) / 32) = 1 by norm_num, Real.rpow_one] at h1
    have hmul := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (le_of_lt hCm_pos))
    rwa [inv_mul_cancel_left₀ (ne_of_gt hCm_pos)] at hmul
  have hX_pos : 0 < X := lt_of_lt_of_le (by positivity) hX_ge
  let N := Nat.floor X
  have hN_ge : P_req + 1 ≤ N := Nat.le_floor hX_ge
  rcases hAP N (by have : N_m ≤ P_req := le_trans (le_max_left _ _) (le_max_right _ _); omega) with ⟨p, hp_prime, hp_mod, hN_lt_p, hp_le⟩
  have hp_gt : P_req < p := by omega
  have hp_ge_Khi : (K_hi + 1) * (M_const : ℝ) ≤ (p : ℝ) := le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (by
    have : Nat.ceil ((K_hi + 1) * (M_const : ℝ)) ≤ P_req := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))); omega))
  have hp_ge_exp : Real.exp ((33 : ℝ) ^ 5) ≤ (p : ℝ) := le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (by
    have : Nat.ceil (Real.exp ((33 : ℝ) ^ 5)) ≤ P_req := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))); omega))
  have hX32 : X ^ 32 = (Q : ℝ) / (C_m ^ 32 * (K_min : ℝ) * (M_const : ℝ)) := by
    have hpow : (Real.rpow R ((1 : ℝ) / 32)) ^ (32 : ℕ) = R := by
      change (R ^ ((1 : ℝ) / 32)) ^ (32 : ℕ) = R
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hRp), show ((1 : ℝ) / 32) * ((32 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
    dsimp only [X]; rw [mul_pow, inv_pow, hpow]; dsimp only [R]; field_simp
  refine ⟨p, hp_prime, hp_mod, le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_of_lt hp_gt),
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_of_lt hp_gt),
    fun i => by have := Finset.le_sup (f := m) (Finset.mem_univ i); have : m_max ≤ P_req := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)); omega, ?_⟩
  intro q_vec hq_vec q_cls hq_cls q hq
  have hq_eq : q = M_const * p ^ 32 := by rw [hq, hq_vec, hq_cls, mul_pow]; dsimp only [M_const]; ring
  have hq_pos : 0 < q := by rw [hq_eq]; have := hp_prime.pos; positivity
  have hq_rpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_pos
  have hp_rpos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.pos
  have hKq_le_Q : K_min * q ≤ Q := by
    have hr : ((K_min * q : ℕ) : ℝ) ≤ (Q : ℝ) := by
      push_cast [hq_eq]
      have hp_le' : (p : ℝ) ≤ C_m * X := le_trans hp_le (mul_le_mul_of_nonneg_left (Nat.floor_le (le_of_lt hX_pos)) (le_of_lt hCm_pos))
      have hpow : (p : ℝ) ^ 32 ≤ R := by
        calc (p : ℝ) ^ 32 ≤ (C_m * X) ^ 32 := pow_le_pow_left₀ (le_of_lt hp_rpos) hp_le' 32
          _ = R := by rw [mul_pow, hX32]; dsimp only [R]; field_simp
      have hmul := mul_le_mul_of_nonneg_left hpow (mul_nonneg (le_of_lt hKp) (le_of_lt hMp))
      have hrhs : (K_min : ℝ) * (M_const : ℝ) * R = (Q : ℝ) := by dsimp only [R]; field_simp
      linarith
    exact_mod_cast hr
  have hX32_lt : X ^ 32 < (p : ℝ) ^ 32 := pow_lt_pow_left₀ (lt_of_lt_of_le (Nat.lt_floor_add_one X) (by exact_mod_cast (by omega : N + 1 ≤ p))) (le_of_lt hX_pos) (by omega)
  have hdiv_lt : ((Q / q : ℕ) : ℝ) < K_hi := by
    have hq_gt : (Q : ℝ) / (C_m ^ 32 * (K_min : ℝ)) < (q : ℝ) := by
      have hmul := mul_lt_mul_of_pos_left hX32_lt hMp; rw [hX32] at hmul
      have hlhs : (M_const : ℝ) * ((Q : ℝ) / (C_m ^ 32 * (K_min : ℝ) * (M_const : ℝ))) = (Q : ℝ) / (C_m ^ 32 * (K_min : ℝ)) := by field_simp
      have hrhs : (M_const : ℝ) * (p : ℝ) ^ 32 = (q : ℝ) := by rw [hq_eq]; push_cast; rfl
      linarith
    have hlt : (Q : ℝ) / (q : ℝ) < C_m ^ 32 * (K_min : ℝ) := by
      rw [div_lt_iff₀ hq_rpos]; have hpos : 0 < C_m ^ 32 * (K_min : ℝ) := by positivity
      rw [div_lt_iff₀ hpos] at hq_gt; linarith
    have hle : ((Q / q : ℕ) : ℝ) ≤ (Q : ℝ) / (q : ℝ) := (le_div_iff₀ hq_rpos).mpr (by exact_mod_cast Nat.div_mul_le_self Q q)
    dsimp only [K_hi]; have : 0 < C_m ^ 32 * (K_min : ℝ) := (by positivity); linarith
  have hQ_lt : (Q : ℝ) < (K_hi + 1) * (M_const : ℝ) * (p : ℝ) ^ 32 := by
    have hnat : Q < (Q / q + 1) * q := by have := Nat.div_add_mod Q q; have := Nat.mod_lt Q hq_pos; have : (Q / q + 1) * q = q * (Q / q) + q := (by ring); omega
    have h2 : (Q : ℝ) < (K_hi + 1) * (q : ℝ) := lt_trans (show (Q : ℝ) < (((Q / q : ℕ) : ℝ) + 1) * (q : ℝ) by exact_mod_cast hnat) (mul_lt_mul_of_pos_right (by linarith) hq_rpos)
    rw [show (q : ℝ) = (M_const : ℝ) * (p : ℝ) ^ 32 by rw [hq_eq]; push_cast; rfl, ← mul_assoc] at h2; exact h2
  have hQ_le : (Q : ℝ) ≤ (K_hi + 2) * ((f ^ 32 * q_cls : ℕ) : ℝ) * (p : ℝ) ^ 32 := by
    rw [hq_cls]; have : 0 ≤ (M_const : ℝ) * (p : ℝ) ^ 32 := by positivity
    linarith [mul_le_mul_of_nonneg_right (show K_hi + 1 ≤ K_hi + 2 by linarith) this]
  have hlogp_ge : (33 : ℝ) ^ 5 ≤ Real.log (p : ℝ) := by have h := Real.log_le_log (Real.exp_pos _) hp_ge_exp; rwa [Real.log_exp] at h
  have hlogp_nn : 0 ≤ Real.log (p : ℝ) := by linarith [show (0 : ℝ) ≤ (33 : ℝ) ^ 5 by norm_num]
  have hlogp_le : Real.log (p : ℝ) ≤ Real.log (Q : ℝ) := Real.log_le_log hp_rpos (by
    exact_mod_cast le_trans (show p ≤ q by rw [hq_eq]; exact le_trans (le_self_pow₀ hp_prime.one_le (by omega)) (Nat.le_mul_of_pos_left _ hMconst_pos))
      (le_trans (Nat.le_mul_of_pos_left q (by omega : 0 < K_min)) hKq_le_Q))
  have hlogQ_le : Real.log (Q : ℝ) ≤ 33 * Real.log (p : ℝ) := by
    have hQ33 : (Q : ℝ) ≤ (p : ℝ) ^ 33 := calc (Q : ℝ) ≤ (K_hi + 1) * (M_const : ℝ) * (p : ℝ) ^ 32 := le_of_lt hQ_lt
      _ ≤ (p : ℝ) * (p : ℝ) ^ 32 := mul_le_mul_of_nonneg_right hp_ge_Khi (pow_nonneg (le_of_lt hp_rpos) 32)
      _ = (p : ℝ) ^ 33 := by ring
    have h := Real.log_le_log (by exact_mod_cast (by omega : 0 < Q)) hQ33; rwa [Real.log_pow, Nat.cast_ofNat] at h
  have hlogQ5 : (Real.log (Q : ℝ)) ^ 5 ≤ (Real.log (p : ℝ)) ^ 6 :=
    calc (Real.log (Q : ℝ)) ^ 5 ≤ (33 * Real.log (p : ℝ)) ^ 5 := pow_le_pow_left₀ (le_trans hlogp_nn hlogp_le) hlogQ_le 5
      _ = (33 : ℝ) ^ 5 * (Real.log (p : ℝ)) ^ 5 := by ring
      _ ≤ Real.log (p : ℝ) * (Real.log (p : ℝ)) ^ 5 := mul_le_mul_of_nonneg_right hlogp_ge (pow_nonneg hlogp_nn 5)
      _ = (Real.log (p : ℝ)) ^ 6 := by ring
  exact ⟨(Nat.le_div_iff_mul_le hq_pos).mpr hKq_le_Q, hdiv_lt, hlogQ5, hlogp_nn, hlogp_le, hQ_le⟩

end

section
set_option autoImplicit false

/-- For every positive integer k, positive real exponent a, and real x ≥ 1, the k-th power of log x
is bounded above by (k / a)^k * x^a. -/
theorem log_pow_le_const_mul_rpow :
    ∀ (k : ℕ), (1 : ℕ) ≤ k → ∀ (a : ℝ), (0 : ℝ) < a → ∀ (x : ℝ), (1 : ℝ) ≤ x →
      (Real.log x) ^ k ≤ ((k : ℝ) / a) ^ k * Real.rpow x a :=
  by
  intro k hk a ha x hx
  change (Real.log x) ^ k ≤ ((k : ℝ) / a) ^ k * x ^ a
  have hx_pos : (0 : ℝ) < x := lt_of_lt_of_le zero_lt_one hx
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hak_pos : 0 < a / (k : ℝ) := div_pos ha hk_pos
  have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx
  have h1 : Real.log (x ^ (a / (k : ℝ))) ≤ x ^ (a / (k : ℝ)) := by
    have ht := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx_pos (a / (k : ℝ)))
    linarith
  rw [Real.log_rpow hx_pos] at h1
  have h2 : Real.log x ≤ ((k : ℝ) / a) * x ^ (a / (k : ℝ)) := by
    have hmul := mul_le_mul_of_nonneg_left h1 (le_of_lt (div_pos hk_pos ha))
    have hlhs : ((k : ℝ) / a) * (a / (k : ℝ) * Real.log x) = Real.log x := by field_simp
    linarith
  calc (Real.log x) ^ k
      ≤ (((k : ℝ) / a) * x ^ (a / (k : ℝ))) ^ k := pow_le_pow_left₀ hlog_nn h2 k
    _ = ((k : ℝ) / a) ^ k * (x ^ (a / (k : ℝ))) ^ k := mul_pow _ _ k
    _ = ((k : ℝ) / a) ^ k * x ^ a := by
        congr 1
        rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hx_pos)]
        congr 1; field_simp

end

section
set_option autoImplicit false

/-- For a periodic lift D = {x < Q | x % q ∈ D₀}, determines the top carry modulo Q whenever x / q ≠
v / q, bounds boundary-quotient (x / q = v / q) pairs by 2 U_blk, and bounds non-boundary-quotient
bad-residue pairs by (Q / q) U_bd. -/
theorem periodicLift_quotient_carry_and_boundary :
    ∀ (q : ℕ), (1 : ℕ) ≤ q → ∀ (Q : ℕ), (1 : ℕ) ≤ Q → ∀ (D₀ : Set ℕ), (∀ (x : ℕ), x ∈ D₀ → x < q) →
      ∀ (D : Set ℕ), (∀ (x : ℕ), x ∈ D ↔ x < Q ∧ x % q ∈ D₀) → (∀ (v : ℕ), v < Q → ∀ (x : ℕ), x < Q →
      ∀ (y : ℕ), y < Q → ∀ (e : ℕ), e ≤ (1 : ℕ) → x + y = v + e * Q → (x / q < v / q → e = (0 : ℕ)) ∧
      (v / q < x / q → e = (1 : ℕ))) ∧ (∀ (U_blk : ℝ), (∀ (r : ℕ), r < q →
      (cycConv q D₀ D₀ r : ℝ) ≤ U_blk) → ∀ (v : ℕ), v < Q →
      (cycPairConv Q (fun (xy : Prod ℕ ℕ) => indicatorOne D (Prod.fst xy) * indicatorOne D
      (Prod.snd xy) * Set.indicator (Set.ofPred (fun (ab : Prod ℕ ℕ) => Prod.fst ab / q =
      v / q)) (Function.const (Prod ℕ ℕ) (1 : ℕ)) xy) v : ℝ) ≤ (2 : ℝ) * U_blk) ∧ (∀ (Bad : ℕ → ℕ →
      Prop), ∀ (U_bd : ℝ), (∀ (r : ℕ), r < q → (cycPairConv q (fun (xy : Prod ℕ ℕ) =>
      indicatorOne D₀ (Prod.fst xy) * indicatorOne D₀ (Prod.snd xy) * Set.indicator (Set.ofPred (fun
      (ab : Prod ℕ ℕ) => Bad (Prod.fst ab) r)) (Function.const (Prod ℕ ℕ) (1 : ℕ)) xy) r : ℝ) ≤ U_bd) →
      ∀ (v : ℕ), v < Q → (cycPairConv Q (fun (xy : Prod ℕ ℕ) =>
      indicatorOne D (Prod.fst xy) * indicatorOne D (Prod.snd xy) * Set.indicator (Set.ofPred (fun
      (ab : Prod ℕ ℕ) => (Prod.fst ab / q < v / q ∧ Bad (Prod.fst ab % q) (v % q)) ∨
      (v / q < Prod.fst ab / q ∧ Bad (Prod.fst ab % q) ((v + Q) % q)))) (Function.const (Prod ℕ ℕ)
      (1 : ℕ)) xy) v : ℝ) ≤ ((Q / q : ℕ) : ℝ) * U_bd) :=
  by
  classical
  intro q hq Q hQ D₀ hD₀ D hD
  have hqp : 0 < q := by omega
  let ad : ℕ → Finset (ℕ × ℕ) := Finset.HasAntidiagonal.antidiagonal
  have htop : ∀ v < Q, ∀ x < Q, ∀ y < Q, ∀ e ≤ 1, x + y = v + e * Q → (x / q < v / q → e = 0) ∧ (v / q < x / q → e = 1) := by
    intro v hv x hx y hy e he hsum
    have hx_eq := Nat.div_add_mod x q; have hv_eq := Nat.div_add_mod v q; have := Nat.mod_lt x hqp; have := Nat.mod_lt v hqp
    refine ⟨fun hlt => ?_, fun hgt => ?_⟩
    · have : q * (x / q) + q ≤ q * (v / q) := by simpa [mul_add] using Nat.mul_le_mul_left q hlt
      by_contra hne; have he1 : e = 1 := by omega
      rw [he1, one_mul] at hsum; omega
    · have : q * (v / q) + q ≤ q * (x / q) := by simpa [mul_add] using Nat.mul_le_mul_left q hgt
      by_contra hne; have he0 : e = 0 := by omega
      rw [he0, zero_mul, add_zero] at hsum; omega
  have hinj_quot : ∀ (v k e : ℕ) (P : ℕ → Prop),
      ((ad (v + e * Q)).filter (fun xy => xy.1 ∈ D ∧ xy.2 ∈ D ∧ xy.1 / q = k ∧ P (xy.1 % q))).card ≤
      cycPairConv q (fun xy => indicatorOne D₀ xy.1 * indicatorOne D₀ xy.2 * Set.indicator (Set.ofPred (fun ab : ℕ × ℕ => P ab.1)) (Function.const (ℕ × ℕ) 1) xy) ((v + e * Q) % q) := by
    intro v k e P; let r := (v + e * Q) % q; let Box := (Finset.range q) ×ˢ (Finset.range q)
    let W0 : ℕ × ℕ → ℕ := fun xy => indicatorOne D₀ xy.1 * indicatorOne D₀ xy.2 * Set.indicator (Set.ofPred (fun ab : ℕ × ℕ => P ab.1)) (Function.const (ℕ × ℕ) 1) xy
    have hsupp0 : ∀ xy, W0 xy ≠ 0 → xy.1 < q ∧ xy.2 < q := fun xy hne => by
      have h1 := left_ne_zero_of_mul hne
      exact ⟨hD₀ xy.1 (by by_contra hn; exact left_ne_zero_of_mul h1 (Set.indicator_of_notMem hn _)),
             hD₀ xy.2 (by by_contra hn; exact right_ne_zero_of_mul h1 (Set.indicator_of_notMem hn _))⟩
    have hpair0 : ∀ n, pairConv W0 n = (Box.filter (fun xy => xy.1 + xy.2 = n ∧ xy.1 ∈ D₀ ∧ xy.2 ∈ D₀ ∧ P xy.1)).card := fun n => by
      rw [pairConv_filter_lt q W0 hsupp0 n,
          show (ad n).filter (fun xy => xy.1 < q ∧ xy.2 < q) = Box.filter (fun xy => xy.1 + xy.2 = n) by
            ext xy; simp only [ad, Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal, Box, Finset.mem_product, Finset.mem_range]; tauto,
          Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_filter]
      apply Finset.sum_congr rfl; intro xy _; dsimp only [W0, indicatorOne]
      by_cases hs : xy.1 + xy.2 = n <;> by_cases h1 : xy.1 ∈ D₀ <;> by_cases h2 : xy.2 ∈ D₀ <;> by_cases h3 : P xy.1 <;> simp [hs, h1, h2, h3]
    have hcyc0 : cycPairConv q W0 r = (Box.filter (fun xy => (xy.1 + xy.2 = r ∨ xy.1 + xy.2 = r + q) ∧ xy.1 ∈ D₀ ∧ xy.2 ∈ D₀ ∧ P xy.1)).card := by
      unfold cycPairConv; rw [hpair0 r, hpair0 (r + q), ← Finset.card_union_of_disjoint
        (Finset.disjoint_left.mpr (fun xy h1 h2 => by have := (Finset.mem_filter.mp h1).2.1; have := (Finset.mem_filter.mp h2).2.1; omega))]
      congr 1; ext xy; simp only [Finset.mem_union, Finset.mem_filter]; tauto
    rw [hcyc0]; apply Finset.card_le_card_of_injOn (fun xy => (xy.1 % q, xy.2 % q))
    · intro xy hxy; have hf := Finset.mem_filter.mp hxy; have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hf.1
      have hm1 := Nat.mod_lt xy.1 hqp; have hm2 := Nat.mod_lt xy.2 hqp
      have hd := Nat.div_add_mod (xy.1 % q + xy.2 % q) q; rw [Nat.add_mod_mod, Nat.mod_add_mod, hsum] at hd
      have hqle : (xy.1 % q + xy.2 % q) / q ≤ 1 := by have := Nat.div_lt_of_lt_mul (show xy.1 % q + xy.2 % q < q * 2 by omega); omega
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr hm1, Finset.mem_range.mpr hm2⟩, ?_, ((hD xy.1).mp hf.2.1).2, ((hD xy.2).mp hf.2.2.1).2, hf.2.2.2.2⟩
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hqle with h0 | h1'
      · left; rw [h0, mul_zero, zero_add] at hd; exact hd.symm
      · right; rw [h1', mul_one, add_comm] at hd; exact hd.symm
    · intro xy₁ h₁ xy₂ h₂ heq; have hf1 := Finset.mem_filter.mp h₁; have hf2 := Finset.mem_filter.mp h₂
      have hs1 := Finset.HasAntidiagonal.mem_antidiagonal.mp hf1.1; have hs2 := Finset.HasAntidiagonal.mem_antidiagonal.mp hf2.1
      have hmod : xy₁.1 % q = xy₂.1 % q := congrArg Prod.fst heq
      have hfst : xy₁.1 = xy₂.1 := by rw [← Nat.div_add_mod xy₁.1 q, ← Nat.div_add_mod xy₂.1 q, hf1.2.2.2.1, hf2.2.2.2.1, hmod]
      exact Prod.ext hfst (by omega)
  refine ⟨htop, fun U_blk hU_blk v hv => ?_, fun Bad U_bd hU_bd v hv => ?_⟩
  · let Wbq : ℕ × ℕ → ℕ := fun xy => indicatorOne D xy.1 * indicatorOne D xy.2 * Set.indicator (Set.ofPred (fun ab : ℕ × ℕ => ab.1 / q = v / q)) (Function.const (ℕ × ℕ) 1) xy
    have hterm : ∀ e, (pairConv Wbq (v + e * Q) : ℝ) ≤ U_blk := fun e => by
      have hcard : pairConv Wbq (v + e * Q) = ((ad (v + e * Q)).filter (fun xy => xy.1 ∈ D ∧ xy.2 ∈ D ∧ xy.1 / q = v / q ∧ True)).card := by
        unfold pairConv; rw [Finset.card_eq_sum_ones, Finset.sum_filter]; apply Finset.sum_congr rfl; intro xy _
        dsimp only [Wbq, indicatorOne]; by_cases h1 : xy.1 ∈ D <;> by_cases h2 : xy.2 ∈ D <;> by_cases h3 : xy.1 / q = v / q <;> simp [h1, h2, h3]
      have hle := hinj_quot v (v / q) e (fun _ => True)
      rw [show cycPairConv q (fun xy => indicatorOne D₀ xy.1 * indicatorOne D₀ xy.2 * Set.indicator (Set.ofPred (fun _ : ℕ × ℕ => True)) (Function.const (ℕ × ℕ) 1) xy) ((v + e * Q) % q) =
          cycConv q D₀ D₀ ((v + e * Q) % q) by unfold cycPairConv cycConv pairConv sumConv; congr 1 <;> (apply Finset.sum_congr rfl; intro xy _; rw [Set.indicator_of_mem (show xy ∈ Set.ofPred (fun _ => True) from trivial)]; simp)] at hle
      exact le_trans (Nat.cast_le.mpr (by rw [hcard]; convert hle using 2; ext xy; simp)) (hU_blk ((v + e * Q) % q) (Nat.mod_lt _ hqp))
    have h0 := hterm 0; simp only [zero_mul, add_zero] at h0; have h1 := hterm 1; simp only [one_mul] at h1
    unfold cycPairConv; push_cast; linarith
  · let Wnbq : ℕ × ℕ → ℕ := fun xy => indicatorOne D xy.1 * indicatorOne D xy.2 * Set.indicator (Set.ofPred (fun ab : ℕ × ℕ =>
      (ab.1 / q < v / q ∧ Bad (ab.1 % q) (v % q)) ∨ (v / q < ab.1 / q ∧ Bad (ab.1 % q) ((v + Q) % q)))) (Function.const (ℕ × ℕ) 1) xy
    have hdisj_k : ∀ (e : ℕ) (P : ℕ → Prop) (S : Finset ℕ), Set.PairwiseDisjoint (S : Set ℕ) (fun k => (ad (v + e * Q)).filter (fun xy => xy.1 ∈ D ∧ xy.2 ∈ D ∧ xy.1 / q = k ∧ P (xy.1 % q))) :=
      fun e P S k₁ _ k₂ _ hne => by dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro xy h1 h2; exact hne ((Finset.mem_filter.mp h1).2.2.2.1.symm.trans (Finset.mem_filter.mp h2).2.2.2.1)
    have hc0 : pairConv Wnbq v = (Finset.range (v / q)).sum (fun k => ((ad (v + 0 * Q)).filter (fun xy => xy.1 ∈ D ∧ xy.2 ∈ D ∧ xy.1 / q = k ∧ Bad (xy.1 % q) (v % q))).card) := by
      unfold pairConv; rw [show (ad v).sum Wnbq = ((ad v).filter (fun xy => xy.1 ∈ D ∧ xy.2 ∈ D ∧ xy.1 / q < v / q ∧ Bad (xy.1 % q) (v % q))).card by
        rw [Finset.card_eq_sum_ones, Finset.sum_filter]; apply Finset.sum_congr rfl; intro xy hxy
        have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hxy; dsimp only [Wnbq, indicatorOne]
        by_cases h1 : xy.1 ∈ D
        · by_cases h2 : xy.2 ∈ D
          · have hgf : ¬(v / q < xy.1 / q) := fun hgt => by have := (htop v hv xy.1 ((hD xy.1).mp h1).1 xy.2 ((hD xy.2).mp h2).1 0 (by omega) (by omega)).2 hgt; omega
            by_cases h3 : xy.1 / q < v / q <;> by_cases h4 : Bad (xy.1 % q) (v % q) <;> simp [h1, h2, h3, h4, hgf]
          · simp [h1, h2]
        · simp [h1], ← Finset.card_biUnion]
      · congr 1; ext xy; simp only [zero_mul, add_zero, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range]
        exact ⟨fun ⟨hm, h1, h2, hlt, hb⟩ => ⟨xy.1 / q, hlt, hm, h1, h2, rfl, hb⟩, fun ⟨_, hk, hm, h1, h2, he, hb⟩ => ⟨hm, h1, h2, he ▸ hk, hb⟩⟩
      · exact hdisj_k 0 (fun a => Bad a (v % q)) (Finset.range (v / q))
    let S_hi := (Finset.range (Q / q + 1)).filter (fun k => v / q < k)
    have hc1 : pairConv Wnbq (v + Q) = S_hi.sum (fun k => ((ad (v + 1 * Q)).filter (fun xy => xy.1 ∈ D ∧ xy.2 ∈ D ∧ xy.1 / q = k ∧ Bad (xy.1 % q) ((v + Q) % q))).card) := by
      unfold pairConv; rw [show (ad (v + Q)).sum Wnbq = ((ad (v + Q)).filter (fun xy => xy.1 ∈ D ∧ xy.2 ∈ D ∧ v / q < xy.1 / q ∧ Bad (xy.1 % q) ((v + Q) % q))).card by
        rw [Finset.card_eq_sum_ones, Finset.sum_filter]; apply Finset.sum_congr rfl; intro xy hxy
        have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hxy; dsimp only [Wnbq, indicatorOne]
        by_cases h1 : xy.1 ∈ D
        · by_cases h2 : xy.2 ∈ D
          · have hlf : ¬(xy.1 / q < v / q) := fun hlt => by have := (htop v hv xy.1 ((hD xy.1).mp h1).1 xy.2 ((hD xy.2).mp h2).1 1 (by omega) (by omega)).1 hlt; omega
            by_cases h3 : v / q < xy.1 / q <;> by_cases h4 : Bad (xy.1 % q) ((v + Q) % q) <;> simp [h1, h2, h3, h4, hlf]
          · simp [h1, h2]
        · simp [h1], ← Finset.card_biUnion]
      · congr 1; ext xy; simp only [one_mul, Finset.mem_filter, Finset.mem_biUnion, S_hi, Finset.mem_range]
        exact ⟨fun ⟨hm, h1, h2, hgt, hb⟩ => ⟨xy.1 / q, ⟨by have := Nat.div_le_div_right (le_of_lt ((hD xy.1).mp h1).1) (c := q); omega, hgt⟩, hm, h1, h2, rfl, hb⟩,
               fun ⟨_, ⟨_, hgt⟩, hm, h1, h2, he, hb⟩ => ⟨hm, h1, h2, he ▸ hgt, hb⟩⟩
      · exact hdisj_k 1 (fun a => Bad a ((v + Q) % q)) S_hi
    have hcard_tot : (Finset.range (v / q)).card + S_hi.card = Q / q := by
      have hv_le := Nat.div_le_div_right (le_of_lt hv) (c := q)
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr (fun k h1 h2 => by have := Finset.mem_range.mp h1; have := (Finset.mem_filter.mp h2).2; omega)),
          show Finset.range (v / q) ∪ S_hi = (Finset.range (Q / q + 1)).erase (v / q) by ext k; simp only [Finset.mem_union, Finset.mem_range, S_hi, Finset.mem_filter, Finset.mem_erase]; omega,
          Finset.card_erase_of_mem (Finset.mem_range.mpr (Nat.lt_succ_of_le hv_le)), Finset.card_range]; exact Nat.add_sub_cancel (Q / q) 1
    have hb0 : (pairConv Wnbq v : ℝ) ≤ ((Finset.range (v / q)).card : ℝ) * U_bd := by
      rw [hc0]; push_cast
      calc Finset.sum (Finset.range (v / q)) _ ≤ Finset.sum (Finset.range (v / q)) (fun _ => U_bd) :=
            Finset.sum_le_sum (fun k _ => le_trans (Nat.cast_le.mpr (hinj_quot v k 0 (fun a => Bad a (v % q)))) (by simpa only [zero_mul, add_zero] using hU_bd (v % q) (Nat.mod_lt v hqp)))
        _ = ((Finset.range (v / q)).card : ℝ) * U_bd := by rw [Finset.sum_const, nsmul_eq_mul]
    have hb1 : (pairConv Wnbq (v + Q) : ℝ) ≤ (S_hi.card : ℝ) * U_bd := by
      rw [hc1]; push_cast
      calc Finset.sum S_hi _ ≤ Finset.sum S_hi (fun _ => U_bd) :=
            Finset.sum_le_sum (fun k _ => le_trans (Nat.cast_le.mpr (hinj_quot v k 1 (fun a => Bad a ((v + Q) % q)))) (by simpa only [one_mul] using hU_bd ((v + Q) % q) (Nat.mod_lt (v + Q) hqp)))
        _ = (S_hi.card : ℝ) * U_bd := by rw [Finset.sum_const, nsmul_eq_mul]
    unfold cycPairConv; push_cast
    rw [← (show ((Finset.range (v / q)).card : ℝ) + (S_hi.card : ℝ) = ((Q / q : ℕ) : ℝ) by exact_mod_cast hcard_tot), add_mul]; linarith

end

section
set_option autoImplicit false

/-- Folds a bounded weight function W on [0, Q) onto V = (ZMod p)^32 via the 32-digit base-(p f)
residue map, proving the fiber cap (Q / q + 1) f^32 q_cls, total mass preservation, and the
2^32-shift unfolding inequality for sums over D. -/
theorem periodicLift48_fold_weight_bound :
    ∀ (p : ℕ), Nat.Prime p → ∀ (f : ℕ), (2 : ℕ) ≤ f → ∀ (m : Fin 16 →
      ℕ), (∀ (i : Fin 16), (2 : ℕ) ≤ m i) → ∀ (q_vec : ℕ), q_vec = (p * f) ^ (32 : ℕ) →
      ∀ (q_cls : ℕ), q_cls = Finset.prod (Finset.univ : Finset (Fin 16)) (fun (i : Fin 16) => m i * f) →
      ∀ (q : ℕ), q = q_vec * q_cls → ∀ (Q : ℕ), (1 : ℕ) ≤ Q → ∀ (u_dec : ℕ → Fin 16 →
      Prod (ZMod p) (ZMod p)), (∀ (x : ℕ), ∀ (i : Fin 16), u_dec x i =
      Prod.mk (((x / (p * f) ^ ((2 : ℕ) * Fin.val i)) % p : ℕ) : ZMod p) (((x / (p * f) ^
      ((2 : ℕ) * Fin.val i + (1 : ℕ))) % p : ℕ) : ZMod p)) → ∀ (W : ℕ → ℝ), (∀ (y : ℕ), y < Q →
      (0 : ℝ) ≤ W y ∧ W y ≤ (1 : ℝ)) → ∀ (W_tilde : (Fin 16 → Prod (ZMod p) (ZMod p)) →
      ℝ), (∀ (z : Fin 16 → Prod (ZMod p) (ZMod p)), W_tilde z =
      Finset.sum (Finset.filter (fun (y : ℕ) => u_dec y = z) (Finset.range Q)) W) → (∀ (z : Fin 16 →
      Prod (ZMod p) (ZMod p)), (0 : ℝ) ≤ W_tilde z ∧ W_tilde z ≤
      (((Q / q + (1 : ℕ)) * f ^ (32 : ℕ) * q_cls : ℕ) : ℝ)) ∧
      finsum W_tilde = Finset.sum (Finset.range Q) W ∧ (∀ (S_all : Set (Fin 16 →
      Prod (ZMod p) (ZMod p))), ∀ (D : Set ℕ), (∀ (x : ℕ), x ∈ D → x < Q ∧ u_dec x ∈ S_all) →
      ∀ (M_bound : ℝ), (∀ (w : Fin 16 → Prod (ZMod p) (ZMod p)),
      finsum (Set.indicator S_all (fun (z : Fin 16 → Prod (ZMod p) (ZMod p)) => W_tilde (w - z))) ≤
      M_bound) → ∀ (v : ℕ), v < Q → Finset.sum (Finset.range Q) (Set.indicator D (fun (x : ℕ) =>
      W ((v + Q - x) % Q))) ≤ (2 : ℝ) ^ (32 : ℕ) * M_bound) :=
  by
  classical
  intro p hp f hf m hm q_vec hq_vec q_cls hq_cls q hq Q hQ u_dec hu_dec W hW W_tilde hWt
  obtain ⟨p', rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by have := hp.two_le; omega⟩
  let B := (p' + 1) * f; let V := Fin 16 → ZMod (p' + 1) × ZMod (p' + 1)
  have hB2 : 2 ≤ B := by dsimp only [B]; nlinarith
  have hBp : 0 < B := by omega
  have hqvec_pos : 0 < q_vec := by rw [hq_vec]; positivity
  have hqcls_pos : 0 < q_cls := by rw [hq_cls]; exact Finset.prod_pos (fun i _ => by have := hm i; positivity)
  have hq_pos : 0 < q := by rw [hq]; exact Nat.mul_pos hqvec_pos hqcls_pos
  have hQp : 0 < Q := by omega
  let toV : (Fin 32 → ZMod (p' + 1)) → V := fun x i => (x ⟨2 * i.val, by omega⟩, x ⟨2 * i.val + 1, by omega⟩)
  let fromV : V → (Fin 32 → ZMod (p' + 1)) := fun z r => if r.val % 2 = 0 then (z ⟨r.val / 2, by omega⟩).1 else (z ⟨r.val / 2, by omega⟩).2
  have hfromV_toV : ∀ x, fromV (toV x) = x := fun x => funext (fun r => by
    dsimp only [toV, fromV]; by_cases h : r.val % 2 = 0
    · simp only [h, ↓reduceIte]; congr 1; exact Fin.ext (by dsimp; omega)
    · simp only [h, ↓reduceIte]; congr 1; exact Fin.ext (by dsimp; omega))
  -- Digit invariance mod q_vec
  have hmod_dig : ∀ a (r : Fin 32), ((a % q_vec) / B ^ r.val) % (p' + 1) = (a / B ^ r.val) % (p' + 1) := fun a r => by
    rcases (show B ^ r.val * B ∣ q_vec by rw [hq_vec, ← pow_succ]; exact pow_dvd_pow B r.isLt) with ⟨t, ht⟩
    have h1 : a = a % q_vec + B ^ r.val * (B * (t * (a / q_vec))) := by
      calc a = a % q_vec + q_vec * (a / q_vec) := (Nat.mod_add_div a q_vec).symm
        _ = a % q_vec + B ^ r.val * (B * (t * (a / q_vec))) := by rw [ht]; ring
    have h2 : a / B ^ r.val = (a % q_vec) / B ^ r.val + B * (t * (a / q_vec)) := by
      conv_lhs => rw [h1]; rw [Nat.add_mul_div_left _ _ (pow_pos hBp r.val)]
    rw [h2]; dsimp only [B]
    rw [show (p' + 1) * f * (t * (a / q_vec)) = (p' + 1) * (f * (t * (a / q_vec))) by ring, Nat.add_mul_mod_self_left]
  have hu_mod : ∀ a, u_dec (a % q_vec) = u_dec a := fun a => funext (fun i => by
    rw [hu_dec, hu_dec]; exact Prod.ext (congrArg Nat.cast (hmod_dig a ⟨2 * i.val, by omega⟩)) (congrArg Nat.cast (hmod_dig a ⟨2 * i.val + 1, by omega⟩)))
  have hu_eq_toV : ∀ a, u_dec a = toV (fillerModVec 32 p' f a) := fun a => funext (fun i => by rw [hu_dec]; rfl)
  -- Fiber bound on W_tilde z
  have hfiber_bds : ∀ z, 0 ≤ W_tilde z ∧ W_tilde z ≤ (((Q / q + 1) * f ^ 32 * q_cls : ℕ) : ℝ) := fun z => by
    rw [hWt z]
    refine ⟨Finset.sum_nonneg (fun y hy => (hW y (Finset.mem_range.mp (Finset.mem_filter.mp hy).1)).1), ?_⟩
    have hle_card : ((Finset.range Q).filter (fun y => u_dec y = z)).sum W ≤ (((Finset.range Q).filter (fun y => u_dec y = z)).card : ℝ) := by
      calc _ ≤ ((Finset.range Q).filter (fun y => u_dec y = z)).sum (fun _ => (1 : ℝ)) :=
            Finset.sum_le_sum (fun y hy => (hW y (Finset.mem_range.mp (Finset.mem_filter.mp hy).1)).2)
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    refine le_trans hle_card (Nat.cast_le.mpr ?_)
    let Sv : Set ℕ := Set.ofPred (fun a => a < q_vec ∧ fillerModVec 32 p' f a ∈ ({fromV z} : Set (Fin 32 → ZMod (p' + 1))))
    have hfin_v : Sv.Finite := (Set.finite_lt_nat q_vec).subset (fun _ h => h.1)
    have hcv : hfin_v.toFinset.card = f ^ 32 := by
      rw [← Set.ncard_eq_toFinset_card Sv hfin_v]
      have h1 := fillerBuffer_lift_ncard 32 (by omega) p' f hf ({fromV z} : Set (Fin 32 → ZMod (p' + 1)))
      rw [Set.ncard_singleton, mul_one] at h1; simpa only [Sv, hq_vec] using h1
    rw [show (Q / q + 1) * f ^ 32 * q_cls = ((Finset.range ((Q / q + 1) * q_cls)) ×ˢ hfin_v.toFinset).card by
      rw [Finset.card_product, Finset.card_range, hcv]; ring]
    apply Finset.card_le_card_of_injOn (fun y => (y / q_vec, y % q_vec))
    · intro y hy; have hf' := Finset.mem_filter.mp hy
      have hQ_lt : Q < q_vec * ((Q / q + 1) * q_cls) := by
        have := Nat.div_add_mod Q q; have := Nat.mod_lt Q hq_pos
        have : q_vec * ((Q / q + 1) * q_cls) = q * (Q / q) + q := by rw [hq]; ring
        omega
      have hmz : fillerModVec 32 p' f (y % q_vec) = fromV z := by
        rw [← hfromV_toV (fillerModVec 32 p' f (y % q_vec)), ← hu_eq_toV, hu_mod, hf'.2]
      exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.div_lt_of_lt_mul (lt_trans (Finset.mem_range.mp hf'.1) hQ_lt)),
        (hfin_v.mem_toFinset).mpr ⟨Nat.mod_lt y hqvec_pos, Set.mem_singleton_iff.mpr hmz⟩⟩
    · intro y₁ _ y₂ _ h
      have h1 : y₁ / q_vec = y₂ / q_vec := congrArg Prod.fst h
      have h2 : y₁ % q_vec = y₂ % q_vec := congrArg Prod.snd h
      rw [← Nat.div_add_mod y₁ q_vec, ← Nat.div_add_mod y₂ q_vec, h1, h2]
  have hmass : finsum W_tilde = (Finset.range Q).sum W := by
    rw [finsum_eq_sum_of_fintype]; simp_rw [hWt]
    exact Finset.sum_fiberwise_of_maps_to (g := u_dec) (fun _ _ => Finset.mem_univ _) W
  refine ⟨hfiber_bds, hmass, ?_⟩
  -- Unfolding bound via 2^32 carry shifts
  intro S_all D hD M_bound hM v hv
  let yOf : ℕ → ℕ := fun x => (v + Q - x) % Q
  let w_target : Bool → (Fin 31 → Bool) → V := fun e_Q β i =>
    let cin : Fin 32 → ℕ := fun r => cond ((Fin.cons false β : Fin 32 → Bool) r) 1 0
    u_dec (v + cond e_Q 1 0 * Q) i - (((cin ⟨2 * i.val, by omega⟩ : ℕ) : ZMod (p' + 1)), ((cin ⟨2 * i.val + 1, by omega⟩ : ℕ) : ZMod (p' + 1)))
  have hex_shift : ∀ x ∈ D, ∃ (e_Q : Bool) (β : Fin 31 → Bool), x + yOf x = v + cond e_Q 1 0 * Q ∧ u_dec (yOf x) = w_target e_Q β - u_dec x := fun x hx => by
    have hxQ := (hD x hx).1; let y := yOf x; have hyQ : y < Q := Nat.mod_lt _ hQp
    let e_Q : Bool := decide (v < x)
    have hxy_eq : x + y = v + cond e_Q 1 0 * Q := by
      dsimp only [y, yOf, e_Q]; by_cases hlt : v < x
      · rw [decide_eq_true hlt, Bool.cond_true, one_mul, Nat.mod_eq_of_lt (by omega : v + Q - x < Q)]; omega
      · rw [decide_eq_false hlt, Bool.cond_false, zero_mul, add_zero, show v + Q - x = (v - x) + Q by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : v - x < Q)]; omega
    let v_e := v + cond e_Q 1 0 * Q
    have hmod_qv : (x % q_vec + y % q_vec) % q_vec = v_e % q_vec := by rw [Nat.add_mod_mod, Nat.mod_add_mod, hxy_eq]
    have hlt_qv : x % q_vec + y % q_vec < q_vec * 2 := by have := Nat.mod_lt x hqvec_pos; have := Nat.mod_lt y hqvec_pos; omega
    have htop_le : (x % q_vec + y % q_vec) / q_vec ≤ 1 := by have := Nat.div_lt_of_lt_mul hlt_qv; omega
    have hqv_sum : x % q_vec + y % q_vec = v_e % q_vec + ((x % q_vec + y % q_vec) / q_vec) * q_vec := by
      have := Nat.div_add_mod (x % q_vec + y % q_vec) q_vec; rw [hmod_qv] at this; linarith
    rcases (base_add_carry_iff B hB2 32 (x % q_vec) (hq_vec ▸ Nat.mod_lt x hqvec_pos)
      (y % q_vec) (hq_vec ▸ Nat.mod_lt y hqvec_pos) (v_e % q_vec) (hq_vec ▸ Nat.mod_lt v_e hqvec_pos)
      0 (by omega) _ htop_le).1.mp (by simpa [hq_vec] using hqv_sum) with ⟨η, hη0, _, hηs⟩
    let β : Fin 31 → Bool := fun t => decide (η (Fin.succ ⟨t.val, by omega⟩) = 1)
    have hη_eq : ∀ r : Fin 32, η (Fin.castSucc r) = cond ((Fin.cons false β : Fin 32 → Bool) r) 1 0 :=
      Fin.cases (by simp [hη0]) (fun t => by
        simp only [Fin.cons_succ, β]; rw [show Fin.castSucc (Fin.succ t) = Fin.succ ⟨t.val, by omega⟩ from Fin.ext (by simp)]
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hηs ⟨t.val, by omega⟩).1 with h' | h' <;> (rw [h']; simp))
    refine ⟨e_Q, β, hxy_eq, funext (fun i => ?_)⟩
    have hdig : ∀ r : Fin 32, (((x / B ^ r.val) % (p' + 1) : ℕ) : ZMod (p' + 1)) + (((y / B ^ r.val) % (p' + 1) : ℕ) : ZMod (p' + 1)) +
        ((cond ((Fin.cons false β : Fin 32 → Bool) r) 1 0 : ℕ) : ZMod (p' + 1)) = (((v_e / B ^ r.val) % (p' + 1) : ℕ) : ZMod (p' + 1)) := fun r => by
      have hcin : η (Fin.castSucc r) ≤ 1 := by rw [hη_eq r]; cases (Fin.cons false β : Fin 32 → Bool) r <;> simp
      have hm := ((fillerBuffer_digit_split_iff p' f hf _ (Nat.mod_lt _ hBp) _ (Nat.mod_lt _ hBp) _ (Nat.mod_lt _ hBp)
        _ hcin _ (hηs r).1).2.mp (hηs r).2).1
      dsimp only [B] at hm; rw [Nat.mod_mul_right_mod, Nat.mod_mul_right_mod, Nat.mod_mul_right_mod, hη_eq r] at hm
      change ((((x % q_vec) / B ^ r.val) % (p' + 1) : ℕ) : ZMod (p' + 1)) + ((((y % q_vec) / B ^ r.val) % (p' + 1) : ℕ) : ZMod (p' + 1)) +
          ((cond ((Fin.cons false β : Fin 32 → Bool) r) 1 0 : ℕ) : ZMod (p' + 1)) =
        ((((v_e % q_vec) / B ^ r.val) % (p' + 1) : ℕ) : ZMod (p' + 1)) at hm
      rwa [hmod_dig x r, hmod_dig y r, hmod_dig v_e r] at hm
    rw [Pi.sub_apply, hu_dec y i, hu_dec x i]; dsimp only [w_target]; rw [hu_dec v_e i]
    have h1 := hdig ⟨2 * i.val, by omega⟩; have h2 := hdig ⟨2 * i.val + 1, by omega⟩
    exact Prod.ext (by simp only [Prod.fst_sub]; dsimp only [B] at h1; rw [← h1]; ring)
      (by simp only [Prod.snd_sub]; dsimp only [B] at h2; rw [← h2]; ring)
  let Fiber : Bool → (Fin 31 → Bool) → V → Finset ℕ := fun e_Q β z =>
    (Finset.range Q).filter (fun x => x ∈ D ∧ u_dec x = z ∧ x + yOf x = v + cond e_Q 1 0 * Q ∧ u_dec (yOf x) = w_target e_Q β - z)
  have hfiber_le : ∀ e_Q β z, (Fiber e_Q β z).sum (fun x => W (yOf x)) ≤ W_tilde (w_target e_Q β - z) := fun e_Q β z => by
    rw [hWt (w_target e_Q β - z)]
    have hinj : Set.InjOn yOf (Fiber e_Q β z : Set ℕ) := fun x₁ h₁ x₂ h₂ heq => by
      have hf1 := (Finset.mem_filter.mp h₁).2.2.2.1; have hf2 := (Finset.mem_filter.mp h₂).2.2.2.1; rw [heq] at hf1; omega
    rw [← Finset.sum_image (fun x₁ h₁ x₂ h₂ heq => hinj h₁ h₂ heq)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (fun y hy => by
      rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hQp), (Finset.mem_filter.mp hx).2.2.2.2⟩)
      (fun y hy _ => (hW y (Finset.mem_range.mp (Finset.mem_filter.mp hy).1)).1)
  have hD_sum : (Finset.range Q).sum (Set.indicator D (fun x => W (yOf x))) = ((Finset.range Q).filter (· ∈ D)).sum (fun x => W (yOf x)) := by
    rw [Finset.sum_filter]; exact Finset.sum_congr rfl (fun x _ => by by_cases hx : x ∈ D <;> simp [hx])
  rw [hD_sum]; have hSfin : S_all.Finite := Set.toFinite S_all
  let term : Bool × (Fin 31 → Bool) → ℕ → ℝ := fun eb x => if x + yOf x = v + cond eb.1 1 0 * Q ∧ u_dec (yOf x) = w_target eb.1 eb.2 - u_dec x then W (yOf x) else 0
  have hdom : ((Finset.range Q).filter (· ∈ D)).sum (fun x => W (yOf x)) ≤
      ∑ eb : Bool × (Fin 31 → Bool), ∑ z ∈ hSfin.toFinset, (Fiber eb.1 eb.2 z).sum (fun x => W (yOf x)) := by
    have hinner : ∀ eb : Bool × (Fin 31 → Bool), ∑ z ∈ hSfin.toFinset, (Fiber eb.1 eb.2 z).sum (fun x => W (yOf x)) =
        ((Finset.range Q).filter (· ∈ D)).sum (term eb) := fun eb => by
      have hpart : ∀ z ∈ hSfin.toFinset, (Fiber eb.1 eb.2 z).sum (fun x => W (yOf x)) = (((Finset.range Q).filter (· ∈ D)).filter (fun x => u_dec x = z)).sum (term eb) := fun z _ => by
        dsimp only [Fiber, term]; rw [Finset.filter_filter, Finset.sum_filter, Finset.sum_filter]
        refine Finset.sum_congr rfl (fun x _ => ?_)
        by_cases h1 : x ∈ D <;> by_cases h2 : u_dec x = z
        · subst h2; simp [h1]
        · simp [h1, h2]
        · simp [h1]
        · simp [h1]
      rw [Finset.sum_congr rfl hpart]
      exact Finset.sum_fiberwise_of_maps_to (g := u_dec) (fun x hx => (hSfin.mem_toFinset).mpr (hD x (Finset.mem_filter.mp hx).2).2) _
    rw [Finset.sum_congr rfl (fun eb _ => hinner eb), Finset.sum_comm]
    refine Finset.sum_le_sum (fun x hx => ?_)
    rcases hex_shift x (Finset.mem_filter.mp hx).2 with ⟨e_Q, β, h1, h2⟩
    calc W (yOf x) = term (e_Q, β) x := by dsimp only [term]; simp only [h1, h2, and_self, ↓reduceIte]
      _ ≤ ∑ eb : Bool × (Fin 31 → Bool), term eb x := by
          apply Finset.single_le_sum (f := fun eb => term eb x) (fun eb _ => ?_) (Finset.mem_univ (e_Q, β))
          dsimp only [term]; split_ifs
          · exact (hW _ (Nat.mod_lt _ hQp)).1
          · exact le_refl 0
  calc ((Finset.range Q).filter (· ∈ D)).sum (fun x => W (yOf x))
      ≤ ∑ eb : Bool × (Fin 31 → Bool), ∑ z ∈ hSfin.toFinset, (Fiber eb.1 eb.2 z).sum (fun x => W (yOf x)) := hdom
    _ ≤ ∑ eb : Bool × (Fin 31 → Bool), ∑ z ∈ hSfin.toFinset, W_tilde (w_target eb.1 eb.2 - z) :=
        Finset.sum_le_sum (fun eb _ => Finset.sum_le_sum (fun z _ => hfiber_le eb.1 eb.2 z))
    _ = ∑ eb : Bool × (Fin 31 → Bool), finsum (Set.indicator S_all (fun z => W_tilde (w_target eb.1 eb.2 - z))) :=
        Finset.sum_congr rfl (fun eb _ => by
          rw [finsum_eq_sum_of_fintype, show hSfin.toFinset = Finset.univ.filter (· ∈ S_all) by ext z; simp, Finset.sum_filter]
          exact Finset.sum_congr rfl (fun z _ => by by_cases hz : z ∈ S_all <;> simp [hz]))
    _ ≤ ∑ _ : Bool × (Fin 31 → Bool), M_bound := Finset.sum_le_sum (fun eb _ => hM (w_target eb.1 eb.2))
    _ = (2 : ℝ) ^ 32 * M_bound := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_bool, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul]; norm_num

end

/-- For q ≥ 1, Q ≥ 1, and any pair weight W0 on [0, q)² whose cyclic pair sum at every r < q is
bounded by U_cyc ≥ 0, the periodic lift of W0 to [0, Q)² has cyclic pair sum at every v < Q bounded
by (Q / q + 2) * U_cyc. -/
theorem periodic_pairWeight_upper :
    ∀ (q : ℕ), 1 ≤ q → ∀ (Q : ℕ), 1 ≤ Q → ∀ (W0 : Prod ℕ ℕ → ℕ), ∀ (U_cyc : ℝ), (0 : ℝ) ≤ U_cyc →
      (∀ (r : ℕ), r < q → ((Finset.sum (Finset.filter (fun (ab : Prod ℕ ℕ) =>
      Prod.fst ab + Prod.snd ab = r ∨ Prod.fst ab + Prod.snd ab =
      r + q) (Finset.product (Finset.range q) (Finset.range q))) W0 : ℕ) : ℝ) ≤ U_cyc) →
      ∀ (v : ℕ), v < Q → ((Finset.sum (Finset.filter (fun (xye : Prod (Prod ℕ ℕ) (Fin 2)) =>
      Prod.fst (Prod.fst xye) + Prod.snd (Prod.fst xye) =
      v + Fin.val (Prod.snd xye) * Q) (Finset.product (Finset.product (Finset.range Q) (Finset.range Q))
      (Finset.univ : Finset (Fin 2)))) (fun (xye : Prod (Prod ℕ ℕ) (Fin 2)) =>
      W0 (Prod.mk (Prod.fst (Prod.fst xye) % q) (Prod.snd (Prod.fst xye) % q))) : ℕ) : ℝ) ≤
      ((Q / q + 2 : ℕ) : ℝ) * U_cyc := by
  intro q hq Q hQ W0 U_cyc hU_nn hW0 v hv
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
  -- Express cyclic pair sum at r < m + 1 as a full ZMod (m + 1) sum.
  have hcyc : ∀ r < m + 1, Finset.univ.sum (fun u : ZMod (m + 1) => W0 (u.val, ((r : ZMod (m + 1)) - u).val)) =
      ((Finset.range (m + 1) ×ˢ Finset.range (m + 1)).filter fun ab => ab.1 + ab.2 = r ∨ ab.1 + ab.2 = r + (m + 1)).sum W0 := by
    intro r hr
    refine Finset.sum_nbij' (fun u : ZMod (m + 1) => (u.val, ((r : ZMod (m + 1)) - u).val)) (fun ab => (ab.1 : ZMod (m + 1))) ?_ (fun _ _ => Finset.mem_univ _) (fun u _ => ZMod.natCast_zmod_val u) ?_ (fun _ _ => rfl)
    · intro u _; have hu := ZMod.val_lt u; have hv' := ZMod.val_lt ((r : ZMod (m + 1)) - u)
      have hc : ((u.val + ((r : ZMod (m + 1)) - u).val : ℕ) : ZMod (m + 1)) = r := by rw [Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]; ring
      have hm : (u.val + ((r : ZMod (m + 1)) - u).val) % (m + 1) = r := by have := congrArg ZMod.val hc; rwa [ZMod.val_natCast, ZMod.val_natCast_of_lt hr] at this
      have hd := Nat.div_add_mod (u.val + ((r : ZMod (m + 1)) - u).val) (m + 1)
      have hq' := Nat.div_lt_of_lt_mul (by omega : u.val + ((r : ZMod (m + 1)) - u).val < (m + 1) * 2)
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr hu, Finset.mem_range.mpr hv'⟩, ?_⟩
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.lt_succ_iff.mp hq') with h0 | h1
      · left; rw [h0, mul_zero, zero_add, hm] at hd; exact hd.symm
      · right; rw [h1, mul_one, hm] at hd; omega
    · intro ab hab; have hm := Finset.mem_filter.mp hab
      have h1 := Finset.mem_range.mp (Finset.mem_product.mp hm.1).1; have h2 := Finset.mem_range.mp (Finset.mem_product.mp hm.1).2
      have hcb : (ab.2 : ZMod (m + 1)) = (r : ZMod (m + 1)) - ab.1 := by
        rcases hm.2 with hs | hs
        · exact eq_sub_of_add_eq' (by simpa [Nat.cast_add] using congrArg (Nat.cast (R := ZMod (m + 1))) hs)
        · exact eq_sub_of_add_eq' (by simpa [Nat.cast_add, ZMod.natCast_self] using congrArg (Nat.cast (R := ZMod (m + 1))) hs)
      exact Prod.ext (ZMod.val_natCast_of_lt h1) (by rw [← hcb, ZMod.val_natCast_of_lt h2])
  -- Split into carry-0 (e = 0) and carry-1 (e = 1) and reindex each to a Finset.Ico interval.
  set All := ((Finset.range Q ×ˢ Finset.range Q) ×ˢ (Finset.univ : Finset (Fin 2))).filter fun xye => xye.1.1 + xye.1.2 = v + xye.2.val * Q
  set S0 := All.filter fun xye => xye.2 = 0
  set S1 := All.filter fun xye => xye.2 = 1
  have hsplit : All.sum (fun xye => W0 (xye.1.1 % (m + 1), xye.1.2 % (m + 1))) =
      S0.sum (fun xye => W0 (xye.1.1 % (m + 1), xye.1.2 % (m + 1))) + S1.sum (fun xye => W0 (xye.1.1 % (m + 1), xye.1.2 % (m + 1))) := by
    have hu : All = S0 ∪ S1 := by ext ⟨⟨x, y⟩, e⟩; simp only [S0, S1, Finset.mem_union, Finset.mem_filter]; fin_cases e <;> simp
    rw [hu, Finset.sum_union (Finset.disjoint_left.mpr fun xye h0 h1 => absurd ((Finset.mem_filter.mp h0).2.symm.trans (Finset.mem_filter.mp h1).2) (by decide))]
  let g (s : ℕ) (u : ZMod (m + 1)) : ℕ := W0 (u.val, (((s % (m + 1) : ℕ) : ZMod (m + 1)) - u).val)
  have hmod_pair : ∀ x y s, x + y = s → W0 (x % (m + 1), y % (m + 1)) = g s (x : ZMod (m + 1)) := fun x y s h => by
    dsimp only [g]; rw [ZMod.val_natCast]; congr 2
    rw [← show (y : ZMod (m + 1)) = ((s % (m + 1) : ℕ) : ZMod (m + 1)) - x by rw [ZMod.natCast_mod, ← h, Nat.cast_add]; ring, ZMod.val_natCast]
  have hS0 : S0.sum (fun xye => W0 (xye.1.1 % (m + 1), xye.1.2 % (m + 1))) = (Finset.Ico 0 (0 + (v + 1))).sum fun x => g v (x : ZMod (m + 1)) := by
    refine Finset.sum_nbij' (fun xye => xye.1.1) (fun x => ((x, v - x), (0 : Fin 2))) ?_ ?_ ?_ (fun _ _ => rfl) ?_
    · intro xye h; have hm := Finset.mem_filter.mp h; have ha := (Finset.mem_filter.mp hm.1).2; rw [hm.2] at ha; simp at ha; exact Finset.mem_Ico.mpr ⟨Nat.zero_le _, by omega⟩
    · intro x hx; have := (Finset.mem_Ico.mp hx).2; exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by dsimp only; omega), Finset.mem_range.mpr (by dsimp only; omega)⟩, Finset.mem_univ _⟩, by dsimp only; simp; omega⟩, rfl⟩
    · intro xye h; have hm := Finset.mem_filter.mp h; have ha := (Finset.mem_filter.mp hm.1).2; rw [hm.2] at ha; simp at ha; exact Prod.ext (Prod.ext rfl (by dsimp only; omega)) hm.2.symm
    · intro xye h; have hm := Finset.mem_filter.mp h; have ha := (Finset.mem_filter.mp hm.1).2; rw [hm.2] at ha; simp at ha; exact hmod_pair _ _ v ha
  have hS1 : S1.sum (fun xye => W0 (xye.1.1 % (m + 1), xye.1.2 % (m + 1))) = (Finset.Ico (v + 1) ((v + 1) + (Q - (v + 1)))).sum fun x => g (v + Q) (x : ZMod (m + 1)) := by
    refine Finset.sum_nbij' (fun xye => xye.1.1) (fun x => ((x, v + Q - x), (1 : Fin 2))) ?_ ?_ ?_ (fun _ _ => rfl) ?_
    · intro xye h; have hm := Finset.mem_filter.mp h; have ha := Finset.mem_filter.mp hm.1; have hxy := Finset.mem_product.mp (Finset.mem_product.mp ha.1).1
      have := Finset.mem_range.mp hxy.1; have := Finset.mem_range.mp hxy.2; have hs := ha.2; rw [hm.2] at hs; simp at hs; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    · intro x hx; rcases Finset.mem_Ico.mp hx with ⟨_, _⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by dsimp only; omega), Finset.mem_range.mpr (by dsimp only; omega)⟩, Finset.mem_univ _⟩, by dsimp only; simp; omega⟩, rfl⟩
    · intro xye h; have hm := Finset.mem_filter.mp h; have ha := (Finset.mem_filter.mp hm.1).2; rw [hm.2] at ha; simp at ha; exact Prod.ext (Prod.ext rfl (by dsimp only; omega)) hm.2.symm
    · intro xye h; have hm := Finset.mem_filter.mp h; have ha := (Finset.mem_filter.mp hm.1).2; rw [hm.2] at ha; simp at ha; exact hmod_pair _ _ (v + Q) ha
  have hg_le : ∀ s, ((Finset.univ.sum (g s) : ℕ) : ℝ) ≤ U_cyc := fun s => by
    rw [hcyc (s % (m + 1)) (Nat.mod_lt s (Nat.succ_pos m))]; exact hW0 _ (Nat.mod_lt s (Nat.succ_pos m))
  have hdiv : (v + 1) / (m + 1) + (Q - (v + 1)) / (m + 1) ≤ Q / (m + 1) := by
    have hs : (v + 1) + (Q - (v + 1)) = Q := by omega
    have h1 := Nat.mul_div_le (v + 1) (m + 1); have h2 := Nat.mul_div_le (Q - (v + 1)) (m + 1)
    exact (Nat.le_div_iff_mul_le (Nat.succ_pos m)).mpr (by nlinarith)
  have hR0 : (((Finset.Ico 0 (0 + (v + 1))).sum fun x => g v (x : ZMod (m + 1)) : ℕ) : ℝ) ≤ (((v + 1) / (m + 1) + 1 : ℕ) : ℝ) * U_cyc :=
    le_trans (by exact_mod_cast (zmod_Ico_periodic_bounds m 0 (v + 1) (g v)).2) (mul_le_mul_of_nonneg_left (hg_le v) (Nat.cast_nonneg _))
  have hR1 : (((Finset.Ico (v + 1) ((v + 1) + (Q - (v + 1)))).sum fun x => g (v + Q) (x : ZMod (m + 1)) : ℕ) : ℝ) ≤ (((Q - (v + 1)) / (m + 1) + 1 : ℕ) : ℝ) * U_cyc :=
    le_trans (by exact_mod_cast (zmod_Ico_periodic_bounds m (v + 1) (Q - (v + 1)) (g (v + Q))).2) (mul_le_mul_of_nonneg_left (hg_le (v + Q)) (Nat.cast_nonneg _))
  have hcf : (((v + 1) / (m + 1) + 1 : ℕ) : ℝ) + (((Q - (v + 1)) / (m + 1) + 1 : ℕ) : ℝ) ≤ ((Q / (m + 1) + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : _ ≤ Q / (m + 1) + 2)
  change ((All.sum fun xye => W0 (xye.1.1 % (m + 1), xye.1.2 % (m + 1)) : ℕ) : ℝ) ≤ _
  rw [hsplit, hS0, hS1, Nat.cast_add]
  nlinarith [mul_le_mul_of_nonneg_right hcf hU_nn]

end Erdos66

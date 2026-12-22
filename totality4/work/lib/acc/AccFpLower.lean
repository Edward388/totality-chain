/-
  lib/acc/AccFpLower.lean — T46 shared library, P vs NP cell 5' (round 262, route (ii) for a general prime p):
  **Smolensky's lower bound for parity modulo any odd prime p = k + 1 = 2h − 1**: if an AF formula f whose MOD gates
  all have modulus p, with OR/AND fan-in ≤ K and depth h', computes the parity of 2m bits, then for every t ≥ 1 with
  16((t·k)^h' + 1)² ≤ 3m + 1,  p^t ≤ 4 · szA f  (smol_lowerFp). The ±1 parity is exactly 1 − 2·[parity] (par_exact),
  so on the inputs where the approximation of AccFpRS.rs_fp is right, 1 − 2·(approximation) agrees with the ±1 parity
  modulo p and AccSmolCountP.smol_countP bounds them (parP_bound); the binomial arithmetic of AccF3Lower is reused as
  lower_of_bound.
    par_exact, parP_bound, lower_of_bound, smol_lowerFp
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccFpRS
import lib.acc.AccFpGates
import lib.acc.AccSmolCountP
import lib.acc.AccF3Lower

namespace LibAccFpLower
open Found.Pnp815 LibAccModOrQ LibAccYBasis LibAccYDeg LibAccYSplit LibAccYCoef LibAccSmolCount LibAccF3Deg LibAccF3Par
  LibAccF3Lower LibAccBinom LibAccEwAF2 LibAccEwAF3 LibAccSmallBias LibAccRSCount LibAccEwSplit LibAccFpDeg LibAccFpAp
  LibAccFpRS LibAccSmolCountP LibAccFpGates

/-- **The ±1 parity is exactly 1 − 2·[parity].** -/
theorem par_exact : ∀ y : List Bool, parL y = 1 + -2 * i3 (parX y)
  | [] => rfl
  | b :: u => by
    show yv b * parL u = 1 + -2 * i3 (xor b (parX u))
    rw [par_exact u]
    cases b <;> cases parX u <;> rfl

/-- **The Smolensky inequality for parity modulo an odd prime.** -/
theorem parP_bound (k : Nat) (hk : 1 ≤ k) (hq : LibZp.Prime1 k) (hO : Int) (hh : ((k + 1 : Nat) : Int) = 2 * hO - 1)
    (ell K t c : Nat) (ht : 1 ≤ t) (hc : ell + 1 ≤ c + c) (f : AF) (hm : ModPp (k + 1) f) (hK : FanK K f)
    (hf : ∀ y : List Bool, y.length = ell → evA (asgB y) f = parX y) :
    ∃ E, (k + 1) ^ t * E ≤ 2 ^ ell * szA f ∧ 2 ^ ell ≤ E + nm ell (c + (t * k) ^ dpA f) := by
  obtain ⟨τ, _, hdeg, herr⟩ := rs_fp k hk hq hO hh ell K t ht f hm hK
  refine ⟨errCntp (k + 1) ell f τ, herr, ?_⟩
  generalize hD : (t * k) ^ dpA f = D at hdeg
  have h1 : DegTp ((k + 1 : Nat) : Int) ell D (fun y => 1 + -2 * i3 (apAp (k + 1) τ f y)) :=
    degTp_add (degTp_eqd (Nat.zero_add D) (degTp_mono (degTp_const _ ell 1) D))
      (degTp_eqd (Nat.zero_add D) (degTp_mul (degTp_const _ ell (-2)) hdeg))
  obtain ⟨P, dP, cP⟩ := h1
  let good : List Bool → Bool := fun y => !(xor (apAp (k + 1) τ f y) (evA (asgB y) f))
  have hS := ndB_filter good _ (ndB_cube ell)
  have hl : ∀ x, x ∈ filterB good (cube ell) → x.length = ell := fun x hx =>
    allLen_mem ell _ x (LibAccEwAvg.all_cube ell) (mem_filterB good _ x hx).2
  have hcg : ∀ x, x ∈ filterB good (cube ell) → CongM ((k + 1 : Nat) : Int) (evL ell P x) (parL x) := fun x hx => by
    have hg := (mem_filterB good _ x hx).1
    have hx := hl x hx
    have e : apAp (k + 1) τ f x = parX x := (xor_false hg).trans (hf x hx)
    refine cm_trans (cP x hx) ?_
    show CongM _ (1 + -2 * i3 (apAp (k + 1) τ f x)) (parL x)
    rw [e, par_exact]; exact cm_refl _ _
  have hcnt := smol_countP k hk hO hh ell c c (D + 1) (c + D) hc (Nat.le_add_right c D)
    (Nat.le_of_eq (by lib_nat)) P dP _ hS hl hcg
  have hlen := len_filterB good (cube ell)
  rw [LibAccEwAvg.len_cube] at hlen
  have e2 : sumS (fun y => ib (!(good y))) (cube ell) = errCntp (k + 1) ell f τ :=
    LibAccFqRounds.sumS_congr (fun y => by show ib (!(!(xor _ _))) = ib (xor _ _); rw [Bool.not_not]) _
  rw [e2] at hlen
  rw [← hlen]
  refine Nat.le_trans (Nat.le_of_eq (Nat.add_comm _ _)) (Nat.add_le_add_left hcnt _)

theorem lower_of_bound (m D Q S E : Nat)
    (h1 : Q * E ≤ 2 ^ (m + m) * S) (h2 : 2 ^ (m + m) ≤ E + nm (m + m) (m + 1 + D))
    (hD : 16 * ((D + 1) * (D + 1)) ≤ 3 * m + 1) : Q ≤ 4 * S := by
  have htail := nm_tail m D
  have hsym := nm_sym (m + m) m (m + 1) (by lib_nat)
  have hsucc := nm_succ (m + m) m
  have hcen := central m
  have hpos : 0 < 2 ^ (m + m) := Nat.lt_of_lt_of_le Nat.zero_lt_one (LibAccEwParam.one_le_pow 2 (Nat.le_succ 1) (m + m))
  generalize ch (m + m) m = X at htail hsucc hcen
  generalize 2 ^ (m + m) = N at h1 h2 hsym hcen hpos
  generalize nm (m + m) (m + 1 + D) = T at h2 htail
  generalize nm (m + m) m = A at hsym hsucc
  rw [hsucc] at htail hsym
  -- 4(D+1)X ≤ N
  have hq : (4 * (D + 1) * X) * (4 * (D + 1) * X) ≤ N * N := by
    have e : (4 * (D + 1) * X) * (4 * (D + 1) * X) = 16 * ((D + 1) * (D + 1)) * (X * X) := by lib_nat
    rw [e]
    refine Nat.le_trans (Nat.mul_le_mul_right _ hD) (Nat.le_trans (Nat.le_of_eq ?_) hcen)
    lib_nat
  have hX := sq_le hq
  -- N ≤ 4E
  have hN : N ≤ 4 * E := by
    have s1 : 4 * N ≤ 4 * E + 4 * T := by
      have := Nat.mul_le_mul_left 4 h2
      exact Nat.le_trans this (Nat.le_of_eq (by lib_nat))
    have s2 : 4 * T ≤ 4 * (A + X) + 4 * (D * X) := by
      have := Nat.mul_le_mul_left 4 htail
      exact Nat.le_trans this (Nat.le_of_eq (by lib_nat))
    have s4 : 4 * (A + X) + 4 * (D * X) ≤ 2 * N + 4 * (D + 1) * X := by
      have e : 4 * (A + X) + 4 * (D * X) = 2 * (A + (A + X)) + (2 * X + 4 * (D * X)) := by lib_nat
      rw [e, hsym]
      refine Nat.add_le_add_left ?_ _
      have e2 : 4 * (D + 1) * X = (2 * X + 4 * (D * X)) + 2 * X := by lib_nat
      rw [e2]; exact Nat.le_add_right _ _
    have s5 : N + 3 * N ≤ 4 * E + 3 * N := by
      have t1 : 4 * N ≤ 4 * E + (2 * N + 4 * (D + 1) * X) := Nat.le_trans s1 (Nat.add_le_add_left (Nat.le_trans s2 s4) _)
      have t2 : 4 * E + (2 * N + 4 * (D + 1) * X) ≤ 4 * E + 3 * N := by
        refine Nat.add_le_add_left ?_ _
        refine Nat.le_trans (Nat.add_le_add_left hX _) (Nat.le_of_eq ?_)
        lib_nat
      refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.le_trans t1 t2)
      lib_nat
    exact le_of_add_r s5
  have hfin : Q * N ≤ (4 * S) * N := by
    refine Nat.le_trans (Nat.mul_le_mul_left _ hN) ?_
    have e : Q * (4 * E) = 4 * (Q * E) := by lib_nat
    rw [e]
    refine Nat.le_trans (Nat.mul_le_mul_left 4 h1) (Nat.le_of_eq ?_)
    lib_nat
  exact Nat.le_of_mul_le_mul_right hfin hpos

/-- **Smolensky: parity needs size ≥ p^t / 4 for formulas with MOD p gates (p odd prime).** -/
theorem smol_lowerFp (k : Nat) (hk : 1 ≤ k) (hq : LibZp.Prime1 k) (hO : Int) (hh : ((k + 1 : Nat) : Int) = 2 * hO - 1)
    (m K t : Nat) (ht : 1 ≤ t) (f : AF) (hm : ModPp (k + 1) f) (hK : FanK K f)
    (hf : ∀ y : List Bool, y.length = m + m → evA (asgB y) f = parX y)
    (hD : 16 * (((t * k) ^ dpA f + 1) * ((t * k) ^ dpA f + 1)) ≤ 3 * m + 1) :
    (k + 1) ^ t ≤ 4 * szA f := by
  have hc : m + m + 1 ≤ (m + 1) + (m + 1) := Nat.le_of_lt (by
    show m + m + 1 < m + 1 + (m + 1)
    have e : m + 1 + (m + 1) = m + m + 1 + 1 := by lib_nat
    rw [e]; exact Nat.lt_succ_self _)
  obtain ⟨E, h1, h2⟩ := parP_bound k hk hq hO hh (m + m) K t (m + 1) ht hc f hm hK hf
  exact lower_of_bound m _ _ _ E h1 h2 hD

end LibAccFpLower

#print axioms LibAccFpLower.par_exact
#print axioms LibAccFpLower.parP_bound
#print axioms LibAccFpLower.lower_of_bound
#print axioms LibAccFpLower.smol_lowerFp

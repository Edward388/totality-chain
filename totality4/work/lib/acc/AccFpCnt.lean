/-
  lib/acc/AccFpCnt.lean — T46 shared library, P vs NP cell 5' (round 255, route (ii) for a general prime p): degree
  and error count of the approximation apAp (lib/acc/AccFpAp), the p-analogue of AccF3Cnt. For a prime p = k + 1 =
  2h − 1: i3 ∘ apAp p τ f has degree ≤ dgp k t f modulo p when |τ| = t (deg_app), where dgp counts 1 per variable,
  d·k·t per OR/AND and d·k per MOD p gate, and dgp k t f ≤ (t·k)^depth (dgp_pow). For any modulus P > 0, every input y
  and fan-in ≤ K, over the seed list tupL P K t:  P^t · #{τ : badAp P τ y f} ≤ gcA f · P^(K·t)  (bad_cntp).
    degTp_notB, degTp_varB, alldegTp_not, alldegTp_up, dgp, dgLp, deg_app, deg_apLp, dgp_pow, dgLp_pow, gate_cntp,
    bad_cntp, badL_cntp
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccFpAp
import lib.acc.AccF3Cnt

namespace LibAccFpCnt
open Found.Pnp815 LibAccF3Deg LibAccF3Gate LibAccF3Cnt LibAccEwOrT LibAccEwDegOps LibAccEwAF1 LibAccEwAF2 LibAccEwAF3
  LibAccEwAF4 LibAccSmallBias LibAccUnionL LibAccRSCount LibAccListed LibAccFpDeg LibAccFpGates LibAccFpOr LibAccFpAp
  LibAccMod9

theorem degTp_notB {p : Int} {ell d : Nat} {g : List Bool → Bool} (h : DegTp p ell d (fun y => i3 (g y))) :
    DegTp p ell d (fun y => i3 (!(g y))) := by
  have hn := degTp_eqd (Nat.zero_add d) (degTp_mul (degTp_const p ell (-1)) h)
  have hc := degTp_eqd (Nat.zero_add d) (degTp_mono (degTp_const p ell 1) d)
  exact degTp_ext (fun y _ => by rw [notB_i3]; exact cm_refl _ _) (degTp_add hc hn)

theorem degTp_varB (hO : Int) (ell i : Nat) : DegTp (2 * hO - 1) ell 1 (fun y => i3 (projB i y)) :=
  match Nat.decLt i ell with
  | isTrue h => degTp_var hO ell i h
  | isFalse h => degTp_ext (fun y hy => by
      rw [projB_ge i y (by rw [hy]; exact Nat.ge_of_not_lt h)]; exact cm_refl _ 0)
      (degTp_eqd (Nat.zero_add 1) (degTp_mono (degTp_const _ ell 0) 1))

theorem alldegTp_not (p : Int) (ell d : Nat) : ∀ gs, AllDegTp p ell d gs → AllDegTp p ell d (notL3 gs)
  | [], _ => trivial
  | _ :: gs, h => ⟨degTp_notB h.1, alldegTp_not p ell d gs h.2⟩

theorem alldegTp_up (p : Int) (ell d e : Nat) (hde : d ≤ e) : ∀ gs, AllDegTp p ell d gs → AllDegTp p ell e gs
  | [], _ => trivial
  | _ :: gs, h => by
    obtain ⟨n, hn⟩ := Nat.le.dest hde
    exact ⟨hn ▸ degTp_mono h.1 n, alldegTp_up p ell d e hde gs h.2⟩

mutual
def dgp (k t : Nat) : AF → Nat
  | .var _ => 1
  | .neg f => dgp k t f
  | .andG l => (dgLp k t l * k) * t
  | .orG l => (dgLp k t l * k) * t
  | .modG _ l => dgLp k t l * k
def dgLp (k t : Nat) : AFL → Nat
  | .nil => 0
  | .cons f l => Nat.max (dgp k t f) (dgLp k t l)
end

mutual
/-- **Degree of the approximation modulo p.** -/
theorem deg_app (k : Nat) (hk : 1 ≤ k) (hq : LibZp.Prime1 k) (hO : Int) (hh : ((k + 1 : Nat) : Int) = 2 * hO - 1)
    (ell t : Nat) (τ : List (List Nat)) (ht : τ.length = t) : ∀ f : AF,
    DegTp ((k + 1 : Nat) : Int) ell (dgp k t f) (fun y => i3 (apAp (k + 1) τ f y))
  | .var i => by rw [hh]; exact degTp_varB hO ell i
  | .neg f => degTp_notB (deg_app k hk hq hO hh ell t τ ht f)
  | .andG l => by
    have h := degTp_orp k hk hq ell (dgLp k t l) _ (alldegTp_not _ ell _ _ (deg_apLp k hk hq hO hh ell t τ ht l)) τ
    rw [ht] at h
    exact degTp_notB (degTp_ext (fun y _ => by rw [vals_not3]; exact cm_refl _ _) h)
  | .orG l => by
    have h := degTp_orp k hk hq ell (dgLp k t l) _ (deg_apLp k hk hq hO hh ell t τ ht l) τ
    rw [ht] at h
    exact h
  | .modG _ l => degTp_modp k hk hq ell _ _ (deg_apLp k hk hq hO hh ell t τ ht l)
theorem deg_apLp (k : Nat) (hk : 1 ≤ k) (hq : LibZp.Prime1 k) (hO : Int) (hh : ((k + 1 : Nat) : Int) = 2 * hO - 1)
    (ell t : Nat) (τ : List (List Nat)) (ht : τ.length = t) : ∀ l : AFL,
    AllDegTp ((k + 1 : Nat) : Int) ell (dgLp k t l) (apLp (k + 1) τ l)
  | .nil => trivial
  | .cons f l => ⟨show DegTp _ ell (Nat.max (dgp k t f) (dgLp k t l)) (fun y => i3 (apAp (k + 1) τ f y)) from by
      obtain ⟨n, hn⟩ := Nat.le.dest (max_l (dgp k t f) (dgLp k t l))
      exact hn ▸ degTp_mono (deg_app k hk hq hO hh ell t τ ht f) n,
    alldegTp_up _ ell _ _ (max_r _ _) _ (deg_apLp k hk hq hO hh ell t τ ht l)⟩
end

mutual
/-- **dgp k t f ≤ (t·k)^depth.** -/
theorem dgp_pow (k t : Nat) (hk : 1 ≤ k) (ht : 1 ≤ t) : ∀ f : AF, dgp k t f ≤ (t * k) ^ dpA f
  | .var _ => Nat.le_refl 1
  | .neg f => dgp_pow k t hk ht f
  | .andG l => by
    show (dgLp k t l * k) * t ≤ (t * k) ^ (dpL l) * (t * k)
    have e : (dgLp k t l * k) * t = dgLp k t l * (t * k) := by generalize dgLp k t l = a; lib_nat
    rw [e]; exact Nat.mul_le_mul_right _ (dgLp_pow k t hk ht l)
  | .orG l => by
    show (dgLp k t l * k) * t ≤ (t * k) ^ (dpL l) * (t * k)
    have e : (dgLp k t l * k) * t = dgLp k t l * (t * k) := by generalize dgLp k t l = a; lib_nat
    rw [e]; exact Nat.mul_le_mul_right _ (dgLp_pow k t hk ht l)
  | .modG _ l => by
    show dgLp k t l * k ≤ (t * k) ^ (dpL l) * (t * k)
    refine Nat.mul_le_mul (dgLp_pow k t hk ht l) ?_
    exact Nat.le_trans (Nat.le_of_eq (Nat.one_mul k).symm) (Nat.mul_le_mul_right k ht)
theorem dgLp_pow (k t : Nat) (hk : 1 ≤ k) (ht : 1 ≤ t) : ∀ l : AFL, dgLp k t l ≤ (t * k) ^ dpL l
  | .nil => Nat.zero_le _
  | .cons f l =>
    have hT : 1 ≤ t * k := Nat.le_trans (by decide : 1 ≤ 1 * 1) (Nat.mul_le_mul ht hk)
    max_le _ _ _
      (Nat.le_trans (dgp_pow k t hk ht f) (LibAccEwParam.pow_le_exp hT (max_l _ _)))
      (Nat.le_trans (dgLp_pow k t hk ht l) (LibAccEwParam.pow_le_exp hT (max_r _ _)))
end

/-- **One gate.** -/
theorem gate_cntp (P : Nat) (hP : 0 < P) (K t : Nat) (v : List Bool) (hv : v.length ≤ K) :
    P ^ t * sumS (fun τ => ib (gfailp P τ v)) (LibAccListed.tupL P K t) ≤ P ^ (K * t) := by
  cases ho : LibAccEwParity.orL v with
  | false =>
    have e : sumS (fun τ => ib (gfailp P τ v)) (LibAccListed.tupL P K t) = 0 := by
      show sumS (fun τ => ib (LibAccEwParity.orL v && !(orRp P τ v))) _ = 0
      rw [ho]; exact sumS_zero _
    rw [e, Nat.mul_zero]; exact Nat.zero_le _
  | true =>
    have e : sumS (fun τ => ib (gfailp P τ v)) (LibAccListed.tupL P K t) =
        sumL (fun τ => ib (!(orRp P τ v))) (LibAccListed.tupL P K t) := by
      rw [sumL_sumS]
      show sumS (fun τ => ib (LibAccEwParity.orL v && !(orRp P τ v))) _ = _
      rw [ho]; rfl
    rw [e]; exact Nat.le_of_eq (or_badp P hP v ho K t hv)

mutual
/-- **Union bound over the gates.** -/
theorem bad_cntp (P : Nat) (hP : 0 < P) (K t : Nat) (y : List Bool) : ∀ f : AF, FanK K f →
    P ^ t * sumS (fun τ => ib (badAp P τ y f)) (LibAccListed.tupL P K t) ≤ gcA f * P ^ (K * t)
  | .var _, _ => by
    show P ^ t * sumS (fun _ => (0 : Nat)) (LibAccListed.tupL P K t) ≤ 0 * _
    rw [sumS_zero, Nat.mul_zero]; exact Nat.zero_le _
  | .neg f, hK => bad_cntp P hP K t y f hK
  | .andG l, ⟨hl, hK⟩ => combP _ _ _ _ _ (badL_cntp P hP K t y l hK)
      (gate_cntp P hP K t _ (by rw [len_neg, len_vals]; exact hl)) _ (sumS_le_add _ _ _ (fun τ => ib_or _ _) _)
  | .orG l, ⟨hl, hK⟩ => combP _ _ _ _ _ (badL_cntp P hP K t y l hK)
      (gate_cntp P hP K t _ (by rw [len_vals]; exact hl)) _ (sumS_le_add _ _ _ (fun τ => ib_or _ _) _)
  | .modG _ l, hK => badL_cntp P hP K t y l hK
theorem badL_cntp (P : Nat) (hP : 0 < P) (K t : Nat) (y : List Bool) : ∀ l : AFL, FanKL K l →
    P ^ t * sumS (fun τ => ib (badLp P τ y l)) (LibAccListed.tupL P K t) ≤ gcL l * P ^ (K * t)
  | .nil, _ => by
    show P ^ t * sumS (fun _ => (0 : Nat)) (LibAccListed.tupL P K t) ≤ 0 * _
    rw [sumS_zero, Nat.mul_zero]; exact Nat.zero_le _
  | .cons f l, ⟨hf, hl⟩ => comb2P _ _ _ _ _ _ (bad_cntp P hP K t y f hf) (badL_cntp P hP K t y l hl) _
      (sumS_le_add _ _ _ (fun τ => ib_or _ _) _)
end

end LibAccFpCnt

#print axioms LibAccFpCnt.degTp_notB
#print axioms LibAccFpCnt.degTp_varB
#print axioms LibAccFpCnt.alldegTp_not
#print axioms LibAccFpCnt.alldegTp_up
#print axioms LibAccFpCnt.deg_app
#print axioms LibAccFpCnt.deg_apLp
#print axioms LibAccFpCnt.dgp_pow
#print axioms LibAccFpCnt.dgLp_pow
#print axioms LibAccFpCnt.gate_cntp
#print axioms LibAccFpCnt.bad_cntp
#print axioms LibAccFpCnt.badL_cntp

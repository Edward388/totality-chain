/-
  lib/acc/AccF3Cnt.lean — T46 shared library, P vs NP cell 5' (round 234, route (ii): Razborov–Smolensky over F_3):
  degree and error count of the F_3 approximation apA3 (lib/acc/AccF3Ap).
  Degree: i3 ∘ apA3 τ f is a ±1-polynomial of degree ≤ dg3 t f modulo 3 on {0,1}^ell when |τ| = t (deg_ap3), where
  dg3 counts 1 per variable, (2d)·t per OR/AND and 2d per MOD 3 gate; dg3 t f ≤ (t + t)^depth for t ≥ 1 (dg3_pow).
  Error: for every input y and fan-in ≤ K, summing over the seed list tupL 3 K t,
      3^t · #{τ : badA3 τ y f} ≤ gcA f · 3^(K·t)          (bad_cnt3; union bound with or_bad3 per gate)
    notB_i3, degT_notB, projB_ge, degT_varB, notL3, vals_not3, alldegT_not, alldegT_up, dg3, dgL3, deg_ap3, deg_apL3,
    dg3_pow, dgL3_pow, sumL_sumS, ib_or, gate_cnt3, combP, comb2P, bad_cnt3, badL_cnt3
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccF3Ap
import lib.acc.AccEwAF4

namespace LibAccF3Cnt
open Found.Pnp815 LibAccModOrQ LibAccResid3 LibAccF3Deg LibAccF3Gate LibAccF3Bad LibAccF3Ap LibAccEwOrT LibAccEwDegOps
  LibAccEwAF1 LibAccEwAF2 LibAccEwAF3 LibAccEwAF4 LibAccSmallBias LibAccUnionL LibAccRSCount LibAccListed

theorem notB_i3 (b : Bool) : i3 (!b) = 1 + -1 * i3 b := by cases b <;> rfl

theorem degT_notB {ell d : Nat} {g : List Bool → Bool} (h : DegT ell d (fun y => i3 (g y))) :
    DegT ell d (fun y => i3 (!(g y))) := by
  have hn := degT_eqd (Nat.zero_add d) (degT_mul (degT_const ell (-1)) h)
  have hc := degT_eqd (Nat.zero_add d) (degT_mono (degT_const ell 1) d)
  exact degT_ext (fun y _ => by rw [notB_i3]; exact cong_refl _) (degT_add hc hn)

theorem projB_ge : ∀ (i : Nat) (y : List Bool), y.length ≤ i → projB i y = false
  | 0, [], _ => rfl
  | _ + 1, [], _ => rfl
  | 0, _ :: _, h => absurd h (Nat.not_succ_le_zero _)
  | i + 1, _ :: y, h => projB_ge i y (Nat.le_of_succ_le_succ h)

theorem degT_varB (ell i : Nat) : DegT ell 1 (fun y => i3 (projB i y)) :=
  match Nat.decLt i ell with
  | isTrue h => degT_var ell i h
  | isFalse h => degT_ext (fun y hy => by
      rw [projB_ge i y (by rw [hy]; exact Nat.ge_of_not_lt h)]; exact cong_refl 0)
      (degT_eqd (Nat.zero_add 1) (degT_mono (degT_const ell 0) 1))

def notL3 : List (List Bool → Bool) → List (List Bool → Bool)
  | [] => []
  | g :: gs => (fun y => !(g y)) :: notL3 gs

theorem vals_not3 (y : List Bool) : ∀ gs : List (List Bool → Bool), vals (notL3 gs) y = negV (vals gs y)
  | [] => rfl
  | g :: gs => by
    show (!g y) :: vals (notL3 gs) y = (!g y) :: negV (vals gs y)
    rw [vals_not3 y gs]

theorem alldegT_not (ell d : Nat) : ∀ gs, AllDegT ell d gs → AllDegT ell d (notL3 gs)
  | [], _ => trivial
  | _ :: gs, h => ⟨degT_notB h.1, alldegT_not ell d gs h.2⟩

theorem alldegT_up (ell d e : Nat) (hde : d ≤ e) : ∀ gs, AllDegT ell d gs → AllDegT ell e gs
  | [], _ => trivial
  | _ :: gs, h => by
    obtain ⟨n, hn⟩ := Nat.le.dest hde
    exact ⟨hn ▸ degT_mono h.1 n, alldegT_up ell d e hde gs h.2⟩

mutual
def dg3 (t : Nat) : AF → Nat
  | .var _ => 1
  | .neg f => dg3 t f
  | .andG l => (dgL3 t l + dgL3 t l) * t
  | .orG l => (dgL3 t l + dgL3 t l) * t
  | .modG _ l => dgL3 t l + dgL3 t l
def dgL3 (t : Nat) : AFL → Nat
  | .nil => 0
  | .cons f l => Nat.max (dg3 t f) (dgL3 t l)
end

mutual
/-- **Degree of the F_3 approximation.** -/
theorem deg_ap3 (ell t : Nat) (τ : List (List Nat)) (ht : τ.length = t) : ∀ f : AF,
    DegT ell (dg3 t f) (fun y => i3 (apA3 τ f y))
  | .var i => degT_varB ell i
  | .neg f => degT_notB (deg_ap3 ell t τ ht f)
  | .andG l => by
    have h := degT_orR ell (dgL3 t l) _ (alldegT_not ell _ _ (deg_apL3 ell t τ ht l)) τ
    rw [ht] at h
    exact degT_notB (degT_ext (fun y _ => by rw [vals_not3]; exact cong_refl _) h)
  | .orG l => by
    have h := degT_orR ell (dgL3 t l) _ (deg_apL3 ell t τ ht l) τ
    rw [ht] at h
    exact h
  | .modG _ l => degT_mod3 ell _ _ (deg_apL3 ell t τ ht l)
theorem deg_apL3 (ell t : Nat) (τ : List (List Nat)) (ht : τ.length = t) : ∀ l : AFL,
    AllDegT ell (dgL3 t l) (apL3 τ l)
  | .nil => trivial
  | .cons f l => ⟨show DegT ell (Nat.max (dg3 t f) (dgL3 t l)) (fun y => i3 (apA3 τ f y)) from by
      obtain ⟨n, hn⟩ := Nat.le.dest (max_l (dg3 t f) (dgL3 t l))
      exact hn ▸ degT_mono (deg_ap3 ell t τ ht f) n,
    alldegT_up ell _ _ (max_r _ _) _ (deg_apL3 ell t τ ht l)⟩
end

mutual
/-- **dg3 t f ≤ (t + t)^depth.** -/
theorem dg3_pow (t : Nat) (ht : 1 ≤ t) : ∀ f : AF, dg3 t f ≤ (t + t) ^ dpA f
  | .var _ => Nat.le_refl 1
  | .neg f => dg3_pow t ht f
  | .andG l => by
    show (dgL3 t l + dgL3 t l) * t ≤ (t + t) ^ (dpL l) * (t + t)
    have e : (dgL3 t l + dgL3 t l) * t = dgL3 t l * (t + t) := by generalize dgL3 t l = a; lib_nat
    rw [e]; exact Nat.mul_le_mul_right _ (dgL3_pow t ht l)
  | .orG l => by
    show (dgL3 t l + dgL3 t l) * t ≤ (t + t) ^ (dpL l) * (t + t)
    have e : (dgL3 t l + dgL3 t l) * t = dgL3 t l * (t + t) := by generalize dgL3 t l = a; lib_nat
    rw [e]; exact Nat.mul_le_mul_right _ (dgL3_pow t ht l)
  | .modG _ l => by
    show dgL3 t l + dgL3 t l ≤ (t + t) ^ (dpL l) * (t + t)
    have e : dgL3 t l + dgL3 t l = dgL3 t l * (1 + 1) := by generalize dgL3 t l = a; lib_nat
    rw [e]; exact Nat.mul_le_mul (dgL3_pow t ht l) (Nat.add_le_add ht ht)
theorem dgL3_pow (t : Nat) (ht : 1 ≤ t) : ∀ l : AFL, dgL3 t l ≤ (t + t) ^ dpL l
  | .nil => Nat.zero_le _
  | .cons f l => max_le _ _ _
      (Nat.le_trans (dg3_pow t ht f) (LibAccEwParam.pow_le_exp (Nat.le_trans ht (Nat.le_add_left t t)) (max_l _ _)))
      (Nat.le_trans (dgL3_pow t ht l) (LibAccEwParam.pow_le_exp (Nat.le_trans ht (Nat.le_add_left t t)) (max_r _ _)))
end

theorem sumL_sumS {X : Type} (P : X → Nat) : ∀ l : List X, sumL P l = sumS P l
  | [] => rfl
  | x :: l => by show P x + sumL P l = P x + sumS P l; rw [sumL_sumS P l]

theorem ib_or (a b : Bool) : ib (a || b) ≤ ib a + ib b := by cases a <;> cases b <;> decide

theorem sumS_zero {X : Type} : ∀ l : List X, sumS (fun _ => (0 : Nat)) l = 0
  | [] => rfl
  | _ :: l => by show 0 + _ = 0; rw [sumS_zero l]

/-- **One gate.** -/
theorem gate_cnt3 (K t : Nat) (v : List Bool) (hv : v.length ≤ K) :
    3 ^ t * sumS (fun τ => ib (gfail3 τ v)) (LibAccListed.tupL 3 K t) ≤ 3 ^ (K * t) := by
  cases ho : LibAccEwParity.orL v with
  | false =>
    have e : sumS (fun τ => ib (gfail3 τ v)) (LibAccListed.tupL 3 K t) = 0 := by
      show sumS (fun τ => ib (LibAccEwParity.orL v && !(orR3 τ v))) _ = 0
      rw [ho]; exact sumS_zero _
    rw [e, Nat.mul_zero]; exact Nat.zero_le _
  | true =>
    have e : sumS (fun τ => ib (gfail3 τ v)) (LibAccListed.tupL 3 K t) =
        sumL (fun τ => ib (!(orR3 τ v))) (LibAccListed.tupL 3 K t) := by
      rw [sumL_sumS]
      show sumS (fun τ => ib (LibAccEwParity.orL v && !(orR3 τ v))) _ = _
      rw [ho]; rfl
    rw [e]; exact Nat.le_of_eq (or_bad3 v ho K t hv)

theorem combP (P A B G N : Nat) (h1 : P * A ≤ G * N) (h2 : P * B ≤ N) (S : Nat) (hS : S ≤ A + B) :
    P * S ≤ (G + 1) * N := by
  refine Nat.le_trans (Nat.mul_le_mul_left _ hS) ?_
  have e : P * (A + B) = P * A + P * B := by lib_nat
  rw [e]
  refine Nat.le_trans (Nat.add_le_add h1 h2) (Nat.le_of_eq ?_)
  lib_nat

theorem comb2P (P A B GA GB N : Nat) (h1 : P * A ≤ GA * N) (h2 : P * B ≤ GB * N) (S : Nat) (hS : S ≤ A + B) :
    P * S ≤ (GA + GB) * N := by
  refine Nat.le_trans (Nat.mul_le_mul_left _ hS) ?_
  have e : P * (A + B) = P * A + P * B := by lib_nat
  rw [e]
  refine Nat.le_trans (Nat.add_le_add h1 h2) (Nat.le_of_eq ?_)
  lib_nat

mutual
/-- **Union bound over the gates.** -/
theorem bad_cnt3 (K t : Nat) (y : List Bool) : ∀ f : AF, FanK K f →
    3 ^ t * sumS (fun τ => ib (badA3 τ y f)) (LibAccListed.tupL 3 K t) ≤ gcA f * 3 ^ (K * t)
  | .var _, _ => by
    show 3 ^ t * sumS (fun _ => (0 : Nat)) (LibAccListed.tupL 3 K t) ≤ 0 * _
    rw [sumS_zero, Nat.mul_zero]; exact Nat.zero_le _
  | .neg f, hK => bad_cnt3 K t y f hK
  | .andG l, ⟨hl, hK⟩ => combP _ _ _ _ _ (badL_cnt3 K t y l hK)
      (gate_cnt3 K t _ (by rw [len_neg, len_vals]; exact hl)) _ (sumS_le_add _ _ _ (fun τ => ib_or _ _) _)
  | .orG l, ⟨hl, hK⟩ => combP _ _ _ _ _ (badL_cnt3 K t y l hK)
      (gate_cnt3 K t _ (by rw [len_vals]; exact hl)) _ (sumS_le_add _ _ _ (fun τ => ib_or _ _) _)
  | .modG _ l, hK => badL_cnt3 K t y l hK
theorem badL_cnt3 (K t : Nat) (y : List Bool) : ∀ l : AFL, FanKL K l →
    3 ^ t * sumS (fun τ => ib (badL3 τ y l)) (LibAccListed.tupL 3 K t) ≤ gcL l * 3 ^ (K * t)
  | .nil, _ => by
    show 3 ^ t * sumS (fun _ => (0 : Nat)) (LibAccListed.tupL 3 K t) ≤ 0 * _
    rw [sumS_zero, Nat.mul_zero]; exact Nat.zero_le _
  | .cons f l, ⟨hf, hl⟩ => comb2P _ _ _ _ _ _ (bad_cnt3 K t y f hf) (badL_cnt3 K t y l hl) _
      (sumS_le_add _ _ _ (fun τ => ib_or _ _) _)
end

end LibAccF3Cnt

#print axioms LibAccF3Cnt.notB_i3
#print axioms LibAccF3Cnt.degT_notB
#print axioms LibAccF3Cnt.projB_ge
#print axioms LibAccF3Cnt.degT_varB
#print axioms LibAccF3Cnt.vals_not3
#print axioms LibAccF3Cnt.alldegT_not
#print axioms LibAccF3Cnt.alldegT_up
#print axioms LibAccF3Cnt.deg_ap3
#print axioms LibAccF3Cnt.deg_apL3
#print axioms LibAccF3Cnt.dg3_pow
#print axioms LibAccF3Cnt.dgL3_pow
#print axioms LibAccF3Cnt.sumL_sumS
#print axioms LibAccF3Cnt.ib_or
#print axioms LibAccF3Cnt.sumS_zero
#print axioms LibAccF3Cnt.gate_cnt3
#print axioms LibAccF3Cnt.combP
#print axioms LibAccF3Cnt.comb2P
#print axioms LibAccF3Cnt.bad_cnt3
#print axioms LibAccF3Cnt.badL_cnt3

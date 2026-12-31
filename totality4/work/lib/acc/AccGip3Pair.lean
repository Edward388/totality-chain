/-
  lib/acc/AccGip3Pair.lean — T46 shared library, P vs NP cell 5' (round 1585, route F1 step 8c). The right side of
  lindseyM for a fixed mask d, bounded with no averaging over the mask: for psi with psi^2 <= 1,
    2 * sum_v sum_w psi(v) psi(w) mI(d, v, w)  <=  2 * 2^n * 2^n * fw(d)                                 (pair_le)
  where fw(d) = 2^(number of zeros of d) counts the u with d and u = 0. This is what the second Cauchy–Schwarz step of
  the three-player bound needs, since there psi depends on the pair (v, w). Also ipM_swap23 (GIP(z,u,v) = GIP(z,v,u)),
  andV_comm, mI_row (sum_w mI(d,v,w) = 2^n fw(d), by xorV_shift and mask_cnt) and mI_nn.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccCylRegroup
namespace LibAccGip3Pair
set_option autoImplicit false
open DetChain LibRing LibCS LibAccDiscStep
open LibAccGipBias (allV tk cnt_allV)
open LibAccXorShift (xorV xorV_shift)
open LibAccIpOrth (allZ lenN)
open LibAccLindseyRect (sL_le tk_nn)
open LibAccIp3Orth (ipM andV)
open LibAccLindseyM (mI)
open LibAccMaskCount (fw mask_cnt)
open LibAccGip3Sum (fw_nn)
open LibAccSumDelta (sL_add)

variable {R : Type} (K : CRing R)

/-- **ipM_swap23**: the masked inner product is symmetric in its last two lists. -/
theorem ipM_swap23 : ∀ z u v : List Bool, ipM z u v = ipM z v u
  | [], [], [] => rfl
  | [], [], _ :: _ => rfl
  | [], _ :: _, [] => rfl
  | [], _ :: _, _ :: _ => rfl
  | _ :: _, [], [] => rfl
  | _ :: _, [], _ :: _ => rfl
  | _ :: _, _ :: _, [] => rfl
  | a :: z, b :: u, c :: v => by
    show xor (a && b && c) (ipM z u v) = xor (a && c && b) (ipM z v u)
    have e : (a && b && c) = (a && c && b) := by cases a <;> cases b <;> cases c <;> rfl
    rw [e, ipM_swap23 z u v]

theorem andV_comm : ∀ d u : List Bool, andV d u = andV u d
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | a :: d, b :: u => by
    show (a && b) :: andV d u = (b && a) :: andV u d
    have e : (a && b) = (b && a) := by cases a <;> cases b <;> rfl
    rw [e, andV_comm d u]

theorem mI_eq (n : Nat) (d v w : List Bool) :
    mI K n d v w = K.mul (tk K n) (cond (allZ (andV (xorV v w) d)) K.one K.zero) := by
  show cond (allZ (andV d (xorV v w))) (tk K n) K.zero = _
  rw [andV_comm d (xorV v w)]
  cases allZ (andV (xorV v w) d) with
  | true => show tk K n = K.mul (tk K n) K.one; lib_ring
  | false => show K.zero = K.mul (tk K n) K.zero; lib_ring

theorem mI_nn (P : Pos K) (n : Nat) (d v w : List Bool) : P.nn (mI K n d v w) := by
  show P.nn (cond (allZ (andV d (xorV v w))) (tk K n) K.zero)
  cases allZ (andV d (xorV v w)) with
  | true => exact tk_nn K P n
  | false => exact P.nn_zero

/-- **mI_row**: sum_w mI(d, v, w) = 2^n * fw(d). -/
theorem mI_row (n : Nat) (d : List Bool) (hd : lenN d = n) (v : List Bool) :
    sL K (fun w => mI K n d v w) (allV n) = K.mul (tk K n) (fw K d) := by
  rw [sL_congr K _ _ (fun w => mI_eq K n d v w) (allV n), ← mul_sL]
  rw [xorV_shift K n v (fun x => cond (allZ (andV x d)) K.one K.zero), mask_cnt K n d hd]

/-- **pair_le**: the right side of lindseyM for a fixed mask, with psi^2 <= 1. -/
theorem pair_le (P : Pos K) (n : Nat) (d : List Bool) (hd : lenN d = n) (psi : List Bool → R)
    (hpsi : ∀ v, P.nn (sub K K.one (K.mul (psi v) (psi v)))) :
    P.nn (sub K (K.add (K.mul (tk K n) (K.mul (tk K n) (fw K d))) (K.mul (tk K n) (K.mul (tk K n) (fw K d))))
      (K.add (sL K (fun v => sL K (fun w => K.mul (K.mul (psi v) (psi w)) (mI K n d v w)) (allV n)) (allV n))
             (sL K (fun v => sL K (fun w => K.mul (K.mul (psi v) (psi w)) (mI K n d v w)) (allV n)) (allV n)))) := by
  have hw : ∀ v w, P.nn (sub K (K.add (mI K n d v w) (mI K n d v w))
      (K.add (K.mul (K.mul (psi v) (psi w)) (mI K n d v w)) (K.mul (K.mul (psi v) (psi w)) (mI K n d v w)))) := by
    intro v w
    have e : sub K (K.add (mI K n d v w) (mI K n d v w))
        (K.add (K.mul (K.mul (psi v) (psi w)) (mI K n d v w)) (K.mul (K.mul (psi v) (psi w)) (mI K n d v w)))
        = K.mul (K.add (K.add (sub K K.one (K.mul (psi v) (psi v))) (sub K K.one (K.mul (psi w) (psi w))))
                  (K.mul (sub K (psi v) (psi w)) (sub K (psi v) (psi w)))) (mI K n d v w) := by
      generalize mI K n d v w = m
      lib_ring
    rw [e]
    exact P.nn_mul _ _ (P.nn_add _ _ (P.nn_add _ _ (hpsi v) (hpsi w)) (P.nn_sq _)) (mI_nn K P n d v w)
  have hs := sL_le K P _ _ (fun v => sL_le K P _ _ (fun w => hw v w) (allV n)) (allV n)
  have eG : sL K (fun v => sL K (fun w => K.add (mI K n d v w) (mI K n d v w)) (allV n)) (allV n)
      = K.add (K.mul (tk K n) (K.mul (tk K n) (fw K d))) (K.mul (tk K n) (K.mul (tk K n) (fw K d))) := by
    have e1 : ∀ v, sL K (fun w => K.add (mI K n d v w) (mI K n d v w)) (allV n)
        = K.add (K.mul (tk K n) (fw K d)) (K.mul (tk K n) (fw K d)) := by
      intro v
      rw [sL_add, mI_row K n d hd v]
    rw [sL_congr K _ _ e1 (allV n)]
    have ec : sL K (fun _ => K.one) (allV n) = tk K n := cnt_allV K n
    have e2 : ∀ c : R, sL K (fun _ => c) (allV n) = K.mul c (tk K n) := by
      intro c
      rw [← ec, mul_sL]
      exact sL_congr K _ _ (fun _ => by lib_ring) (allV n)
    rw [e2]
    lib_ring
  have eF : sL K (fun v => sL K (fun w => K.add (K.mul (K.mul (psi v) (psi w)) (mI K n d v w))
      (K.mul (K.mul (psi v) (psi w)) (mI K n d v w))) (allV n)) (allV n)
      = K.add (sL K (fun v => sL K (fun w => K.mul (K.mul (psi v) (psi w)) (mI K n d v w)) (allV n)) (allV n))
              (sL K (fun v => sL K (fun w => K.mul (K.mul (psi v) (psi w)) (mI K n d v w)) (allV n)) (allV n)) := by
    rw [sL_congr K _ _ (fun v => sL_add K _ _ (allV n)) (allV n), sL_add]
  rw [eG, eF] at hs
  exact hs

end LibAccGip3Pair

#print axioms LibAccGip3Pair.ipM_swap23
#print axioms LibAccGip3Pair.andV_comm
#print axioms LibAccGip3Pair.mI_eq
#print axioms LibAccGip3Pair.mI_nn
#print axioms LibAccGip3Pair.mI_row
#print axioms LibAccGip3Pair.pair_le

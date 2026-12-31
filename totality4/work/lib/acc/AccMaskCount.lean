/-
  lib/acc/AccMaskCount.lean — T46 shared library, P vs NP cell 5' (round 1581, route F1 step 7c). Averaging the
  masked bound over the third player's mask. Over any commutative ring, with all sums over allV n:
    sum_z [z and d = 0] = fw d,   fw d = product over the coordinates of d of (1 if d_i, 2 if not)   (mask_cnt)
    sum_d fw d = 3^n                                                                                   (fw_sum)
    sum_z mI n z v w = 2^n * fw (v xor w)                                                              (mI_sum)
  so the right side of lindseyM, summed over all masks z, becomes 2^n * sum_v sum_w psi v * psi w * fw (v xor w).
  Uses sL_app, sL_pre, sL_add, sL_zero, sL_congr, mul_sL.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccLindseyM
namespace LibAccMaskCount
set_option autoImplicit false
open DetChain LibRing LibAccDiscStep
open LibAccGipBias (allV tk pre sL_app sL_pre)
open LibAccXorShift (xorV)
open LibAccIpOrth (allZ lenN)
open LibAccSumDelta (sL_zero sL_add)
open LibAccIp3Orth (andV)
open LibAccLindseyM (mI)

variable {R : Type} (K : CRing R)

/-- product over the coordinates of d of 1 (coordinate true) or 2 (coordinate false). -/
def fw : List Bool → R
  | [] => K.one
  | b :: d => cond b (fw d) (K.add (fw d) (fw d))

/-- 3^k as a ring element. -/
def th : Nat → R
  | 0 => K.one
  | k + 1 => K.add (th k) (K.add (th k) (th k))

/-- **mask_cnt**: the number of masks z with z and d = 0 is fw d. -/
theorem mask_cnt : ∀ (n : Nat) (d : List Bool), lenN d = n →
    sL K (fun z => cond (allZ (andV z d)) K.one K.zero) (allV n) = fw K d
  | 0, [], _ => show K.add K.one K.zero = K.one by lib_ring
  | 0, _ :: _, h => nomatch h
  | _ + 1, [], h => nomatch h
  | k + 1, b :: d, h => by
    have ih := mask_cnt k d (Nat.succ.inj h)
    show sL K _ (pre true (allV k) ++ pre false (allV k)) = _
    rw [sL_app, sL_pre, sL_pre]
    cases b with
    | true =>
      show K.add (sL K (fun _ => K.zero) (allV k)) (sL K (fun z => cond (allZ (andV z d)) K.one K.zero) (allV k))
        = fw K d
      rw [sL_zero, ih]
      lib_ring
    | false =>
      show K.add (sL K (fun z => cond (allZ (andV z d)) K.one K.zero) (allV k))
          (sL K (fun z => cond (allZ (andV z d)) K.one K.zero) (allV k)) = K.add (fw K d) (fw K d)
      rw [ih]

/-- **fw_sum**: the weights fw d over all d of length n add up to 3^n. -/
theorem fw_sum : ∀ n : Nat, sL K (fw K) (allV n) = th K n
  | 0 => show K.add K.one K.zero = K.one by lib_ring
  | k + 1 => by
    show sL K (fw K) (pre true (allV k) ++ pre false (allV k)) = K.add (th K k) (K.add (th K k) (th K k))
    rw [sL_app, sL_pre, sL_pre]
    show K.add (sL K (fw K) (allV k)) (sL K (fun v => K.add (fw K v) (fw K v)) (allV k)) = _
    rw [sL_add, fw_sum k]

/-- **mI_sum**: the masked indicator of lindseyM summed over all masks z is 2^n * fw (v xor w). -/
theorem mI_sum (n : Nat) (v w : List Bool) (h : lenN (xorV v w) = n) :
    sL K (fun z => mI K n z v w) (allV n) = K.mul (tk K n) (fw K (xorV v w)) := by
  rw [← mask_cnt K n (xorV v w) h, mul_sL]
  exact sL_congr K _ _ (fun z => by
    show cond (allZ (andV z (xorV v w))) (tk K n) K.zero
      = K.mul (tk K n) (cond (allZ (andV z (xorV v w))) K.one K.zero)
    generalize allZ (andV z (xorV v w)) = c
    cases c with
    | false => show K.zero = K.mul (tk K n) K.zero; lib_ring
    | true => show tk K n = K.mul (tk K n) K.one; lib_ring) (allV n)

end LibAccMaskCount

#print axioms LibAccMaskCount.mask_cnt
#print axioms LibAccMaskCount.fw_sum
#print axioms LibAccMaskCount.mI_sum

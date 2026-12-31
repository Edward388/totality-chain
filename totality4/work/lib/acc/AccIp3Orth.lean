/-
  lib/acc/AccIp3Orth.lean — T46 shared library, P vs NP cell 5' (round 1579, route F1 step 7a, three players). The
  masked inner product ipM z u v = XOR_i (z_i and u_i and v_i), the three-player GIP with z as the first player's
  input, and its orthogonality, over any commutative ring:
    sum over u in allV (lenN v) of sgn (ipM z u v) = 2^(lenN v) if z and v share no true position, else 0     (ipM_orth)
  where andV z v is the coordinatewise AND. ipM_xor: ipM z u (v xor w) = ipM z u v xor ipM z u w. With z = all true
  this is ip_orth (AccIpOrth); for three players the Cauchy–Schwarz step removing the first player's cylinder leaves
  a masked two-player sum, which this lemma evaluates.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccRectSum
namespace LibAccIp3Orth
set_option autoImplicit false
open DetChain LibRing LibAccDiscStep
open LibAccGipBias (sgn sgn_xor pre allV tk sL_app sL_pre)
open LibAccXorShift (xorV)
open LibAccIpOrth (allZ lenN)

variable {R : Type} (K : CRing R)

def ipM : List Bool → List Bool → List Bool → Bool
  | [], _, _ => false
  | _ :: _, [], _ => false
  | _ :: _, _ :: _, [] => false
  | a :: z, b :: u, c :: v => xor (a && b && c) (ipM z u v)

def andV : List Bool → List Bool → List Bool
  | [], _ => []
  | _ :: _, [] => []
  | a :: z, c :: v => (a && c) :: andV z v

/-- **ipM_orth**: masked inner-product signs sum to 2^n when the mask misses v, and to 0 otherwise. -/
theorem ipM_orth : ∀ (z v : List Bool), lenN z = lenN v →
    sL K (fun u => sgn K (ipM z u v)) (allV (lenN v)) = cond (allZ (andV z v)) (tk K (lenN v)) K.zero
  | [], [], _ => by show K.add K.one K.zero = K.one; lib_ring
  | [], _ :: _, h => absurd h (fun e => Nat.noConfusion e)
  | _ :: _, [], h => absurd h (fun e => Nat.noConfusion e)
  | a :: z, c :: v, h => by
    have ih := ipM_orth z v (Nat.succ.inj h)
    show sL K (fun u => sgn K (ipM (a :: z) u (c :: v))) (pre true (allV (lenN v)) ++ pre false (allV (lenN v)))
      = cond (!(a && c) && allZ (andV z v)) (K.add (tk K (lenN v)) (tk K (lenN v))) K.zero
    rw [sL_app, sL_pre, sL_pre]
    have e : ∀ b : Bool, sL K (fun u => sgn K (ipM (a :: z) (b :: u) (c :: v))) (allV (lenN v))
        = K.mul (sgn K (a && b && c)) (sL K (fun u => sgn K (ipM z u v)) (allV (lenN v))) := fun b => by
      rw [mul_sL]
      exact sL_congr K _ _ (fun u => sgn_xor K (a && b && c) (ipM z u v)) _
    rw [e true, e false, ih]
    cases a <;> cases c <;> cases allZ (andV z v)
    all_goals first
      | (show K.add (K.mul K.one K.zero) (K.mul K.one K.zero) = K.zero; lib_ring)
      | (show K.add (K.mul K.one (tk K (lenN v))) (K.mul K.one (tk K (lenN v))) = K.add (tk K (lenN v)) (tk K (lenN v)); lib_ring)
      | (show K.add (K.mul (K.neg K.one) K.zero) (K.mul K.one K.zero) = K.zero; lib_ring)
      | (show K.add (K.mul (K.neg K.one) (tk K (lenN v))) (K.mul K.one (tk K (lenN v))) = K.zero; lib_ring)

/-- **ipM_xor**: the masked inner product is linear in its last argument. -/
theorem ipM_xor : ∀ z u v w : List Bool, lenN v = lenN w → ipM z u (xorV v w) = xor (ipM z u v) (ipM z u w)
  | [], _, v, w, _ => by cases v <;> cases w <;> rfl
  | _ :: _, [], v, w, _ => by cases v <;> cases w <;> rfl
  | _ :: _, _ :: _, [], [], _ => rfl
  | _ :: _, _ :: _, [], _ :: _, h => absurd h (fun e => Nat.noConfusion e)
  | _ :: _, _ :: _, _ :: _, [], h => absurd h (fun e => Nat.noConfusion e)
  | a :: z, b :: u, c :: v, d :: w, h => by
    show xor (a && b && xor c d) (ipM z u (xorV v w)) = xor (xor (a && b && c) (ipM z u v)) (xor (a && b && d) (ipM z u w))
    rw [ipM_xor z u v w (Nat.succ.inj h)]
    cases a <;> cases b <;> cases c <;> cases d <;> cases ipM z u v <;> cases ipM z u w <;> rfl

end LibAccIp3Orth

#print axioms LibAccIp3Orth.ipM_orth
#print axioms LibAccIp3Orth.ipM_xor

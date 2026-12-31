/-
  lib/acc/AccIpOrth.lean — T46 shared library, P vs NP cell 5' (round 1574, route F1 step 6a, two players). The
  orthogonality of the inner-product signs, over any commutative ring. ipL u v is the inner product mod 2 of two
  Boolean lists, allZ v says v is all false, lenN v is its length. Then
    sum over u in allV (lenN v) of sgn (ipL u v) = 2^(lenN v) if v is all false, else 0        (ip_orth)
  and ipL u (xorV v w) = xor (ipL u v) (ipL u w) (ip_xor), so the double sum in disc_step (AccDiscStep) with
  H = sgn (ipL u v) collapses to the diagonal v = w: the two-player (Lindsey) discrepancy bound.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccXorShift
namespace LibAccIpOrth
set_option autoImplicit false
open DetChain LibRing LibAccDiscStep
open LibAccGipBias (sgn sgn_xor pre allV tk sL_app sL_pre cnt_allV)
open LibAccXorShift (xorV)

variable {R : Type} (K : CRing R)

def ipL : List Bool → List Bool → Bool
  | [], _ => false
  | _ :: _, [] => false
  | a :: u, b :: v => xor (a && b) (ipL u v)

def allZ : List Bool → Bool
  | [] => true
  | b :: v => !b && allZ v

def lenN : List Bool → Nat
  | [] => 0
  | _ :: v => lenN v + 1

/-- **ip_orth**: the inner-product signs of a fixed v sum to 2^n when v = 0 and to 0 otherwise. -/
theorem ip_orth : ∀ v : List Bool,
    sL K (fun u => sgn K (ipL u v)) (allV (lenN v)) = cond (allZ v) (tk K (lenN v)) K.zero
  | [] => by show K.add (sgn K false) K.zero = K.one; show K.add K.one K.zero = K.one; lib_ring
  | b :: v => by
    have ih := ip_orth v
    show sL K (fun u => sgn K (ipL u (b :: v))) (pre true (allV (lenN v)) ++ pre false (allV (lenN v)))
      = cond (!b && allZ v) (K.add (tk K (lenN v)) (tk K (lenN v))) K.zero
    rw [sL_app, sL_pre, sL_pre]
    have e : ∀ c : Bool, sL K (fun u => sgn K (ipL (c :: u) (b :: v))) (allV (lenN v))
        = K.mul (sgn K (c && b)) (sL K (fun u => sgn K (ipL u v)) (allV (lenN v))) := fun c => by
      rw [mul_sL]
      exact sL_congr K _ _ (fun u => sgn_xor K (c && b) (ipL u v)) _
    rw [e true, e false, ih]
    cases b <;> cases allZ v
    · show K.add (K.mul K.one K.zero) (K.mul K.one K.zero) = K.zero; lib_ring
    · show K.add (K.mul K.one (tk K (lenN v))) (K.mul K.one (tk K (lenN v))) = K.add (tk K (lenN v)) (tk K (lenN v)); lib_ring
    · show K.add (K.mul (K.neg K.one) K.zero) (K.mul K.one K.zero) = K.zero; lib_ring
    · show K.add (K.mul (K.neg K.one) (tk K (lenN v))) (K.mul K.one (tk K (lenN v))) = K.zero; lib_ring

/-- **ip_xor**: the inner product is linear in its second argument. -/
theorem ip_xor : ∀ u v w : List Bool, lenN v = lenN w → ipL u (xorV v w) = xor (ipL u v) (ipL u w)
  | [], _, _, _ => by cases (xorV _ _) <;> rfl
  | _ :: _, [], [], _ => rfl
  | _ :: _, [], _ :: _, h => absurd h (fun e => Nat.noConfusion e)
  | _ :: _, _ :: _, [], h => absurd h (fun e => Nat.noConfusion e)
  | a :: u, b :: v, c :: w, h => by
    show xor (a && xor b c) (ipL u (xorV v w)) = xor (xor (a && b) (ipL u v)) (xor (a && c) (ipL u w))
    rw [ip_xor u v w (Nat.succ.inj h)]
    cases a <;> cases b <;> cases c <;> cases ipL u v <;> cases ipL u w <;> rfl

end LibAccIpOrth

#print axioms LibAccIpOrth.ip_orth
#print axioms LibAccIpOrth.ip_xor

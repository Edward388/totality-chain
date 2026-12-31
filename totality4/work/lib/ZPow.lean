/-
  lib/ZPow.lean — T46 shared library (G1087f): integer powers of a unit, signs (−1)ᵏ for k ∈ ℤ, and powers P^x for x ∈ ℤ, x ≥ 0.

    zp z w k        zᵏ for k ∈ ℤ (w = z⁻¹, zw = 1):  zp_succ, zp_pred, zp_add (zp (a+b) = zp a · zp b), zp_neg, zp_mul_self_neg
    sg k            (−1)ᵏ = zp (−1) (−1) k:  sg_add, sg_neg, sg_sq (sg k · sg k = 1), sg_two_mul (sg (2k) = 1)
    pz P x          P^{toNat x}:  pz_add (x = a, y = b natural ⇒ pz (x + y) = pz x · pz y), pz_ofNat
  Lean 4 core only, proofs by hand (lib_int for index arithmetic), no axioms.
-/
import lib.IntRing
import lib.QPoch

namespace LibZPow
open DetChain LibRing LibSum LibSemi LibInt

variable {R : Type} (K : CRing R)

def zp (z w : R) : Int → R
  | Int.ofNat n => pw K z n
  | Int.negSucc n => pw K w (n + 1)

section Unit
variable (z w : R) (h : K.mul z w = K.one)

include h in
theorem zp_succ : ∀ x : Int, zp K z w (x + 1) = K.mul (zp K z w x) z
  | Int.ofNat n => rfl
  | Int.negSucc 0 => by
    show pw K z 0 = K.mul (K.mul K.one w) z
    show K.one = _
    rw [show K.mul (K.mul K.one w) z = K.mul z w by lib_ring, h]
  | Int.negSucc (n + 1) => by
    show pw K w (n + 1) = K.mul (K.mul (pw K w (n + 1)) w) z
    rw [show K.mul (K.mul (pw K w (n + 1)) w) z = K.mul (pw K w (n + 1)) (K.mul z w) by lib_ring, h]
    lib_ring

include h in
theorem zp_pred (x : Int) : zp K z w (x - 1) = K.mul (zp K z w x) w := by
  have e := zp_succ K z w h (x - 1)
  rw [show x - 1 + 1 = x by lib_int] at e
  rw [e, show K.mul (K.mul (zp K z w (x - 1)) z) w = K.mul (zp K z w (x - 1)) (K.mul z w) by lib_ring, h]
  lib_ring

include h in
theorem zp_add_ofNat (a : Int) : ∀ n : Nat, zp K z w (a + Int.ofNat n) = K.mul (zp K z w a) (zp K z w (Int.ofNat n))
  | 0 => by rw [show a + Int.ofNat 0 = a by lib_int]; show _ = K.mul _ K.one; lib_ring
  | n + 1 => by
    rw [show a + Int.ofNat (n + 1) = a + Int.ofNat n + 1 by show a + (Int.ofNat n + 1) = _; lib_int, zp_succ K z w h,
      zp_add_ofNat a n]
    show _ = K.mul (zp K z w a) (K.mul (pw K z n) z)
    show K.mul (K.mul (zp K z w a) (pw K z n)) z = _
    lib_ring

include h in
theorem zp_add_negSucc (a : Int) : ∀ n : Nat, zp K z w (a + Int.negSucc n) = K.mul (zp K z w a) (zp K z w (Int.negSucc n))
  | 0 => by
    rw [show a + Int.negSucc 0 = a - 1 by show a + (-(Int.ofNat 0 + 1)) = _; lib_int, zp_pred K z w h]
    show _ = K.mul _ (K.mul K.one w); lib_ring
  | n + 1 => by
    rw [show a + Int.negSucc (n + 1) = a + Int.negSucc n - 1 by show a + (-(Int.ofNat n + 1 + 1)) = a + (-(Int.ofNat n + 1)) - 1; lib_int,
      zp_pred K z w h, zp_add_negSucc a n]
    show K.mul (K.mul (zp K z w a) (pw K w (n + 1))) w = K.mul (zp K z w a) (K.mul (pw K w (n + 1)) w)
    lib_ring

include h in
theorem zp_add (a : Int) : ∀ b : Int, zp K z w (a + b) = K.mul (zp K z w a) (zp K z w b)
  | Int.ofNat n => zp_add_ofNat K z w h a n
  | Int.negSucc n => zp_add_negSucc K z w h a n

include h in
theorem zp_neg (a : Int) : K.mul (zp K z w a) (zp K z w (-a)) = K.one := by
  rw [← zp_add K z w h, show a + -a = Int.ofNat 0 by lib_int]; rfl

theorem zp_zero : zp K z w 0 = K.one := rfl

end Unit

/-- (−1)ᵏ for k ∈ ℤ -/
def sg (k : Int) : R := zp K (K.neg K.one) (K.neg K.one) k

theorem negone_sq : K.mul (K.neg K.one) (K.neg K.one) = (K.one : R) := by lib_ring

theorem sg_add (a b : Int) : sg K (a + b) = K.mul (sg K a) (sg K b) := zp_add K _ _ (negone_sq K) a b

theorem sgn_sq' : ∀ b, K.mul (pw K (K.neg K.one) b) (pw K (K.neg K.one) b) = (K.one : R)
  | 0 => by show K.mul K.one K.one = K.one; lib_ring
  | b + 1 => by
    show K.mul (K.mul (pw K (K.neg K.one) b) (K.neg K.one)) (K.mul (pw K (K.neg K.one) b) (K.neg K.one)) = K.one
    have hb := sgn_sq' b
    rw [show K.mul (K.mul (pw K (K.neg K.one) b) (K.neg K.one)) (K.mul (pw K (K.neg K.one) b) (K.neg K.one))
        = K.mul (pw K (K.neg K.one) b) (pw K (K.neg K.one) b) by lib_ring, hb]

theorem sg_sq : ∀ a : Int, K.mul (sg K a) (sg K a) = (K.one : R)
  | Int.ofNat n => sgn_sq' K n
  | Int.negSucc n => sgn_sq' K (n + 1)

theorem sg_two (a : Int) : sg K (a + a) = (K.one : R) := by rw [sg_add]; exact sg_sq K a

theorem sg_neg (a : Int) : sg K (-a) = (sg K a : R) := by
  have h := zp_neg K _ _ (negone_sq K) a
  have h2 := sg_sq K a
  -- sg a · sg(−a) = 1 = sg a · sg a, and sg a is its own inverse
  calc sg K (-a) = K.mul (K.mul (sg K a) (sg K a)) (sg K (-a)) := by rw [h2]; lib_ring
    _ = K.mul (sg K a) (K.mul (sg K a) (sg K (-a))) := by lib_ring
    _ = K.mul (sg K a) K.one := by rw [show K.mul (sg K a) (sg K (-a)) = K.one from h]
    _ = sg K a := by lib_ring

/-- P^x for an integer x (meant for x ≥ 0): P^{toNat x}. -/
def pz (P : R) (x : Int) : R := pw K P (Int.toNat x)

theorem pz_ofNat (P : R) (a : Nat) : pz K P (Int.ofNat a) = pw K P a := rfl

theorem pz_add (P : R) (x y : Int) (a b : Nat) (hx : x = Int.ofNat a) (hy : y = Int.ofNat b) :
    pz K P (x + y) = K.mul (pz K P x) (pz K P y) := by
  rw [hx, hy]
  show pw K P (a + b) = K.mul (pw K P a) (pw K P b)
  exact LibLucasDbl.pw_add' K P a b

theorem pz_eq (P : R) (x y : Int) (h : x = y) : pz K P x = pz K P y := by rw [h]

end LibZPow

#print axioms LibZPow.zp_add
#print axioms LibZPow.zp_neg
#print axioms LibZPow.sg_add
#print axioms LibZPow.sg_two
#print axioms LibZPow.sg_neg
#print axioms LibZPow.pz_add

#print axioms LibZPow.zp_succ
#print axioms LibZPow.zp_pred
#print axioms LibZPow.zp_add_ofNat
#print axioms LibZPow.zp_add_negSucc
#print axioms LibZPow.zp_zero
#print axioms LibZPow.negone_sq
#print axioms LibZPow.sgn_sq'
#print axioms LibZPow.sg_sq
#print axioms LibZPow.pz_ofNat
#print axioms LibZPow.pz_eq

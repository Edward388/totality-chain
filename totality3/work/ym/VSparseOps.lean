/-
  ym/VSparseOps — T45, G56e-4b5f (a): operations on sparse monomial lists and their values (W = 1):
      val (reshape n ms) = val ms,  val (shift k ms) = Z^k·val ms,  val (smul c ms) = c·val ms,  val (neg ms) = −val ms.
  reshape n sets every f slot to n − e, so degOK n holds whenever every exponent is ≤ n (checked by decide).
  Lean 4 core only, no axioms.
-/
import ym.VXL

namespace VSparseOps

open DetChain LibRing PolyBox VSparse SU2Char

variable {R : Type} (K : CRing R)

abbrev Ms := List (Nat × Nat × (Nat × Nat))

def reshape (n : Nat) : Ms → Ms
  | [] => []
  | (e, _, c) :: r => (e, n - e, c) :: reshape n r

def shift (k : Nat) : Ms → Ms
  | [] => []
  | (e, f, c) :: r => (e + k, f, c) :: shift k r

def smul (m : Nat) : Ms → Ms
  | [] => []
  | (e, f, c) :: r => (e, f, smul0 m c) :: smul m r

def neg : Ms → Ms
  | [] => []
  | (e, f, (p, q)) :: r => (e, f, (q, p)) :: neg r

theorem val_reshape (Z : R) (n : Nat) : ∀ ms : Ms, val K Z K.one (reshape n ms) = val K Z K.one ms
  | [] => rfl
  | (e, f, c) :: r => by
    rw [show reshape n ((e, f, c) :: r) = (e, n - e, c) :: reshape n r from rfl, VXL.val_cons, VXL.val_cons,
      val_reshape Z n r, VRcLink.pw_one, VRcLink.pw_one]

theorem val_shift (Z : R) (k : Nat) : ∀ ms : Ms, val K Z K.one (shift k ms) = K.mul (pw K Z k) (val K Z K.one ms)
  | [] => by show K.zero = K.mul _ K.zero; lib_ring
  | (e, f, c) :: r => by
    rw [show shift k ((e, f, c) :: r) = (e + k, f, c) :: shift k r from rfl, VXL.val_cons, VXL.val_cons,
      val_shift Z k r, VRcLink.pw_add K Z e k]
    generalize ev0 K c = a; generalize pw K Z e = p; generalize pw K Z k = q; generalize pw K K.one f = w
    generalize val K Z K.one r = t
    lib_ring

theorem val_smul (Z : R) (m : Nat) : ∀ ms : Ms, val K Z K.one (smul m ms) = K.mul (cN K m) (val K Z K.one ms)
  | [] => by show K.zero = K.mul _ K.zero; lib_ring
  | (e, f, c) :: r => by
    rw [show smul m ((e, f, c) :: r) = (e, f, smul0 m c) :: smul m r from rfl, VXL.val_cons, VXL.val_cons,
      val_smul Z m r, hsm0]
    generalize ev0 K c = a; generalize pw K Z e = p; generalize cN K m = q; generalize pw K K.one f = w
    generalize val K Z K.one r = t
    lib_ring

theorem val_neg (Z : R) : ∀ ms : Ms, val K Z K.one (neg ms) = K.neg (val K Z K.one ms)
  | [] => by show K.zero = K.neg K.zero; lib_ring
  | (e, f, (p, q)) :: r => by
    rw [show neg ((e, f, (p, q)) :: r) = (e, f, (q, p)) :: neg r from rfl, VXL.val_cons, VXL.val_cons, val_neg Z r]
    show K.add (K.mul (K.mul (K.add (cN K q) (K.neg (cN K p))) _) _) _ =
      K.neg (K.add (K.mul (K.mul (K.add (cN K p) (K.neg (cN K q))) _) _) _)
    generalize cN K p = a; generalize cN K q = b; generalize pw K Z e = x; generalize pw K K.one f = w
    generalize val K Z K.one r = t
    lib_ring

end VSparseOps

#print axioms VSparseOps.val_reshape
#print axioms VSparseOps.val_shift
#print axioms VSparseOps.val_smul
#print axioms VSparseOps.val_neg

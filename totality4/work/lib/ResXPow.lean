/-
  lib/ResXPow.lean — T46 shared library: the resultant against a power of x,
  Res(f, x^k) = f(0)^k  (any commutative ring; x^k as Π_(j<k)(x − 0)).
    zl, len_zl          the list of k zeros (roots of x^k)
    prodF_zl            Π_(j<k) f(0) = f(0)^k
    ev_zero             f(0) = constant coefficient
    res_xpow            Res(f, x^k) = (cf f 0)^k
    demo_xpow           Res(x² − 2, x³) over Int equals (−2)³ by rfl
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ResPoisson

namespace LibResXPow
open DetChain LibRing LibDet LibPoly LibSylvRes LibResRoots LibResPoisson

variable {R : Type} (K : CRing R)

def zl : Nat → List R
  | 0 => []
  | k + 1 => K.zero :: zl k

theorem len_zl : ∀ k, (zl K k).length = k
  | 0 => rfl
  | k + 1 => congrArg Nat.succ (len_zl k)

theorem prodF_zl (f : List R) : ∀ k, prodF K f (zl K k) = pw K (ev K f K.zero) k
  | 0 => rfl
  | k + 1 => by
    show K.mul (ev K f K.zero) (prodF K f (zl K k)) = K.mul (pw K (ev K f K.zero) k) (ev K f K.zero)
    rw [prodF_zl f k]; lib_ring

theorem ev_zero : ∀ f : List R, ev K f K.zero = cf K f 0
  | [] => rfl
  | c :: p => by show K.add c (K.mul K.zero (ev K p K.zero)) = c; lib_ring

/-- **Res(f, x^k) = f(0)^k** (deg f = m). -/
theorem res_xpow (m : Nat) (f : List R) (hf : f.length = m + 1) (k : Nat) :
    det K (k + m) (sylv K k f (prodLin K (zl K k))) = pw K (cf K f 0) k := by
  have e := res_poisson K m f hf (zl K k)
  rw [len_zl] at e
  rw [e, prodF_zl, ev_zero]

theorem demo_xpow : det LibInt.intR (3 + 2) (sylv LibInt.intR 3 [-2, 0, 1] [0, 0, 0, 1]) = (-2) * (-2) * (-2) := by rfl

end LibResXPow

#print axioms LibResXPow.len_zl
#print axioms LibResXPow.prodF_zl
#print axioms LibResXPow.ev_zero
#print axioms LibResXPow.res_xpow
#print axioms LibResXPow.demo_xpow

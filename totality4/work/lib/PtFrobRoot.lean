/-
  lib/PtFrobRoot.lean — T46 shared library: conjugate roots under the Frobenius. If castN K p = 0 (p prime) and every
  coefficient of f is fixed by a ↦ a^p, then a root a of f gives roots a^p, a^(p^e).
    pw_powT          pw (R[x]) f n = powT f n
    evP_pwX          (x^n)(a) = a^n
    frob_root        f(a) = 0 ⇒ f(a^p) = 0
    frob_root_iter   f(a) = 0 ⇒ f(a^(p^e)) = 0
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PtFrob

namespace LibPtFrobRoot
open DetChain LibRing LibPoly LibSylvRes LibSylvScal LibCfMul LibCfRing LibResCoprime LibPolyNorm LibPolyCRing
  LibPolyEv LibPtComp LibPtMap LibPtMapComp LibPtPow LibPtFrob

variable {R : Type} [DecidableEq R] (K : CRing R)

theorem pw_powT (f : Pt K) : ∀ n : Nat, pw (polyR K) f n = powT K f n
  | 0 => rfl
  | n + 1 => by
    show (polyR K).mul (pw (polyR K) f n) f = (polyR K).mul (powT K f n) f
    rw [pw_powT f n]

theorem evP_pwX (a : R) (n : Nat) : evP K a (pw (polyR K) (Xp K) n) = pw K a n := by
  rw [pw_powT, evP_pow, evP_X]

omit [DecidableEq R] in
theorem pw_one (a : R) : pw K a 1 = a := by
  show K.mul K.one a = a; lib_ring

variable (k : Nat) (hp : LibZp.Prime1 k) (hc : castN K (k + 1) = K.zero)

include hp hc in
/-- **Conjugate root:** f(a) = 0 ⇒ f(a^p) = 0 when the coefficients of f are fixed by the Frobenius. -/
theorem frob_root (f : Pt K) (hf : ∀ j, fr K k (cf K f.1 j) = cf K f.1 j) (a : R) (h : evP K a f = K.zero) :
    evP K (pw K a (k + 1)) f = K.zero := by
  have e := congrArg (evP K a) (frobT_fixed K k hp hc f hf)
  rw [pw_powT, evP_pow, h, LibPtEvComp.evP_compT, evP_pwX] at e
  rw [← e]
  show K.mul (pw K K.zero k) K.zero = K.zero
  generalize pw K K.zero k = u; lib_ring

include hp hc in
/-- f(a) = 0 ⇒ f(a^(p^e)) = 0. -/
theorem frob_root_iter (f : Pt K) (hf : ∀ j, fr K k (cf K f.1 j) = cf K f.1 j) (a : R) (h : evP K a f = K.zero) :
    ∀ e : Nat, evP K (pw K a ((k + 1) ^ e)) f = K.zero
  | 0 => by rw [show (k + 1) ^ 0 = 1 from rfl, pw_one]; exact h
  | e + 1 => by
    rw [show (k + 1) ^ (e + 1) = (k + 1) ^ e * (k + 1) from rfl, LibEuler.pw_mul_r]
    exact frob_root K k hp hc f hf _ (frob_root_iter f hf a h e)

end LibPtFrobRoot

#print axioms LibPtFrobRoot.pw_powT
#print axioms LibPtFrobRoot.evP_pwX
#print axioms LibPtFrobRoot.pw_one
#print axioms LibPtFrobRoot.frob_root
#print axioms LibPtFrobRoot.frob_root_iter

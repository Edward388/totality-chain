/-
  lib/PtPow.lean — T46 shared library: powers in the polynomial ring Pt K of lib/PolyCRing:
    powT f n             f^n  (f^(n+1) = f^n f)
    Cp_zero, Cp_one, Cp_add, Cp_castN_succ     constants form a ring map on sums
    evP_pow              f^n(x) = f(x)^n
    compT_pow            f^n ∘ q = (f ∘ q)^n
    derT_pow             power rule (f^(n+1))' = (n+1) f^n f'
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PtDer

namespace LibPtPow
open DetChain LibRing LibPoly LibSylvRes LibSylvScal LibCfMul LibResCoprime LibPolyNorm LibPolyCRing
  LibPolyComp LibCompLaws LibPolyEv LibPtComp LibPtDer

variable {R : Type} [DecidableEq R] (K : CRing R)

/-- f^n in Pt K. -/
def powT (f : Pt K) : Nat → Pt K
  | 0 => (polyR K).one
  | n + 1 => (polyR K).mul (powT f n) f

theorem Cp_zero : Cp K K.zero = (polyR K).zero :=
  emb_ext K [K.zero] [] (LibCompLaws.cf_single0 K)

theorem Cp_one : Cp K K.one = (polyR K).one := rfl

theorem Cp_add (a b : R) : Cp K (K.add a b) = (polyR K).add (Cp K a) (Cp K b) := by
  show emb K [K.add a b] = (polyR K).add (emb K [a]) (emb K [b])
  rw [show [K.add a b] = addP K [a] [b] from rfl, emb_add]

theorem Cp_castN_succ (n : Nat) : Cp K (castN K (n + 1)) = (polyR K).add (polyR K).one (Cp K (castN K n)) :=
  Cp_add K K.one (castN K n)

theorem evP_pow (x : R) (f : Pt K) : ∀ n : Nat, evP K x (powT K f n) = pw K (evP K x f) n
  | 0 => evP_one K x
  | n + 1 => by
    show evP K x ((polyR K).mul (powT K f n) f) = K.mul (pw K (evP K x f) n) (evP K x f)
    rw [evP_mul, evP_pow x f n]

theorem compT_pow (q f : Pt K) : ∀ n : Nat, compT K q (powT K f n) = powT K (compT K q f) n
  | 0 => compT_one K q
  | n + 1 => by
    show compT K q ((polyR K).mul (powT K f n) f) = (polyR K).mul (powT K (compT K q f) n) (compT K q f)
    rw [compT_mul, compT_pow q f n]

/-- **Power rule.** -/
theorem derT_pow (f : Pt K) : ∀ n : Nat,
    derT K (powT K f (n + 1)) = (polyR K).mul (Cp K (castN K (n + 1))) ((polyR K).mul (powT K f n) (derT K f))
  | 0 => by
    show derT K ((polyR K).mul (polyR K).one f) = _
    rw [derT_mul, derT_one, Cp_castN_succ, show castN K 0 = K.zero from rfl, Cp_zero]
    show _ = (polyR K).mul _ ((polyR K).mul (polyR K).one (derT K f))
    lib_ring
  | n + 1 => by
    show derT K ((polyR K).mul (powT K f (n + 1)) f) = (polyR K).mul (Cp K (castN K (n + 1 + 1)))
      ((polyR K).mul ((polyR K).mul (powT K f n) f) (derT K f))
    rw [derT_mul, derT_pow f n, Cp_castN_succ K (n + 1)]
    show (polyR K).add ((polyR K).mul ((polyR K).mul (Cp K (castN K (n + 1)))
      ((polyR K).mul (powT K f n) (derT K f))) f) ((polyR K).mul ((polyR K).mul (powT K f n) f) (derT K f)) = _
    lib_ring

end LibPtPow

#print axioms LibPtPow.Cp_zero
#print axioms LibPtPow.Cp_one
#print axioms LibPtPow.Cp_add
#print axioms LibPtPow.Cp_castN_succ
#print axioms LibPtPow.evP_pow
#print axioms LibPtPow.compT_pow
#print axioms LibPtPow.derT_pow

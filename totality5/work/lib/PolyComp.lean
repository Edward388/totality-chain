/-
  lib/PolyComp.lean — T46 shared library, cycle 194: polynomial composition (Horner).

    compP p q          coefficient list of p ∘ q   (comp (c :: p) q = [c] + q · comp p q)
    ev_comp            ev (p ∘ q) x = ev p (ev q x)        (any commutative ring)
    Test: (x² + 1) ∘ (x + 1) = x² + 2x + 2
  Lean 4 core only, no axioms.
-/
import lib.Poly
import lib.IntRing

namespace LibPolyComp
open DetChain LibRing LibPoly

variable {R : Type} (K : CRing R)

def compP (q : List R) : List R → List R
  | [] => []
  | c :: p => addP K [c] (mulP K q (compP q p))

theorem ev_comp (q : List R) (x : R) : ∀ p, ev K (compP K q p) x = ev K p (ev K q x)
  | [] => rfl
  | c :: p => by
    show ev K (addP K [c] (mulP K q (compP K q p))) x = K.add c (K.mul (ev K q x) (ev K p (ev K q x)))
    rw [ev_addP, ev_mulP, ev_comp q x p]
    show K.add (K.add c (K.mul x K.zero)) _ = _
    lib_ring

end LibPolyComp

/-- Test: trailing zero coefficients remain (no effect on evaluation; use LibPolyCop.trim to remove them). -/
example : LibPolyComp.compP LibInt.intR [1, 1] [1, 0, 1] = [2, 2, 1, 0] := by decide

#print axioms LibPolyComp.ev_comp

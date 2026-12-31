/-
  lib/PolyDeriv.lean — T46 shared library, cycle 195: formal derivative and the product rule (at the evaluation level).

    D p                 D [] = [], D (c :: p) = p + X · D p      ((c + X P)' = P + X P')
    ev_D_cons           ev (D (c :: p)) x = ev p x + x · ev (D p) x
    ev_D_add            ev (D (p + q)) = ev (D p) + ev (D q)
    ev_D_mulC           ev (D (a·q)) = a · ev (D q)
    leibniz             ev (D (p q)) = ev (D p) ev q + ev p ev (D q)
    test: D (x³) = 3x²  (coefficient list [0, 0, 3, 0]: trailing 0 is irrelevant to evaluation)
  (Separability check gcd(f, f′) = 1 together with LibPolyCop.bezB.)
  Lean 4 core only, no axioms.
-/
import lib.Poly
import lib.IntRing

namespace LibPolyD
open DetChain LibRing LibPoly

variable {R : Type} (K : CRing R)

def D : List R → List R
  | [] => []
  | _ :: p => addP K p (K.zero :: D p)

theorem ev_D_cons (c : R) (p : List R) (x : R) : ev K (D K (c :: p)) x = K.add (ev K p x) (K.mul x (ev K (D K p) x)) := by
  show ev K (addP K p (K.zero :: D K p)) x = _
  rw [ev_addP]; show K.add _ (K.add K.zero (K.mul x _)) = _; lib_ring

theorem ev_D_add (x : R) : ∀ p q : List R, ev K (D K (addP K p q)) x = K.add (ev K (D K p) x) (ev K (D K q) x)
  | [], q => by show ev K (D K q) x = K.add K.zero _; lib_ring
  | a :: p, [] => by show ev K (D K (a :: p)) x = K.add _ K.zero; lib_ring
  | a :: p, b :: q => by
    show ev K (D K (K.add a b :: addP K p q)) x = _
    rw [ev_D_cons, ev_D_cons, ev_D_cons, ev_addP, ev_D_add x p q]; lib_ring

theorem ev_D_mulC (a x : R) : ∀ q : List R, ev K (D K (mulC K a q)) x = K.mul a (ev K (D K q) x)
  | [] => by show K.zero = K.mul a K.zero; lib_ring
  | b :: q => by
    show ev K (D K (K.mul a b :: mulC K a q)) x = _
    rw [ev_D_cons, ev_D_cons, ev_mulC, ev_D_mulC a x q]; lib_ring

/-- **Product rule.** -/
theorem leibniz (x : R) (q : List R) : ∀ p : List R,
    ev K (D K (mulP K p q)) x = K.add (K.mul (ev K (D K p) x) (ev K q x)) (K.mul (ev K p x) (ev K (D K q) x))
  | [] => by show K.zero = K.add (K.mul K.zero _) (K.mul K.zero _); lib_ring
  | a :: p => by
    show ev K (D K (addP K (mulC K a q) (K.zero :: mulP K p q))) x = _
    rw [ev_D_add, ev_D_mulC, ev_D_cons, ev_mulP, leibniz x q p, ev_D_cons]
    show _ = K.add (K.mul _ (ev K q x)) (K.mul (K.add a (K.mul x (ev K p x))) _)
    lib_ring

end LibPolyD

example : LibPolyD.D LibInt.intR [0, 0, 0, 1] = [0, 0, 3, 0] := by decide

#print axioms LibPolyD.ev_D_cons
#print axioms LibPolyD.leibniz

#print axioms LibPolyD.ev_D_add
#print axioms LibPolyD.ev_D_mulC

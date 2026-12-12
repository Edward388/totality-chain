/-
  ns/Midpoint.lean — T37 cycle 209 (goal G1, step 2): the midpoint enstrophy of a Crank–Nicolson step is controlled
  by the endpoint enstrophies.

  Lean 4 core plus ns/EnstrophyStep (Zw), lib/Gronwall, NSChain, lib/RingTac. For weights w ≥ 0:
      ρ² = Σ w (a′ + a)² ≤ 2 Z′ + 2 Z ,   Z = Σ w a²,  Z′ = Σ w a′²          (midpoint)
  ((x + y)² + (x − y)² = 2x² + 2y²). With EnstrophyStep: Z′ ≤ Z + h(cXρσ − νσ²) and ρ² ≤ 2(Z + Z′).
-/
import ns.EnstrophyStep

namespace Midpoint
open DetChain NSChain LibRing LibCS LibGron EnstrophyStep

variable {R : Type} (K : CRing R) {I : Type}

theorem midpoint (P : Pos K) (w a a' : I → R) (hw : ∀ i, P.nn (w i)) : ∀ l : List I,
    le K P (lsum K (fun i => K.mul (w i) (K.mul (K.add (a' i) (a i)) (K.add (a' i) (a i)))) l)
      (K.add (K.add (Zw K w a' l) (Zw K w a' l)) (K.add (Zw K w a l) (Zw K w a l)))
  | [] => by
    unfold le; show P.nn (sub K (K.add (K.add K.zero K.zero) (K.add K.zero K.zero)) K.zero)
    rw [show sub K (K.add (K.add K.zero K.zero) (K.add K.zero K.zero)) K.zero = K.zero by lib_ring]; exact P.nn_zero
  | i :: l => by
    have ih := midpoint P w a a' hw l
    unfold le at ih ⊢
    show P.nn (sub K (K.add (K.add (K.add (K.mul (w i) (K.mul (a' i) (a' i))) (Zw K w a' l))
        (K.add (K.mul (w i) (K.mul (a' i) (a' i))) (Zw K w a' l)))
        (K.add (K.add (K.mul (w i) (K.mul (a i) (a i))) (Zw K w a l)) (K.add (K.mul (w i) (K.mul (a i) (a i))) (Zw K w a l))))
      (K.add (K.mul (w i) (K.mul (K.add (a' i) (a i)) (K.add (a' i) (a i))))
        (lsum K (fun i => K.mul (w i) (K.mul (K.add (a' i) (a i)) (K.add (a' i) (a i)))) l)))
    have e : sub K (K.add (K.add (K.add (K.mul (w i) (K.mul (a' i) (a' i))) (Zw K w a' l))
        (K.add (K.mul (w i) (K.mul (a' i) (a' i))) (Zw K w a' l)))
        (K.add (K.add (K.mul (w i) (K.mul (a i) (a i))) (Zw K w a l)) (K.add (K.mul (w i) (K.mul (a i) (a i))) (Zw K w a l))))
      (K.add (K.mul (w i) (K.mul (K.add (a' i) (a i)) (K.add (a' i) (a i))))
        (lsum K (fun i => K.mul (w i) (K.mul (K.add (a' i) (a i)) (K.add (a' i) (a i)))) l))
      = K.add (K.mul (w i) (K.mul (sub K (a' i) (a i)) (sub K (a' i) (a i))))
          (sub K (K.add (K.add (Zw K w a' l) (Zw K w a' l)) (K.add (Zw K w a l) (Zw K w a l)))
            (lsum K (fun i => K.mul (w i) (K.mul (K.add (a' i) (a i)) (K.add (a' i) (a i)))) l)) := by lib_ring
    rw [e]; exact P.nn_add _ _ (P.nn_mul _ _ (hw i) (P.nn_sq _)) ih

end Midpoint

#print axioms Midpoint.midpoint

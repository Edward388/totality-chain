/-
  lib/ConeBridge.lean — T46 shared library, cycle 171: existential order (∃ d ≥ 0, x + d = y; totality2 NSChain.Le) ↔ LibGron.le.

    posOfCone nn h0 hadd hmul hsq     LibCS.Pos from the five cone components (pass the fields of NSChain.Cone directly)
    le_of_ex, ex_of_le                (∃ d, nn d ∧ x + d = y) ↔ le K P x y
  in agent2's ns/ files (DyadicSmallGlobal.OrdR etc.): `LibConeB.le_of_ex (posOfCone K C.nn C.nn_zero C.nn_add C.nn_mul C.nn_sq) h`
  turns NSChain.Le into lib's le, so lib theorems and inequality tactics (lib_le_lc, lib_nn_sos) can be used.
  Lean 4 core only, no axioms.
-/
import lib.OField

namespace LibConeB
open DetChain LibRing LibCS LibGron

variable {R : Type} (K : CRing R)

def posOfCone (nn : R → Prop) (h0 : nn K.zero) (hadd : ∀ x y, nn x → nn y → nn (K.add x y))
    (hmul : ∀ x y, nn x → nn y → nn (K.mul x y)) (hsq : ∀ x, nn (K.mul x x)) : Pos K where
  nn := nn
  nn_sq := hsq
  nn_add := hadd
  nn_mul := hmul
  nn_zero := h0

theorem le_of_ex (P : Pos K) {x y : R} (h : ∃ d, P.nn d ∧ K.add x d = y) : le K P x y := by
  obtain ⟨d, hd, e⟩ := h
  unfold le; rw [← e, show sub K (K.add x d) x = d by lib_ring]; exact hd

theorem ex_of_le (P : Pos K) {x y : R} (h : le K P x y) : ∃ d, P.nn d ∧ K.add x d = y :=
  ⟨sub K y x, h, by lib_ring⟩

end LibConeB

#print axioms LibConeB.posOfCone
#print axioms LibConeB.le_of_ex
#print axioms LibConeB.ex_of_le

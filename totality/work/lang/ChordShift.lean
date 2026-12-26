/-
  lang/ChordShift — LGL Shimura step, piece E10 (isomorphisms of curves by translation). The map
      τ_r (x, y) = (x − r, y),  τ_r O = O
  sends the curve (a_2, a_4, a_6) to (a_2 + 3r, a_4 + 2a_2 r + 3r^2, g(r)) (on_sh: g(x) = g'(x − r)) and is a
  homomorphism for the group law lang/ChordGroup.padd over a field datum (sh_add): x-differences, y-sums, chord and
  tangent slopes are unchanged and the third point moves by −r. With lang/ChordScale these are the isomorphisms
  between curves y^2 = x^3 + a_2 x^2 + a_4 x + a_6.
    ptA_eq3, sh, gc_sh, dg_sh, on_sh, sh_add
  Lean 4 core plus lang/ChordGroup; proofs by hand (lib_ring), no axioms.
-/
import lang.ChordGroup

namespace ChordShift

open DetChain LibRing ChordThird ChordPoint ChordRat TangentThird TangentPoint ChordGroup

section
variable {R : Type} (K : CRing R)

theorem ptA_eq3 (a b c d : R) (h1 : a = c) (h2 : b = d) : (Pt.A a b : Pt R) = Pt.A c d := by
  rw [h1, h2]

/-- τ_r. -/
def sh (r : R) : Pt R → Pt R
  | Pt.O => Pt.O
  | Pt.A x y => Pt.A (K.add x (K.neg r)) y

theorem gc_sh (a2 a4 a6 r x : R) : gc K (K.add a2 (K.add r (K.add r r))) (K.add (K.add a4 (K.mul (K.add a2 a2) r)) (K.mul (K.add r (K.add r r)) r)) (gc K a2 a4 a6 r) (K.add x (K.neg r)) = gc K a2 a4 a6 x := by
  unfold gc
  lib_ring

theorem dg_sh (a2 a4 r x : R) : dg K (K.add a2 (K.add r (K.add r r))) (K.add (K.add a4 (K.mul (K.add a2 a2) r)) (K.mul (K.add r (K.add r r)) r)) (K.add x (K.neg r)) = dg K a2 a4 x := by
  unfold dg
  lib_ring

/-- **τ_r maps the curve to the translated curve.** -/
theorem on_sh (a2 a4 a6 r : R) : ∀ P : Pt R, OnC K a2 a4 a6 P → OnC K (K.add a2 (K.add r (K.add r r))) (K.add (K.add a4 (K.mul (K.add a2 a2) r)) (K.mul (K.add r (K.add r r)) r)) (gc K a2 a4 a6 r) (sh K r P)
  | Pt.O, _ => trivial
  | Pt.A x y, h => by
    have h' : K.mul y y = gc K a2 a4 a6 x := h
    show K.mul y y = gc K (K.add a2 (K.add r (K.add r r))) (K.add (K.add a4 (K.mul (K.add a2 a2) r)) (K.mul (K.add r (K.add r r)) r)) (gc K a2 a4 a6 r) (K.add x (K.neg r))
    rw [gc_sh]
    exact h'

/-- **τ_r (P + Q) = τ_r P + τ_r Q.** -/
theorem sh_add (F : FD K) (a2 a4 r : R) :
    ∀ P Q : Pt R, sh K r (padd K F a2 a4 P Q) = padd K F (K.add a2 (K.add r (K.add r r))) (K.add (K.add a4 (K.mul (K.add a2 a2) r)) (K.mul (K.add r (K.add r r)) r)) (sh K r P) (sh K r Q)
  | Pt.O, _ => rfl
  | Pt.A _ _, Pt.O => rfl
  | Pt.A x1 y1, Pt.A x2 y2 => by
    show sh K r (addA K F a2 a4 x1 y1 x2 y2)
      = addA K F (K.add a2 (K.add r (K.add r r))) (K.add (K.add a4 (K.mul (K.add a2 a2) r)) (K.mul (K.add r (K.add r r)) r)) (K.add x1 (K.neg r)) y1 (K.add x2 (K.neg r)) y2
    have ex : K.add (K.add x1 (K.neg r)) (K.neg (K.add x2 (K.neg r))) = K.add x1 (K.neg x2) := by lib_ring
    unfold addA
    rw [ex]
    cases hx : F.isz (K.add x1 (K.neg x2)) with
    | false =>
      unfold chordP
      exact ptA_eq3 _ _ _ _
        (by
          unfold x3 pp
          lib_ring)
        (by
          unfold ySum x3 pp cs
          lib_ring)
    | true =>
      cases hy : F.isz (K.add y1 y2) with
      | true => rfl
      | false =>
        have tl : tslope K (K.add a2 (K.add r (K.add r r))) (K.add (K.add a4 (K.mul (K.add a2 a2) r)) (K.mul (K.add r (K.add r r)) r)) (K.add x1 (K.neg r)) (F.inv (K.add y1 y2))
            = tslope K a2 a4 x1 (F.inv (K.add y1 y2)) := by
          unfold tslope
          rw [dg_sh]
        unfold tanP
        exact ptA_eq3 _ _ _ _
          (by
            rw [tl]
            unfold x3t pp
            lib_ring)
          (by
            rw [tl]
            unfold x3t pp cs
            lib_ring)

end

end ChordShift

#print axioms ChordShift.ptA_eq3
#print axioms ChordShift.sh
#print axioms ChordShift.gc_sh
#print axioms ChordShift.dg_sh
#print axioms ChordShift.on_sh
#print axioms ChordShift.sh_add

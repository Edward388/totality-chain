/-
  lang/ChordScale — LGL Shimura step, piece E10 (isomorphisms of curves by scaling). For a unit u (u v = 1), the map
      φ_u (x, y) = (u^2 x, u^3 y),  φ_u O = O
  sends the curve (a_2, a_4, a_6) to (u^2 a_2, u^4 a_4, u^6 a_6) (on_sc) and is a homomorphism for the group law
  lang/ChordGroup.padd over a field datum (sc_add): chord and tangent slopes scale by u, the zero tests and inverses
  of the x-differences and y-sums are unchanged up to the unit (isz_unit, inv_mul). These are the isomorphisms that
  the j-invariant classifies (lang/WeierC4, lang/LegendreJ).
    ptA_eq2, sc, h2, h3, s3, s4, isz_unit, inv_mul, on_sc, sc_add
  Lean 4 core plus lang/ChordGroup; proofs by hand (lib_ring), no axioms.
-/
import lang.ChordGroup

namespace ChordScale

open DetChain LibRing ChordThird ChordPoint ChordRat TangentThird TangentPoint ChordGroup

section
variable {R : Type} (K : CRing R)

theorem ptA_eq2 (a b c d : R) (h1 : a = c) (h2 : b = d) : (Pt.A a b : Pt R) = Pt.A c d := by
  rw [h1, h2]

/-- φ_u. -/
def sc (u : R) : Pt R → Pt R
  | Pt.O => Pt.O
  | Pt.A x y => Pt.A (K.mul (K.mul u u) x) (K.mul (K.mul u (K.mul u u)) y)

/-- u^2 v^2 = 1. -/
theorem h2 (u v : R) (huv : K.mul u v = K.one) : K.mul (K.mul u u) (K.mul v v) = K.one := by
  have k : K.mul (K.mul u u) (K.mul v v) = (K.mul (K.mul u v) (K.mul (K.mul u v) K.one)) := by lib_ring
  rw [k, huv]
  lib_ring

/-- u^3 v^3 = 1. -/
theorem h3 (u v : R) (huv : K.mul u v = K.one) : K.mul (K.mul u (K.mul u u)) (K.mul v (K.mul v v)) = K.one := by
  have k : K.mul (K.mul u (K.mul u u)) (K.mul v (K.mul v v)) = (K.mul (K.mul u v) (K.mul (K.mul u v) (K.mul (K.mul u v) K.one))) := by lib_ring
  rw [k, huv]
  lib_ring

/-- u^3 v^2 = u. -/
theorem s3 (u v : R) (huv : K.mul u v = K.one) : K.mul (K.mul u (K.mul u u)) (K.mul v v) = u := by
  have k : K.mul (K.mul u (K.mul u u)) (K.mul v v) = K.mul u (K.mul (K.mul u v) (K.mul (K.mul u v) K.one)) := by lib_ring
  rw [k, huv]
  lib_ring

/-- u^4 v^3 = u. -/
theorem s4 (u v : R) (huv : K.mul u v = K.one) : K.mul (K.mul (K.mul u u) (K.mul u u)) (K.mul v (K.mul v v)) = u := by
  have k : K.mul (K.mul (K.mul u u) (K.mul u u)) (K.mul v (K.mul v v)) = K.mul u (K.mul (K.mul u v) (K.mul (K.mul u v) (K.mul (K.mul u v) K.one))) := by lib_ring
  rw [k, huv]
  lib_ring

/-- zero tests are unchanged by a unit factor. -/
theorem isz_unit (F : FD K) (a c ci : R) (hc : K.mul c ci = K.one) : F.isz (K.mul c a) = F.isz a := by
  cases ha : F.isz a with
  | true =>
    have z := F.hz a ha
    exact isz_of_zero K F (K.mul c a) (by rw [z]; lib_ring)
  | false =>
    cases hca : F.isz (K.mul c a) with
    | false => rfl
    | true =>
      have z := F.hz _ hca
      have e : a = K.mul (K.mul c ci) a := by
        rw [hc]
        lib_ring
      have e2 : K.mul (K.mul c ci) a = K.mul ci (K.mul c a) := by lib_ring
      rw [e2, z] at e
      have t := isz_of_zero K F a (by rw [e]; lib_ring)
      rw [ha] at t
      exact Bool.noConfusion t

/-- the inverse of c a is c⁻¹ a⁻¹. -/
theorem inv_mul (F : FD K) (a c ci : R) (hc : K.mul c ci = K.one) (ha : F.isz a = false)
    (hca : F.isz (K.mul c a) = false) : F.inv (K.mul c a) = K.mul ci (F.inv a) := by
  have hi := F.hi a ha
  have hi' := F.hi (K.mul c a) hca
  calc F.inv (K.mul c a) = K.mul (F.inv (K.mul c a)) (K.mul (K.mul c ci) (K.mul (F.inv a) a)) := by
        rw [hc, hi]
        lib_ring
    _ = K.mul (K.mul (F.inv (K.mul c a)) (K.mul c a)) (K.mul ci (F.inv a)) := by lib_ring
    _ = K.mul ci (F.inv a) := by
        rw [hi']
        lib_ring

/-- **φ_u maps the curve to the scaled curve.** -/
theorem on_sc (a2 a4 a6 u : R) : ∀ P : Pt R, OnC K a2 a4 a6 P → OnC K (K.mul (K.mul u u) a2) (K.mul (K.mul (K.mul u u) (K.mul u u)) a4) (K.mul (K.mul (K.mul u (K.mul u u)) (K.mul u (K.mul u u))) a6) (sc K u P)
  | Pt.O, _ => trivial
  | Pt.A x y, h => by
    have h' : K.mul y y = gc K a2 a4 a6 x := h
    show K.mul (K.mul (K.mul u (K.mul u u)) y) (K.mul (K.mul u (K.mul u u)) y) = gc K (K.mul (K.mul u u) a2) (K.mul (K.mul (K.mul u u) (K.mul u u)) a4) (K.mul (K.mul (K.mul u (K.mul u u)) (K.mul u (K.mul u u))) a6) (K.mul (K.mul u u) x)
    have e : K.mul (K.mul (K.mul u (K.mul u u)) y) (K.mul (K.mul u (K.mul u u)) y) = K.mul (K.mul (K.mul u (K.mul u u)) (K.mul u (K.mul u u))) (K.mul y y) := by lib_ring
    rw [e, h']
    unfold gc
    lib_ring

/-- **φ_u (P + Q) = φ_u P + φ_u Q.** -/
theorem sc_add (F : FD K) (a2 a4 u v : R) (huv : K.mul u v = K.one) :
    ∀ P Q : Pt R, sc K u (padd K F a2 a4 P Q) = padd K F (K.mul (K.mul u u) a2) (K.mul (K.mul (K.mul u u) (K.mul u u)) a4) (sc K u P) (sc K u Q)
  | Pt.O, _ => rfl
  | Pt.A _ _, Pt.O => rfl
  | Pt.A x1 y1, Pt.A x2 y2 => by
    show sc K u (addA K F a2 a4 x1 y1 x2 y2)
      = addA K F (K.mul (K.mul u u) a2) (K.mul (K.mul (K.mul u u) (K.mul u u)) a4) (K.mul (K.mul u u) x1) (K.mul (K.mul u (K.mul u u)) y1) (K.mul (K.mul u u) x2) (K.mul (K.mul u (K.mul u u)) y2)
    have ex : K.add (K.mul (K.mul u u) x1) (K.neg (K.mul (K.mul u u) x2)) = K.mul (K.mul u u) (K.add x1 (K.neg x2)) := by lib_ring
    have ey : K.add (K.mul (K.mul u (K.mul u u)) y1) (K.mul (K.mul u (K.mul u u)) y2) = K.mul (K.mul u (K.mul u u)) (K.add y1 y2) := by lib_ring
    have i2 := h2 K u v huv
    have i3 := h3 K u v huv
    unfold addA
    rw [ex, ey, isz_unit K F (K.add x1 (K.neg x2)) (K.mul u u) (K.mul v v) i2, isz_unit K F (K.add y1 y2) (K.mul u (K.mul u u)) (K.mul v (K.mul v v)) i3]
    cases hx : F.isz (K.add x1 (K.neg x2)) with
    | false =>
      have hx' : F.isz (K.mul (K.mul u u) (K.add x1 (K.neg x2))) = false := by
        rw [isz_unit K F (K.add x1 (K.neg x2)) (K.mul u u) (K.mul v v) i2]
        exact hx
      rw [inv_mul K F (K.add x1 (K.neg x2)) (K.mul u u) (K.mul v v) i2 hx hx']
      have sl : slope K (K.mul (K.mul u (K.mul u u)) y1) (K.mul (K.mul u (K.mul u u)) y2) (K.mul (K.mul v v) (F.inv (K.add x1 (K.neg x2))))
          = K.mul u (slope K y1 y2 (F.inv (K.add x1 (K.neg x2)))) := by
        unfold slope
        have k : K.mul (K.add (K.mul (K.mul u (K.mul u u)) y1) (K.neg (K.mul (K.mul u (K.mul u u)) y2))) (K.mul (K.mul v v) (F.inv (K.add x1 (K.neg x2))))
            = K.mul (K.mul (K.mul u (K.mul u u)) (K.mul v v)) (K.mul (K.add y1 (K.neg y2)) (F.inv (K.add x1 (K.neg x2)))) := by lib_ring
        rw [k, s3 K u v huv]
      unfold chordP
      exact ptA_eq2 _ _ _ _
        (by
          rw [sl]
          unfold x3 pp
          lib_ring)
        (by
          unfold ySum
          rw [sl]
          unfold x3 pp cs
          lib_ring)
    | true =>
      cases hy : F.isz (K.add y1 y2) with
      | true => rfl
      | false =>
        have hy' : F.isz (K.mul (K.mul u (K.mul u u)) (K.add y1 y2)) = false := by
          rw [isz_unit K F (K.add y1 y2) (K.mul u (K.mul u u)) (K.mul v (K.mul v v)) i3]
          exact hy
        rw [inv_mul K F (K.add y1 y2) (K.mul u (K.mul u u)) (K.mul v (K.mul v v)) i3 hy hy']
        have tl : tslope K (K.mul (K.mul u u) a2) (K.mul (K.mul (K.mul u u) (K.mul u u)) a4) (K.mul (K.mul u u) x1) (K.mul (K.mul v (K.mul v v)) (F.inv (K.add y1 y2)))
            = K.mul u (tslope K a2 a4 x1 (F.inv (K.add y1 y2))) := by
          unfold tslope
          have k : K.mul (dg K (K.mul (K.mul u u) a2) (K.mul (K.mul (K.mul u u) (K.mul u u)) a4) (K.mul (K.mul u u) x1)) (K.mul (K.mul v (K.mul v v)) (F.inv (K.add y1 y2)))
              = K.mul (K.mul (K.mul (K.mul u u) (K.mul u u)) (K.mul v (K.mul v v))) (K.mul (dg K a2 a4 x1) (F.inv (K.add y1 y2))) := by
            unfold dg
            lib_ring
          rw [k, s4 K u v huv]
        unfold tanP
        exact ptA_eq2 _ _ _ _
          (by
            rw [tl]
            unfold x3t pp
            lib_ring)
          (by
            rw [tl]
            unfold x3t pp cs
            lib_ring)

end

end ChordScale

#print axioms ChordScale.ptA_eq2
#print axioms ChordScale.sc
#print axioms ChordScale.h2
#print axioms ChordScale.h3
#print axioms ChordScale.s3
#print axioms ChordScale.s4
#print axioms ChordScale.isz_unit
#print axioms ChordScale.inv_mul
#print axioms ChordScale.on_sc
#print axioms ChordScale.sc_add

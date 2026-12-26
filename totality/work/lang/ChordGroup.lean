/-
  lang/ChordGroup — LGL Shimura step, piece E10 (the group law with the point at infinity). Over a commutative ring
  with field data FD (a zero test isz, inverses of the elements it calls non-zero, and 1 ≠ 0), the points of
  y^2 = x^3 + a_2 x^2 + a_4 x + a_6 are Pt = O | A x y, with
      −O = O,  −(x, y) = (x, −y);   O + Q = Q,  P + O = P,
      (x_1, y_1) + (x_2, y_2) = chord sum if x_1 ≠ x_2,  O if x_1 = x_2 and y_1 + y_2 = 0,  doubling otherwise.
  Proved: O is neutral (add_O_l, add_O_r), P + (−P) = O (add_neg), −(−P) = P (neg_neg), the sum of two points of the
  curve is on the curve (on_add), and the law is commutative on the curve (add_comm). Associativity in the generic and
  tangent positions is lang/AssocXAff, AssocY, AssocTXAff, AssocTY; the remaining cases are the next pieces.
    FD, isz_of_zero, eq_of_isz, Pt, OnC, pneg, chordP, tanP, addA, padd, add_O_l, add_O_r, add_neg, neg_neg,
    y_eq, on_add, add_comm
  Lean 4 core plus lang/AssocTY (chord and tangent sums, swaps); proofs by hand (lib_ring), no axioms.
-/
import lang.AssocTY

namespace ChordGroup

open DetChain LibRing ChordThird ChordPoint ChordRat ChordHom ChordCancel ChordNeg ChordSym TangentThird TangentPoint
  AssocY AssocTY

section
variable {R : Type} (K : CRing R)

/-- field data: a zero test, inverses of the non-zero elements, 1 ≠ 0. -/
structure FD where
  isz : R → Bool
  inv : R → R
  hz : ∀ a, isz a = true → a = K.zero
  hi : ∀ a, isz a = false → K.mul (inv a) a = K.one
  nt : K.one = K.zero → False

theorem isz_of_zero (F : FD K) (a : R) (h : a = K.zero) : F.isz a = true := by
  cases hb : F.isz a with
  | true => rfl
  | false =>
    have k := F.hi a hb
    rw [h] at k
    have k2 : K.mul (F.inv K.zero) K.zero = K.zero := by lib_ring
    rw [k2] at k
    exact (F.nt k.symm).elim

theorem eq_of_isz (F : FD K) (a b : R) (h : F.isz (K.add a (K.neg b)) = true) : a = b := by
  have k := F.hz _ h
  have e : a = K.add b (K.add a (K.neg b)) := by lib_ring
  rw [e, k]
  lib_ring

/-- points: the point at infinity and affine points. -/
inductive Pt (R : Type) where
  | O : Pt R
  | A : R → R → Pt R

/-- the point lies on the curve. -/
def OnC (a2 a4 a6 : R) : Pt R → Prop
  | Pt.O => True
  | Pt.A x y => K.mul y y = gc K a2 a4 a6 x

def pneg : Pt R → Pt R
  | Pt.O => Pt.O
  | Pt.A x y => Pt.A x (K.neg y)

/-- the chord sum. -/
def chordP (a2 x1 y1 x2 y2 d : R) : Pt R := Pt.A (x3 K (pp K a2 (slope K y1 y2 d)) x1 x2) (ySum K a2 x1 y1 x2 y2 d)

/-- the doubled point. -/
def tanP (a2 a4 x1 y1 e : R) : Pt R :=
  Pt.A (x3t K (pp K a2 (tslope K a2 a4 x1 e)) x1)
    (K.neg (K.add (K.mul (tslope K a2 a4 x1 e) (x3t K (pp K a2 (tslope K a2 a4 x1 e)) x1)) (cs K x1 y1 (tslope K a2 a4 x1 e))))

/-- the sum of two affine points. -/
def addA (F : FD K) (a2 a4 x1 y1 x2 y2 : R) : Pt R :=
  match F.isz (K.add x1 (K.neg x2)) with
  | false => chordP K a2 x1 y1 x2 y2 (F.inv (K.add x1 (K.neg x2)))
  | true =>
    match F.isz (K.add y1 y2) with
    | true => Pt.O
    | false => tanP K a2 a4 x1 y1 (F.inv (K.add y1 y2))

/-- the group law. -/
def padd (F : FD K) (a2 a4 : R) : Pt R → Pt R → Pt R
  | Pt.O, Q => Q
  | Pt.A x y, Pt.O => Pt.A x y
  | Pt.A x1 y1, Pt.A x2 y2 => addA K F a2 a4 x1 y1 x2 y2

theorem add_O_l (F : FD K) (a2 a4 : R) (Q : Pt R) : padd K F a2 a4 Pt.O Q = Q := rfl

theorem add_O_r (F : FD K) (a2 a4 : R) : ∀ P : Pt R, padd K F a2 a4 P Pt.O = P
  | Pt.O => rfl
  | Pt.A _ _ => rfl

/-- **P + (−P) = O.** -/
theorem add_neg (F : FD K) (a2 a4 : R) : ∀ P : Pt R, padd K F a2 a4 P (pneg K P) = Pt.O
  | Pt.O => rfl
  | Pt.A x y => by
    have h1 : F.isz (K.add x (K.neg x)) = true := isz_of_zero K F _ (by lib_ring)
    have h2 : F.isz (K.add y (K.neg y)) = true := isz_of_zero K F _ (by lib_ring)
    show addA K F a2 a4 x y x (K.neg y) = Pt.O
    unfold addA
    rw [h1, h2]

theorem neg_neg : ∀ P : Pt R, pneg K (pneg K P) = P
  | Pt.O => rfl
  | Pt.A x y => by
    show Pt.A x (K.neg (K.neg y)) = Pt.A x y
    rw [nn K y]

/-- two points of the curve with the same x and y_1 + y_2 invertible are equal. -/
theorem y_eq (a2 a4 a6 x y1 y2 s : R) (h1 : K.mul y1 y1 = gc K a2 a4 a6 x) (h2 : K.mul y2 y2 = gc K a2 a4 a6 x)
    (hs : K.mul s (K.add y1 y2) = K.one) : y1 = y2 := by
  have k : y1 = K.add y2 (K.add (K.mul s (K.add (K.mul y1 y1) (K.neg (K.mul y2 y2))))
      (K.mul (K.add y1 (K.neg y2)) (K.add K.one (K.neg (K.mul s (K.add y1 y2)))))) := by lib_ring
  rw [k, h1, h2, hs]
  lib_ring

/-- **the sum of two points of the curve is on the curve.** -/
theorem on_add (F : FD K) (a2 a4 a6 : R) : ∀ P Q : Pt R, OnC K a2 a4 a6 P → OnC K a2 a4 a6 Q →
    OnC K a2 a4 a6 (padd K F a2 a4 P Q)
  | Pt.O, _, _, hQ => hQ
  | Pt.A _ _, Pt.O, hP, _ => hP
  | Pt.A x1 y1, Pt.A x2 y2, hP, hQ => by
    have h1 : K.mul y1 y1 = gc K a2 a4 a6 x1 := hP
    have h2 : K.mul y2 y2 = gc K a2 a4 a6 x2 := hQ
    show OnC K a2 a4 a6 (addA K F a2 a4 x1 y1 x2 y2)
    unfold addA
    cases hx : F.isz (K.add x1 (K.neg x2)) with
    | false =>
      exact sum_on K a2 a4 a6 x1 y1 x2 y2 _ h1 h2 (F.hi _ hx)
    | true =>
      cases hy : F.isz (K.add y1 y2) with
      | true => exact True.intro
      | false =>
        have ex := eq_of_isz K F x1 x2 hx
        rw [← ex] at h2
        have ey := y_eq K a2 a4 a6 x1 y1 y2 _ h1 h2 (F.hi _ hy)
        have he : K.mul (F.inv (K.add y1 y2)) (K.add y1 y1) = K.one := by
          have k := F.hi _ hy
          rw [ey] at k
          rw [ey]
          exact k
        exact neg_on K a2 a4 a6 _ _ (tangent_point K a2 a4 a6 x1 y1 _ h1 he)

/-- **the group law is commutative on the curve.** -/
theorem add_comm (F : FD K) (a2 a4 a6 : R) : ∀ P Q : Pt R, OnC K a2 a4 a6 P → OnC K a2 a4 a6 Q →
    padd K F a2 a4 P Q = padd K F a2 a4 Q P
  | Pt.O, Pt.O, _, _ => rfl
  | Pt.O, Pt.A _ _, _, _ => rfl
  | Pt.A _ _, Pt.O, _, _ => rfl
  | Pt.A x1 y1, Pt.A x2 y2, hP, hQ => by
    have h1 : K.mul y1 y1 = gc K a2 a4 a6 x1 := hP
    have h2 : K.mul y2 y2 = gc K a2 a4 a6 x2 := hQ
    show addA K F a2 a4 x1 y1 x2 y2 = addA K F a2 a4 x2 y2 x1 y1
    unfold addA
    cases hx : F.isz (K.add x1 (K.neg x2)) with
    | false =>
      have hx' : F.isz (K.add x2 (K.neg x1)) = false := by
        cases hb : F.isz (K.add x2 (K.neg x1)) with
        | false => rfl
        | true =>
          have e := eq_of_isz K F x2 x1 hb
          have t : F.isz (K.add x1 (K.neg x2)) = true := isz_of_zero K F _ (by rw [e]; lib_ring)
          rw [hx] at t
          exact Bool.noConfusion t
      rw [hx']
      have hd := F.hi _ hx
      have hd' := F.hi _ hx'
      have inv_eq : F.inv (K.add x2 (K.neg x1)) = K.neg (F.inv (K.add x1 (K.neg x2))) := by
        have k0 : F.inv (K.add x2 (K.neg x1)) = K.add (K.add (K.neg (F.inv (K.add x1 (K.neg x2))))
            (K.mul (F.inv (K.add x2 (K.neg x1))) (K.add K.one (K.neg (K.mul (F.inv (K.add x1 (K.neg x2))) (K.add x1 (K.neg x2)))))))
            (K.mul (F.inv (K.add x1 (K.neg x2))) (K.add K.one (K.neg (K.mul (F.inv (K.add x2 (K.neg x1))) (K.add x2 (K.neg x1)))))) := by
          lib_ring
        rw [k0, hd, hd']
        lib_ring
      show chordP K a2 x1 y1 x2 y2 (F.inv (K.add x1 (K.neg x2))) = chordP K a2 x2 y2 x1 y1 (F.inv (K.add x2 (K.neg x1)))
      rw [inv_eq]
      unfold chordP
      rw [sx K a2 x1 y1 x2 y2 _, sy K a2 x1 y1 x2 y2 _ hd]
    | true =>
      have ex := eq_of_isz K F x1 x2 hx
      have hx' : F.isz (K.add x2 (K.neg x1)) = true := isz_of_zero K F _ (by rw [ex]; lib_ring)
      rw [hx']
      have hyy : K.add y2 y1 = K.add y1 y2 := by lib_ring
      rw [hyy]
      cases hy : F.isz (K.add y1 y2) with
      | true => rfl
      | false =>
        rw [← ex] at h2
        have ey := y_eq K a2 a4 a6 x1 y1 y2 _ h1 h2 (F.hi _ hy)
        rw [← ex, ← ey]

end

end ChordGroup

#print axioms ChordGroup.FD
#print axioms ChordGroup.isz_of_zero
#print axioms ChordGroup.eq_of_isz
#print axioms ChordGroup.Pt
#print axioms ChordGroup.OnC
#print axioms ChordGroup.pneg
#print axioms ChordGroup.chordP
#print axioms ChordGroup.tanP
#print axioms ChordGroup.addA
#print axioms ChordGroup.padd
#print axioms ChordGroup.add_O_l
#print axioms ChordGroup.add_O_r
#print axioms ChordGroup.add_neg
#print axioms ChordGroup.neg_neg
#print axioms ChordGroup.y_eq
#print axioms ChordGroup.on_add
#print axioms ChordGroup.add_comm

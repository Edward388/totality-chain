/-
  stmt/clay/HaarSU2 — T45C-c: the Haar integral of SU(2) in the coordinates of stmt/clay/GaugeGrp, built from the
  exact S^3 moments momS3 of the T45 statement (ym/YMOpen).  The matrix of the unit quaternion (a, b, c, d) is
  [[a + i b, c + i d], [-c + i d, a - i b]], so the eight coordinate variables 0..7 of a 2 x 2 matrix are sent to
  a, b, c, d, -c, d, a, -b (variables 0, 1, 2, 3 of a polynomial in four unknowns), and a monomial
  a^e0 b^e1 c^e2 d^e3 integrates to momS3 e0 e1 e2 e3.  To be proved (T45C-c): HaarOK SU2 haarSU2.
  Lean 4 core only, definitions only, no axioms.
-/
import stmt.clay.GaugeGrp

namespace Open.YangMillsC

open LibRat Open.YangMills

/-- the quaternion coordinates of the eight matrix variables -/
def quatSub (v : Nat) : MP :=
  cond (Nat.beq v 0) (mpV 0) <| cond (Nat.beq v 1) (mpV 1) <| cond (Nat.beq v 2) (mpV 2) <|
  cond (Nat.beq v 3) (mpV 3) <| cond (Nat.beq v 4) (mpNeg (mpV 2)) <| cond (Nat.beq v 5) (mpV 3) <|
  cond (Nat.beq v 6) (mpV 0) <| cond (Nat.beq v 7) (mpNeg (mpV 1)) (mpC zeroQ)

/-- the number of occurrences of variable c in a monomial -/
def cntN (c : Nat) : List Nat → Nat
  | [] => 0
  | v :: r => cond (Nat.beq v c) 1 0 + cntN c r

/-- the S^3 moment of a monomial in the four quaternion coordinates -/
def momMono (m : List Nat) : Q := momS3 (cntN 0 m) (cntN 1 m) (cntN 2 m) (cntN 3 m)

def momP : MP → Q
  | [] => zeroQ
  | (c, m) :: r => addQ (mulQ c (momMono m)) (momP r)

/-- **the Haar integral of SU(2)** on polynomials in the coordinates of a 2 x 2 matrix -/
def haarSU2 (p : MP) : Q := momP (subst quatSub p)

/-- the cell T45C-c (to be proved): haarSU2 is the Haar integral of SU2 in the sense of HaarOK -/
def HaarSU2Cell : Prop := HaarOK SU2 haarSU2

end Open.YangMillsC

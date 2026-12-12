/-
  lang/NFQ — ℚ as a number field ℚ[x]/(x) in the sense of lang/NumField (tool P1a: the base field of P1 and the
  F of LGLAut), and every ℚ[x]/(x − c).
    linZ c          the polynomial x − c
    nfLin c         ℚ[x]/(x − c) (monic, degree 1, irreducible by ZPDeg2.irr_deg1)
    nfQ             ℚ = ℚ[x]/(x)
    nfQ_deg         degZ nfQ.f = 1
  Lean 4 core plus lang/ZPDeg2; proofs by hand (concrete values by rfl), no axioms.
-/
import lang.ZPDeg2

namespace NFQ

open NumField ZPDeg2

/-- x − c. -/
def linZ (c : Int) : ZP := [-c, 1]

theorem lin_trim (c : Int) : trimZ (linZ c) = [-c, 1] := rfl

theorem lin_monic (c : Int) : Monic (linZ c) := rfl

theorem lin_deg (c : Int) : degZ (linZ c) = 1 := rfl

/-- ℚ[x]/(x − c). -/
def nfLin (c : Int) : NF where
  f := linZ c
  monic := lin_monic c
  pos := Nat.le_of_eq (lin_deg c).symm
  irr := irr_deg1 (linZ c) (lin_monic c) (lin_deg c)

/-- ℚ as a number field. -/
def nfQ : NF := nfLin 0

theorem nfQ_deg : degZ nfQ.f = 1 := rfl

end NFQ

#print axioms NFQ.linZ
#print axioms NFQ.lin_trim
#print axioms NFQ.lin_monic
#print axioms NFQ.lin_deg
#print axioms NFQ.nfLin
#print axioms NFQ.nfQ
#print axioms NFQ.nfQ_deg

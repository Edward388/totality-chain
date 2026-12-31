/-
  lang/AssocDbl2X — LGL Shimura step, piece E10 (associativity of the chord law, the position R = 2P of the tangent case,
  x-coordinate, weighted coordinates). For a point P = (x_1, y_1) of y^2 = x^3 + a_2 x^2 + a_4 x + a_6 over any
  commutative ring, with S = 2P, D = 2S (lang/TangentHom), T = P + S and R_2 = P + T (lang/ChordHom), the
  x-coordinates X/W^2 of D = 2P + 2P and R_2 = P + (P + 2P) agree:
      X(D) W(R_2)^2 = X(R_2) W(D)^2                                                             (x_two_two_hom)
  The proof assembles the generated certificate lang/Ad4S, Ad4T, Ad4R, Ad4W, Ad4P, Ad4F (data/assoc/assocd_gen.py),
  with the doublings read through lang/AssocTMirror.
    sX, sY, sW, dX, dY, dW, pX, pY, pW, rX, rY, rW, x_two_two_hom1, x_two_two_hom
  Lean 4 core plus the generated modules and lang/AssocX; proofs by hand (rewriting, lib_ring), no axioms.
-/
import lang.Ad4F
import lang.AssocX

namespace AssocDbl2X

open DetChain LibRing ChordThird ChordPoint ChordHom TangentHom PolyRefl1 PolyRefl2 PolyRefl4 AssocMirror AssocTMirror
  Ad4S Ad4T Ad4R Ad4W Ad4P Ad4F

section
variable {R : Type} (K : CRing R)

/-- S = 2P (weight o). -/
def sX (o a2 a4 x1 y1 : R) : R := dblX K a2 a4 x1 y1 o
def sY (o a2 a4 x1 y1 : R) : R := dblY K a2 a4 x1 y1 o
def sW (o y1 : R) : R := tW K y1 o

/-- D = 2S = 2P + 2P. -/
def dX (o a2 a4 x1 y1 : R) : R := dblX K a2 a4 (sX K o a2 a4 x1 y1) (sY K o a2 a4 x1 y1) (sW K o y1)
def dY (o a2 a4 x1 y1 : R) : R := dblY K a2 a4 (sX K o a2 a4 x1 y1) (sY K o a2 a4 x1 y1) (sW K o y1)
def dW (o a2 a4 x1 y1 : R) : R := tW K (sY K o a2 a4 x1 y1) (sW K o y1)

/-- T = P + S = P + 2P. -/
def pX (o a2 a4 x1 y1 : R) : R := addX K a2 x1 y1 o (sX K o a2 a4 x1 y1) (sY K o a2 a4 x1 y1) (sW K o y1)
def pY (o a2 a4 x1 y1 : R) : R := addY K a2 x1 y1 o (sX K o a2 a4 x1 y1) (sY K o a2 a4 x1 y1) (sW K o y1)
def pW (o a2 a4 x1 y1 : R) : R := hW K o (sW K o y1) (hV K x1 o (sX K o a2 a4 x1 y1) (sW K o y1))

/-- R_2 = P + T = P + (P + 2P). -/
def rX (o a2 a4 x1 y1 : R) : R := addX K a2 x1 y1 o (pX K o a2 a4 x1 y1) (pY K o a2 a4 x1 y1) (pW K o a2 a4 x1 y1)
def rY (o a2 a4 x1 y1 : R) : R := addY K a2 x1 y1 o (pX K o a2 a4 x1 y1) (pY K o a2 a4 x1 y1) (pW K o a2 a4 x1 y1)
def rW (o a2 a4 x1 y1 : R) : R := hW K o (pW K o a2 a4 x1 y1) (hV K x1 o (pX K o a2 a4 x1 y1) (pW K o a2 a4 x1 y1))

theorem x_two_two_hom1 (x1 y1 a2 a4 a6 : R) (h1 : K.mul y1 y1 = gc K a2 a4 a6 x1) :
    K.mul (dX K (ofN K 1) a2 a4 x1 y1) (hsq K (rW K (ofN K 1) a2 a4 x1 y1))
      = K.mul (rX K (ofN K 1) a2 a4 x1 y1) (hsq K (dW K (ofN K 1) a2 a4 x1 y1)) := by
  let E := env9 K x1 K.zero K.zero y1 K.zero K.zero a2 a4 a6
  have hSX : dblX K a2 a4 x1 y1 (ofN K 1) = (AssocX.lv K E litSXp litSXn) :=
    (eval_DblX K E (PL.var 6) (PL.var 7) (PL.var 0) (PL.var 3) (PL.cst 1)).symm.trans (s_SX K E)
  have hSY : dblY K a2 a4 x1 y1 (ofN K 1) = (AssocX.lv K E litSYp litSYn) :=
    (eval_DblY K E (PL.var 6) (PL.var 7) (PL.var 0) (PL.var 3) (PL.cst 1)).symm.trans (s_SY K E)
  have hSW : TangentHom.tW K y1 (ofN K 1) = (AssocX.lv K E litSWp litSWn) :=
    (eval_TW K E (PL.var 3) (PL.cst 1)).symm.trans (s_SW K E)
  have hTX : addX K a2 x1 y1 (ofN K 1) (AssocX.lv K E litSXp litSXn) (AssocX.lv K E litSYp litSYn) (AssocX.lv K E litSWp litSWn) = (AssocX.lv K E litTXp litTXn) := t_TX K E
  have hTY : addY K a2 x1 y1 (ofN K 1) (AssocX.lv K E litSXp litSXn) (AssocX.lv K E litSYp litSYn) (AssocX.lv K E litSWp litSWn) = (AssocX.lv K E litTYp litTYn) := t_TY K E
  have hTW : hW K (ofN K 1) (AssocX.lv K E litSWp litSWn) (hV K x1 (ofN K 1) (AssocX.lv K E litSXp litSXn) (AssocX.lv K E litSWp litSWn)) = (AssocX.lv K E litTWp litTWn) := t_TW K E
  have hDX : dblX K a2 a4 (AssocX.lv K E litSXp litSXn) (AssocX.lv K E litSYp litSYn) (AssocX.lv K E litSWp litSWn) = (AssocX.lv K E litDXp litDXn) :=
    (eval_DblX K E (PL.var 6) (PL.var 7) (PL.add (PL.lit litSXp) (PL.neg (PL.lit litSXn))) (PL.add (PL.lit litSYp) (PL.neg (PL.lit litSYn))) (PL.add (PL.lit litSWp) (PL.neg (PL.lit litSWn)))).symm.trans (t_DX K E)
  have hDW : TangentHom.tW K (AssocX.lv K E litSYp litSYn) (AssocX.lv K E litSWp litSWn) = (AssocX.lv K E litDWp litDWn) :=
    (eval_TW K E (PL.add (PL.lit litSYp) (PL.neg (PL.lit litSYn))) (PL.add (PL.lit litSWp) (PL.neg (PL.lit litSWn)))).symm.trans (t_DW K E)
  have hRX : addX K a2 x1 y1 (ofN K 1) (AssocX.lv K E litTXp litTXn) (AssocX.lv K E litTYp litTYn) (AssocX.lv K E litTWp litTWn) = (AssocX.lv K E litR2Xp litR2Xn) := r_R2X K E
  have hRW : hW K (ofN K 1) (AssocX.lv K E litTWp litTWn) (hV K x1 (ofN K 1) (AssocX.lv K E litTXp litTXn) (AssocX.lv K E litTWp litTWn)) = (AssocX.lv K E litR2Wp litR2Wn) := r_R2W K E
  have hW1 : hsq K (AssocX.lv K E litDWp litDWn) = (AssocX.lv K E litW1sp litW1sn) := q_W1s K E
  have hW2 : hsq K (AssocX.lv K E litR2Wp litR2Wn) = (AssocX.lv K E litW2sp litW2sn) := q_W2s K E
  have hP1 : K.mul (AssocX.lv K E litDXp litDXn) (AssocX.lv K E litW2sp litW2sn) = (AssocX.lv K E litP1p litP1n) := q_P1 K E
  have hP2 : K.mul (AssocX.lv K E litR2Xp litR2Xn) (AssocX.lv K E litW1sp litW1sn) = (AssocX.lv K E litP2p litP2n) := q_P2 K E
  have hD0 : K.mul (AssocX.lv K E litQ0p litQ0n) (K.add (K.mul y1 y1) (K.neg (gc K a2 a4 a6 x1))) = (AssocX.lv K E litD0p litD0n) := q_D0 K E
  have hF : K.add (AssocX.lv K E litP2p litP2n) (AssocX.lv K E litD0p litD0n) = (AssocX.lv K E litP1p litP1n) := q_F K E
  unfold dX dW rX rW pX pY pW sX sY sW
  rw [hSX, hSY, hSW, hTX, hTY, hTW, hDX, hDW, hRX, hRW, hW1, hW2, hP1, hP2, ← hF, ← hD0, h1]
  lib_ring

/-- **x(2P + 2P) = x(P + (P + 2P)) in weighted coordinates.** -/
theorem x_two_two_hom (x1 y1 a2 a4 a6 : R) (h1 : K.mul y1 y1 = gc K a2 a4 a6 x1) :
    K.mul (dX K K.one a2 a4 x1 y1) (hsq K (rW K K.one a2 a4 x1 y1))
      = K.mul (rX K K.one a2 a4 x1 y1) (hsq K (dW K K.one a2 a4 x1 y1)) := by
  have m := x_two_two_hom1 K x1 y1 a2 a4 a6 h1
  rw [AssocX.one_eq K] at m
  exact m

end

end AssocDbl2X

#print axioms AssocDbl2X.sX
#print axioms AssocDbl2X.sY
#print axioms AssocDbl2X.sW
#print axioms AssocDbl2X.dX
#print axioms AssocDbl2X.dY
#print axioms AssocDbl2X.dW
#print axioms AssocDbl2X.pX
#print axioms AssocDbl2X.pY
#print axioms AssocDbl2X.pW
#print axioms AssocDbl2X.rX
#print axioms AssocDbl2X.rY
#print axioms AssocDbl2X.rW
#print axioms AssocDbl2X.x_two_two_hom1
#print axioms AssocDbl2X.x_two_two_hom

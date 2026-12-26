/-
  lang/AssocTX — LGL Shimura step, piece E10 (associativity of the chord law, tangent case, x-coordinate, weighted
  coordinates). For points P_1 = (x_1, y_1), P_3 = (x_3, y_3) of y^2 = x^3 + a_2 x^2 + a_4 x + a_6 over any commutative
  ring, with D = 2 P_1 (lang/TangentHom), T = P_1 + P_3, R_1 = D + P_3, R_2 = P_1 + T (lang/ChordHom), the
  x-coordinates X/W^2 of R_1 and R_2 agree:
      X(R_1) W(R_2)^2 = X(R_2) W(R_1)^2                                                          (assoc_tx_hom)
  The proof assembles the generated certificate (lang/AssocTS, AssocTR, AssocTW, AssocTP1, AssocTP2, AssocTD0, AssocTD2,
  AssocTF1, AssocTF2; data/assoc/assoct_gen.py), with the doubling read through lang/AssocTMirror.
    dX, dY, dW, t1X, t1W, t2X, t2W, assoc_tx_hom1, assoc_tx_hom
  Lean 4 core plus the generated modules and lang/AssocX; proofs by hand (rewriting, lib_ring), no axioms.
-/
import lang.AssocTF2
import lang.AssocX

namespace AssocTX

open DetChain LibRing ChordThird ChordPoint ChordHom TangentHom PolyRefl1 PolyRefl2 PolyRefl4 AssocMirror AssocTMirror
  AssocTS AssocTR AssocTW AssocTP1 AssocTP2 AssocTD0 AssocTD2 AssocTF1 AssocTF2

section
variable {R : Type} (K : CRing R)

/-- D = 2 P_1 (weight o). -/
def dX (o a2 a4 x1 y1 : R) : R := dblX K a2 a4 x1 y1 o
def dY (o a2 a4 x1 y1 : R) : R := dblY K a2 a4 x1 y1 o
def dW (o y1 : R) : R := tW K y1 o

/-- R_1 = 2 P_1 + P_3. -/
def t1X (o a2 a4 x1 y1 x3 y3 : R) : R := addX K a2 (dX K o a2 a4 x1 y1) (dY K o a2 a4 x1 y1) (dW K o y1) x3 y3 o
def t1W (o a2 a4 x1 y1 x3 : R) : R := hW K (dW K o y1) o (hV K (dX K o a2 a4 x1 y1) (dW K o y1) x3 o)

/-- R_2 = P_1 + (P_1 + P_3). -/
def t2X (o a2 x1 y1 x3 y3 : R) : R :=
  addX K a2 x1 y1 o (AssocX.sumX K o a2 x1 y1 x3 y3) (AssocX.sumY K o a2 x1 y1 x3 y3) (AssocX.sumW K o x1 x3)
def t2W (o a2 x1 y1 x3 y3 : R) : R :=
  hW K o (AssocX.sumW K o x1 x3) (hV K x1 o (AssocX.sumX K o a2 x1 y1 x3 y3) (AssocX.sumW K o x1 x3))

theorem assoc_tx_hom1 (x1 x3 y1 y3 a2 a4 a6 : R) (h1 : K.mul y1 y1 = gc K a2 a4 a6 x1)
    (h3 : K.mul y3 y3 = gc K a2 a4 a6 x3) :
    K.mul (t1X K (ofN K 1) a2 a4 x1 y1 x3 y3) (hsq K (t2W K (ofN K 1) a2 x1 y1 x3 y3))
      = K.mul (t2X K (ofN K 1) a2 x1 y1 x3 y3) (hsq K (t1W K (ofN K 1) a2 a4 x1 y1 x3)) := by
  have hSX : dblX K a2 a4 x1 y1 (ofN K 1) = AssocX.lv K (env9 K x1 K.zero x3 y1 K.zero y3 a2 a4 a6) litSXp litSXn :=
    (eval_DblX K (env9 K x1 K.zero x3 y1 K.zero y3 a2 a4 a6) (PL.var 6) (PL.var 7) (PL.var 0) (PL.var 3) (PL.cst 1)).symm.trans (s_SX K (env9 K x1 K.zero x3 y1 K.zero y3 a2 a4 a6))
  have hSY : dblY K a2 a4 x1 y1 (ofN K 1) = AssocX.lv K (env9 K x1 K.zero x3 y1 K.zero y3 a2 a4 a6) litSYp litSYn :=
    (eval_DblY K (env9 K x1 K.zero x3 y1 K.zero y3 a2 a4 a6) (PL.var 6) (PL.var 7) (PL.var 0) (PL.var 3) (PL.cst 1)).symm.trans (s_SY K (env9 K x1 K.zero x3 y1 K.zero y3 a2 a4 a6))
  have hSW : tW K y1 (ofN K 1) = AssocX.lv K (env9 K x1 K.zero x3 y1 K.zero y3 a2 a4 a6) litSWp litSWn :=
    (eval_TW K (env9 K x1 K.zero x3 y1 K.zero y3 a2 a4 a6) (PL.var 3) (PL.cst 1)).symm.trans (s_SW K (env9 K x1 K.zero x3 y1 K.zero y3 a2 a4 a6))
  have hTX : AssocX.sumX K (ofN K 1) a2 x1 y1 x3 y3 = AssocX.lv K (env9 K x1 K.zero x3 y1 K.zero y3 a2 a4 a6) litTXp litTXn := s_TX K (env9 K x1 K.zero x3 y1 K.zero y3 a2 a4 a6)
  have hTY : AssocX.sumY K (ofN K 1) a2 x1 y1 x3 y3 = AssocX.lv K (env9 K x1 K.zero x3 y1 K.zero y3 a2 a4 a6) litTYp litTYn := s_TY K (env9 K x1 K.zero x3 y1 K.zero y3 a2 a4 a6)
  have hTW : AssocX.sumW K (ofN K 1) x1 x3 = AssocX.lv K (env9 K x1 K.zero x3 y1 K.zero y3 a2 a4 a6) litTWp litTWn := s_TW K (env9 K x1 K.zero x3 y1 K.zero y3 a2 a4 a6)
  have hR1X : addX K a2 (AssocX.lv K (env9 K x1 K.zero x3 y1 K.zero y3 a2 a4 a6) litSXp litSXn) (AssocX.lv K (env9 K x1 K.zero x3 y1 K.zero y3 a2 a4 a6) litSYp litSYn) (AssocX.lv K (env9 K x1 K.zero x3 y1 K.zero y3 a2 a4 a6) litSWp litSWn) x3 y3 (ofN K 1) = AssocX.lv K (env9 K x1 K.zero x3 y1 K.zero y3 a2 a4 a6) litR1Xp litR1Xn := r_R1X K (env9 K x1 K.zero x3 y1 K.zero y3 a2 a4 a6)
  have hR1W : hW K (AssocX.lv K (env9 K x1 K.zero x3 y1 K.zero y3 a2 a4 a6) litSWp litSWn) (ofN K 1) (hV K (AssocX.lv K (env9 K x1 K.zero x3 y1 K.zero y3 a2 a4 a6) litSXp litSXn) (AssocX.lv K (env9 K x1 K.zero x3 y1 K.zero y3 a2 a4 a6) litSWp litSWn) x3 (ofN K 1)) = AssocX.lv K (env9 K x1 K.zero x3 y1 K.zero y3 a2 a4 a6) litR1Wp litR1Wn := r_R1W K (env9 K x1 K.zero x3 y1 K.zero y3 a2 a4 a6)
  have hR2X : addX K a2 x1 y1 (ofN K 1) (AssocX.lv K (env9 K x1 K.zero x3 y1 K.zero y3 a2 a4 a6) litTXp litTXn) (AssocX.lv K (env9 K x1 K.zero x3 y1 K.zero y3 a2 a4 a6) litTYp litTYn) (AssocX.lv K (env9 K x1 K.zero x3 y1 K.zero y3 a2 a4 a6) litTWp litTWn) = AssocX.lv K (env9 K x1 K.zero x3 y1 K.zero y3 a2 a4 a6) litR2Xp litR2Xn := r_R2X K (env9 K x1 K.zero x3 y1 K.zero y3 a2 a4 a6)
  have hR2W : hW K (ofN K 1) (AssocX.lv K (env9 K x1 K.zero x3 y1 K.zero y3 a2 a4 a6) litTWp litTWn) (hV K x1 (ofN K 1) (AssocX.lv K (env9 K x1 K.zero x3 y1 K.zero y3 a2 a4 a6) litTXp litTXn) (AssocX.lv K (env9 K x1 K.zero x3 y1 K.zero y3 a2 a4 a6) litTWp litTWn)) = AssocX.lv K (env9 K x1 K.zero x3 y1 K.zero y3 a2 a4 a6) litR2Wp litR2Wn := r_R2W K (env9 K x1 K.zero x3 y1 K.zero y3 a2 a4 a6)
  have hW1 : hsq K (AssocX.lv K (env9 K x1 K.zero x3 y1 K.zero y3 a2 a4 a6) litR1Wp litR1Wn) = AssocX.lv K (env9 K x1 K.zero x3 y1 K.zero y3 a2 a4 a6) litW1sp litW1sn := q_W1s K (env9 K x1 K.zero x3 y1 K.zero y3 a2 a4 a6)
  have hW2 : hsq K (AssocX.lv K (env9 K x1 K.zero x3 y1 K.zero y3 a2 a4 a6) litR2Wp litR2Wn) = AssocX.lv K (env9 K x1 K.zero x3 y1 K.zero y3 a2 a4 a6) litW2sp litW2sn := q_W2s K (env9 K x1 K.zero x3 y1 K.zero y3 a2 a4 a6)
  have hP1 : K.mul (AssocX.lv K (env9 K x1 K.zero x3 y1 K.zero y3 a2 a4 a6) litR1Xp litR1Xn) (AssocX.lv K (env9 K x1 K.zero x3 y1 K.zero y3 a2 a4 a6) litW2sp litW2sn) = AssocX.lv K (env9 K x1 K.zero x3 y1 K.zero y3 a2 a4 a6) litP1p litP1n := q_P1 K (env9 K x1 K.zero x3 y1 K.zero y3 a2 a4 a6)
  have hP2 : K.mul (AssocX.lv K (env9 K x1 K.zero x3 y1 K.zero y3 a2 a4 a6) litR2Xp litR2Xn) (AssocX.lv K (env9 K x1 K.zero x3 y1 K.zero y3 a2 a4 a6) litW1sp litW1sn) = AssocX.lv K (env9 K x1 K.zero x3 y1 K.zero y3 a2 a4 a6) litP2p litP2n := q_P2 K (env9 K x1 K.zero x3 y1 K.zero y3 a2 a4 a6)
  have hD0 : K.mul (AssocX.lv K (env9 K x1 K.zero x3 y1 K.zero y3 a2 a4 a6) litQ0p litQ0n) (K.add (K.mul y1 y1) (K.neg (gc K a2 a4 a6 x1))) = AssocX.lv K (env9 K x1 K.zero x3 y1 K.zero y3 a2 a4 a6) litD0p litD0n := q_D0 K (env9 K x1 K.zero x3 y1 K.zero y3 a2 a4 a6)
  have hD2 : K.mul (AssocX.lv K (env9 K x1 K.zero x3 y1 K.zero y3 a2 a4 a6) litQ2p litQ2n) (K.add (K.mul y3 y3) (K.neg (gc K a2 a4 a6 x3))) = AssocX.lv K (env9 K x1 K.zero x3 y1 K.zero y3 a2 a4 a6) litD2p litD2n := q_D2 K (env9 K x1 K.zero x3 y1 K.zero y3 a2 a4 a6)
  have hF1 : K.add (AssocX.lv K (env9 K x1 K.zero x3 y1 K.zero y3 a2 a4 a6) litP2p litP2n) (AssocX.lv K (env9 K x1 K.zero x3 y1 K.zero y3 a2 a4 a6) litD0p litD0n) = AssocX.lv K (env9 K x1 K.zero x3 y1 K.zero y3 a2 a4 a6) litE1p litE1n := q_F1 K (env9 K x1 K.zero x3 y1 K.zero y3 a2 a4 a6)
  have hF2 : K.add (AssocX.lv K (env9 K x1 K.zero x3 y1 K.zero y3 a2 a4 a6) litE1p litE1n) (AssocX.lv K (env9 K x1 K.zero x3 y1 K.zero y3 a2 a4 a6) litD2p litD2n) = AssocX.lv K (env9 K x1 K.zero x3 y1 K.zero y3 a2 a4 a6) litP1p litP1n := q_F2 K (env9 K x1 K.zero x3 y1 K.zero y3 a2 a4 a6)
  unfold t1X t1W t2X t2W dX dY dW
  rw [hSX, hSY, hSW, hTX, hTY, hTW, hR1X, hR1W, hR2X, hR2W, hW1, hW2, hP1, hP2, ← hF2, ← hF1, ← hD0, ← hD2, h1, h3]
  lib_ring

/-- **x-associativity of the chord law, tangent case, in weighted coordinates.** -/
theorem assoc_tx_hom (x1 x3 y1 y3 a2 a4 a6 : R) (h1 : K.mul y1 y1 = gc K a2 a4 a6 x1)
    (h3 : K.mul y3 y3 = gc K a2 a4 a6 x3) :
    K.mul (t1X K K.one a2 a4 x1 y1 x3 y3) (hsq K (t2W K K.one a2 x1 y1 x3 y3))
      = K.mul (t2X K K.one a2 x1 y1 x3 y3) (hsq K (t1W K K.one a2 a4 x1 y1 x3)) := by
  have m := assoc_tx_hom1 K x1 x3 y1 y3 a2 a4 a6 h1 h3
  rw [AssocX.one_eq K] at m
  exact m

end

end AssocTX

#print axioms AssocTX.dX
#print axioms AssocTX.dY
#print axioms AssocTX.dW
#print axioms AssocTX.t1X
#print axioms AssocTX.t1W
#print axioms AssocTX.t2X
#print axioms AssocTX.t2W
#print axioms AssocTX.assoc_tx_hom1
#print axioms AssocTX.assoc_tx_hom

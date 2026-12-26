/-
  lang/AssocDbl2Y — LGL Shimura step, piece E10 (associativity of the chord law, the position R = 2P of the tangent case,
  y-coordinate, weighted coordinates). With S = 2P, D = 2S, T = P + S, R_2 = P + T as in lang/AssocDbl2X, the
  y-coordinates Y/W^3 of D = 2P + 2P and R_2 = P + (P + 2P) agree, with no use of the curve equation:
      Y(D) W(R_2)^3 = Y(R_2) W(D)^3                                                             (y_two_two_hom)
  The proof assembles the generated certificate lang/Ad4Y1, Ad4Y2, Ad4Y3, Ad4YAC, Ad4YBC, Ad4YAP0-7, Ad4YBP0-5, Ad4YF
  (data/assoc/assocd_gen.py, split through lang/AddYCongr and lang/PLCongr).
    y_two_two_hom1, y_two_two_hom
  Lean 4 core plus the generated modules and lang/AssocDbl2X; proofs by hand (rewriting), no axioms.
-/
import lang.Ad4YF
import lang.AssocDbl2X

namespace AssocDbl2Y

open DetChain LibRing ChordThird ChordPoint ChordHom TangentHom PolyRefl1 PolyRefl2 PolyRefl4 AssocMirror AssocTMirror
  Ad4S Ad4T Ad4R Ad4Y1 Ad4Y2 Ad4Y3 Ad4YF AssocDbl2X

section
variable {R : Type} (K : CRing R)

theorem y_two_two_hom1 (x1 y1 a2 a4 a6 : R) :
    K.mul (dY K (ofN K 1) a2 a4 x1 y1) (hcube K (rW K (ofN K 1) a2 a4 x1 y1))
      = K.mul (rY K (ofN K 1) a2 a4 x1 y1) (hcube K (dW K (ofN K 1) a2 a4 x1 y1)) := by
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
  have hDY : dblY K a2 a4 (AssocX.lv K E litSXp litSXn) (AssocX.lv K E litSYp litSYn) (AssocX.lv K E litSWp litSWn) = (AssocX.lv K E litDYp litDYn) :=
    (eval_DblY K E (PL.var 6) (PL.var 7) (PL.add (PL.lit litSXp) (PL.neg (PL.lit litSXn))) (PL.add (PL.lit litSYp) (PL.neg (PL.lit litSYn))) (PL.add (PL.lit litSWp) (PL.neg (PL.lit litSWn)))).symm.trans (y_DY K E)
  have hDW : TangentHom.tW K (AssocX.lv K E litSYp litSYn) (AssocX.lv K E litSWp litSWn) = (AssocX.lv K E litDWp litDWn) :=
    (eval_TW K E (PL.add (PL.lit litSYp) (PL.neg (PL.lit litSYn))) (PL.add (PL.lit litSWp) (PL.neg (PL.lit litSWn)))).symm.trans (t_DW K E)
  have hRY : addY K a2 x1 y1 (ofN K 1) (AssocX.lv K E litTXp litTXn) (AssocX.lv K E litTYp litTYn) (AssocX.lv K E litTWp litTWn) = (AssocX.lv K E litR2Yp litR2Yn) := y_R2Y K E
  have hRW : hW K (ofN K 1) (AssocX.lv K E litTWp litTWn) (hV K x1 (ofN K 1) (AssocX.lv K E litTXp litTXn) (AssocX.lv K E litTWp litTWn)) = (AssocX.lv K E litR2Wp litR2Wn) := r_R2W K E
  have hWD : hcube K (AssocX.lv K E litDWp litDWn) = (AssocX.lv K E litWD3p litWD3n) := y_WD3 K E
  have hWR : hcube K (AssocX.lv K E litR2Wp litR2Wn) = (AssocX.lv K E litWR3p litWR3n) := y_WR3 K E
  have hC : K.mul (AssocX.lv K E litDYp litDYn) (AssocX.lv K E litWR3p litWR3n) = K.mul (AssocX.lv K E litR2Yp litR2Yn) (AssocX.lv K E litWD3p litWD3n) := y_cross K E
  unfold dY dW rY rW pX pY pW sX sY sW
  rw [hSX, hSY, hSW, hTX, hTY, hTW, hDY, hDW, hRY, hRW, hWD, hWR]
  exact hC

/-- **y(2P + 2P) = y(P + (P + 2P)) in weighted coordinates.** -/
theorem y_two_two_hom (x1 y1 a2 a4 : R) :
    K.mul (dY K K.one a2 a4 x1 y1) (hcube K (rW K K.one a2 a4 x1 y1))
      = K.mul (rY K K.one a2 a4 x1 y1) (hcube K (dW K K.one a2 a4 x1 y1)) := by
  have m := y_two_two_hom1 K x1 y1 a2 a4 K.zero
  rw [AssocX.one_eq K] at m
  exact m

end

end AssocDbl2Y

#print axioms AssocDbl2Y.y_two_two_hom1
#print axioms AssocDbl2Y.y_two_two_hom

/-
  lang/AssocX — LGL Shimura step, piece E10 (associativity of the chord law, x-coordinate, weighted coordinates).
  For three points P_i = (x_i, y_i) of y^2 = x^3 + a_2 x^2 + a_4 x + a_6 over any commutative ring, with the sums
  S = P_1 + P_2, T = P_2 + P_3, R_1 = S + P_3, R_2 = P_1 + T formed by the division-free weighted formulas of
  lang/ChordHom (r1X, r1W, r2X, r2W), the x-coordinates X/W^2 of R_1 and R_2 agree:
      X(R_1) W(R_2)^2 = X(R_2) W(R_1)^2                                                           (assoc_x_hom)
  The proof assembles the generated certificate (lang/AssocS, AssocR, AssocW, AssocP1, AssocP2, AssocD0–D2, AssocF1–F3;
  data/assoc/assoc_gen.py): X(R_1) W(R_2)^2 − X(R_2) W(R_1)^2 = Σ Q_i (y_i^2 − f(x_i)), 5,752 terms.
    sumX, sumY, sumW, r1X, r1W, r2X, r2W, lv, one_eq, assoc_x_hom1, assoc_x_hom
  Lean 4 core plus the generated modules; proofs by hand (rewriting, lib_ring), no axioms.
-/
import lang.AssocF3

namespace AssocX

open DetChain LibRing ChordThird ChordPoint ChordHom PolyRefl1 PolyRefl2 PolyRefl4 AssocMirror AssocS AssocR AssocW
  AssocP1 AssocP2 AssocD0 AssocD1 AssocD2 AssocF1 AssocF2 AssocF3

section
variable {R : Type} (K : CRing R)

/-- P_1 + P_2 for affine points (weight o). -/
def sumX (o a2 x1 y1 x2 y2 : R) : R := addX K a2 x1 y1 o x2 y2 o
def sumY (o a2 x1 y1 x2 y2 : R) : R := addY K a2 x1 y1 o x2 y2 o
def sumW (o x1 x2 : R) : R := hW K o o (hV K x1 o x2 o)

/-- R_1 = (P_1 + P_2) + P_3. -/
def r1X (o a2 x1 y1 x2 y2 x3 y3 : R) : R :=
  addX K a2 (sumX K o a2 x1 y1 x2 y2) (sumY K o a2 x1 y1 x2 y2) (sumW K o x1 x2) x3 y3 o
def r1W (o a2 x1 y1 x2 y2 x3 : R) : R :=
  hW K (sumW K o x1 x2) o (hV K (sumX K o a2 x1 y1 x2 y2) (sumW K o x1 x2) x3 o)

/-- R_2 = P_1 + (P_2 + P_3). -/
def r2X (o a2 x1 y1 x2 y2 x3 y3 : R) : R :=
  addX K a2 x1 y1 o (sumX K o a2 x2 y2 x3 y3) (sumY K o a2 x2 y2 x3 y3) (sumW K o x2 x3)
def r2W (o a2 x1 x2 y2 x3 y3 : R) : R :=
  hW K o (sumW K o x2 x3) (hV K x1 o (sumX K o a2 x2 y2 x3 y3) (sumW K o x2 x3))

/-- the value of a signed literal. -/
def lv (env : Nat → R) (p n : List (Nat × List Nat)) : R := evalL K env (PL.add (PL.lit p) (PL.neg (PL.lit n)))

theorem one_eq : ofN K 1 = K.one := by
  show K.add K.zero K.one = K.one
  lib_ring

theorem assoc_x_hom1 (x1 x2 x3 y1 y2 y3 a2 a4 a6 : R) (h1 : K.mul y1 y1 = gc K a2 a4 a6 x1)
    (h2 : K.mul y2 y2 = gc K a2 a4 a6 x2) (h3 : K.mul y3 y3 = gc K a2 a4 a6 x3) :
    K.mul (r1X K (ofN K 1) a2 x1 y1 x2 y2 x3 y3) (hsq K (r2W K (ofN K 1) a2 x1 x2 y2 x3 y3))
      = K.mul (r2X K (ofN K 1) a2 x1 y1 x2 y2 x3 y3) (hsq K (r1W K (ofN K 1) a2 x1 y1 x2 y2 x3)) := by
  have hSX : sumX K (ofN K 1) a2 x1 y1 x2 y2 = lv K (env9 K x1 x2 x3 y1 y2 y3 a2 a4 a6) litSXp litSXn := s_SX K (env9 K x1 x2 x3 y1 y2 y3 a2 a4 a6)
  have hSY : sumY K (ofN K 1) a2 x1 y1 x2 y2 = lv K (env9 K x1 x2 x3 y1 y2 y3 a2 a4 a6) litSYp litSYn := s_SY K (env9 K x1 x2 x3 y1 y2 y3 a2 a4 a6)
  have hSW : sumW K (ofN K 1) x1 x2 = lv K (env9 K x1 x2 x3 y1 y2 y3 a2 a4 a6) litSWp litSWn := s_SW K (env9 K x1 x2 x3 y1 y2 y3 a2 a4 a6)
  have hTX : sumX K (ofN K 1) a2 x2 y2 x3 y3 = lv K (env9 K x1 x2 x3 y1 y2 y3 a2 a4 a6) litTXp litTXn := s_TX K (env9 K x1 x2 x3 y1 y2 y3 a2 a4 a6)
  have hTY : sumY K (ofN K 1) a2 x2 y2 x3 y3 = lv K (env9 K x1 x2 x3 y1 y2 y3 a2 a4 a6) litTYp litTYn := s_TY K (env9 K x1 x2 x3 y1 y2 y3 a2 a4 a6)
  have hTW : sumW K (ofN K 1) x2 x3 = lv K (env9 K x1 x2 x3 y1 y2 y3 a2 a4 a6) litTWp litTWn := s_TW K (env9 K x1 x2 x3 y1 y2 y3 a2 a4 a6)
  have hR1X : addX K a2 (lv K (env9 K x1 x2 x3 y1 y2 y3 a2 a4 a6) litSXp litSXn) (lv K (env9 K x1 x2 x3 y1 y2 y3 a2 a4 a6) litSYp litSYn) (lv K (env9 K x1 x2 x3 y1 y2 y3 a2 a4 a6) litSWp litSWn) x3 y3 (ofN K 1) = lv K (env9 K x1 x2 x3 y1 y2 y3 a2 a4 a6) litR1Xp litR1Xn := r_R1X K (env9 K x1 x2 x3 y1 y2 y3 a2 a4 a6)
  have hR1W : hW K (lv K (env9 K x1 x2 x3 y1 y2 y3 a2 a4 a6) litSWp litSWn) (ofN K 1) (hV K (lv K (env9 K x1 x2 x3 y1 y2 y3 a2 a4 a6) litSXp litSXn) (lv K (env9 K x1 x2 x3 y1 y2 y3 a2 a4 a6) litSWp litSWn) x3 (ofN K 1)) = lv K (env9 K x1 x2 x3 y1 y2 y3 a2 a4 a6) litR1Wp litR1Wn := r_R1W K (env9 K x1 x2 x3 y1 y2 y3 a2 a4 a6)
  have hR2X : addX K a2 x1 y1 (ofN K 1) (lv K (env9 K x1 x2 x3 y1 y2 y3 a2 a4 a6) litTXp litTXn) (lv K (env9 K x1 x2 x3 y1 y2 y3 a2 a4 a6) litTYp litTYn) (lv K (env9 K x1 x2 x3 y1 y2 y3 a2 a4 a6) litTWp litTWn) = lv K (env9 K x1 x2 x3 y1 y2 y3 a2 a4 a6) litR2Xp litR2Xn := r_R2X K (env9 K x1 x2 x3 y1 y2 y3 a2 a4 a6)
  have hR2W : hW K (ofN K 1) (lv K (env9 K x1 x2 x3 y1 y2 y3 a2 a4 a6) litTWp litTWn) (hV K x1 (ofN K 1) (lv K (env9 K x1 x2 x3 y1 y2 y3 a2 a4 a6) litTXp litTXn) (lv K (env9 K x1 x2 x3 y1 y2 y3 a2 a4 a6) litTWp litTWn)) = lv K (env9 K x1 x2 x3 y1 y2 y3 a2 a4 a6) litR2Wp litR2Wn := r_R2W K (env9 K x1 x2 x3 y1 y2 y3 a2 a4 a6)
  have hW1 : hsq K (lv K (env9 K x1 x2 x3 y1 y2 y3 a2 a4 a6) litR1Wp litR1Wn) = lv K (env9 K x1 x2 x3 y1 y2 y3 a2 a4 a6) litW1sp litW1sn := q_W1s K (env9 K x1 x2 x3 y1 y2 y3 a2 a4 a6)
  have hW2 : hsq K (lv K (env9 K x1 x2 x3 y1 y2 y3 a2 a4 a6) litR2Wp litR2Wn) = lv K (env9 K x1 x2 x3 y1 y2 y3 a2 a4 a6) litW2sp litW2sn := q_W2s K (env9 K x1 x2 x3 y1 y2 y3 a2 a4 a6)
  have hP1 : K.mul (lv K (env9 K x1 x2 x3 y1 y2 y3 a2 a4 a6) litR1Xp litR1Xn) (lv K (env9 K x1 x2 x3 y1 y2 y3 a2 a4 a6) litW2sp litW2sn) = lv K (env9 K x1 x2 x3 y1 y2 y3 a2 a4 a6) litP1p litP1n := q_P1 K (env9 K x1 x2 x3 y1 y2 y3 a2 a4 a6)
  have hP2 : K.mul (lv K (env9 K x1 x2 x3 y1 y2 y3 a2 a4 a6) litR2Xp litR2Xn) (lv K (env9 K x1 x2 x3 y1 y2 y3 a2 a4 a6) litW1sp litW1sn) = lv K (env9 K x1 x2 x3 y1 y2 y3 a2 a4 a6) litP2p litP2n := q_P2 K (env9 K x1 x2 x3 y1 y2 y3 a2 a4 a6)
  have hD0 : K.mul (lv K (env9 K x1 x2 x3 y1 y2 y3 a2 a4 a6) litQ0p litQ0n) (K.add (K.mul y1 y1) (K.neg (gc K a2 a4 a6 x1))) = lv K (env9 K x1 x2 x3 y1 y2 y3 a2 a4 a6) litD0p litD0n := q_D0 K (env9 K x1 x2 x3 y1 y2 y3 a2 a4 a6)
  have hD1 : K.mul (lv K (env9 K x1 x2 x3 y1 y2 y3 a2 a4 a6) litQ1p litQ1n) (K.add (K.mul y2 y2) (K.neg (gc K a2 a4 a6 x2))) = lv K (env9 K x1 x2 x3 y1 y2 y3 a2 a4 a6) litD1p litD1n := q_D1 K (env9 K x1 x2 x3 y1 y2 y3 a2 a4 a6)
  have hD2 : K.mul (lv K (env9 K x1 x2 x3 y1 y2 y3 a2 a4 a6) litQ2p litQ2n) (K.add (K.mul y3 y3) (K.neg (gc K a2 a4 a6 x3))) = lv K (env9 K x1 x2 x3 y1 y2 y3 a2 a4 a6) litD2p litD2n := q_D2 K (env9 K x1 x2 x3 y1 y2 y3 a2 a4 a6)
  have hF1 : K.add (lv K (env9 K x1 x2 x3 y1 y2 y3 a2 a4 a6) litP2p litP2n) (lv K (env9 K x1 x2 x3 y1 y2 y3 a2 a4 a6) litD0p litD0n) = lv K (env9 K x1 x2 x3 y1 y2 y3 a2 a4 a6) litE1p litE1n := q_F1 K (env9 K x1 x2 x3 y1 y2 y3 a2 a4 a6)
  have hF2 : K.add (lv K (env9 K x1 x2 x3 y1 y2 y3 a2 a4 a6) litE1p litE1n) (lv K (env9 K x1 x2 x3 y1 y2 y3 a2 a4 a6) litD1p litD1n) = lv K (env9 K x1 x2 x3 y1 y2 y3 a2 a4 a6) litE2p litE2n := q_F2 K (env9 K x1 x2 x3 y1 y2 y3 a2 a4 a6)
  have hF3 : K.add (lv K (env9 K x1 x2 x3 y1 y2 y3 a2 a4 a6) litE2p litE2n) (lv K (env9 K x1 x2 x3 y1 y2 y3 a2 a4 a6) litD2p litD2n) = lv K (env9 K x1 x2 x3 y1 y2 y3 a2 a4 a6) litP1p litP1n := q_F3 K (env9 K x1 x2 x3 y1 y2 y3 a2 a4 a6)
  unfold r1X r1W r2X r2W
  rw [hSX, hSY, hSW, hTX, hTY, hTW, hR1X, hR1W, hR2X, hR2W, hW1, hW2, hP1, hP2, ← hF3, ← hF2, ← hF1, ← hD0, ← hD1, ← hD2, h1, h2, h3]
  lib_ring

/-- **x-associativity of the chord law in weighted coordinates.** -/
theorem assoc_x_hom (x1 x2 x3 y1 y2 y3 a2 a4 a6 : R) (h1 : K.mul y1 y1 = gc K a2 a4 a6 x1)
    (h2 : K.mul y2 y2 = gc K a2 a4 a6 x2) (h3 : K.mul y3 y3 = gc K a2 a4 a6 x3) :
    K.mul (r1X K K.one a2 x1 y1 x2 y2 x3 y3) (hsq K (r2W K K.one a2 x1 x2 y2 x3 y3))
      = K.mul (r2X K K.one a2 x1 y1 x2 y2 x3 y3) (hsq K (r1W K K.one a2 x1 y1 x2 y2 x3)) := by
  have m := assoc_x_hom1 K x1 x2 x3 y1 y2 y3 a2 a4 a6 h1 h2 h3
  rw [one_eq K] at m
  exact m

end

end AssocX

#print axioms AssocX.sumX
#print axioms AssocX.sumY
#print axioms AssocX.sumW
#print axioms AssocX.r1X
#print axioms AssocX.r1W
#print axioms AssocX.r2X
#print axioms AssocX.r2W
#print axioms AssocX.lv
#print axioms AssocX.one_eq
#print axioms AssocX.assoc_x_hom1
#print axioms AssocX.assoc_x_hom

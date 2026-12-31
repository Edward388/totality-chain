/-
  lang/AssocYHom — LGL Shimura step, piece E10 (associativity of the chord law, y-coordinate, weighted coordinates).
  For three points P_i = (x_i, y_i) of y^2 = x^3 + a_2 x^2 + a_4 x + a_6 over any commutative ring, with
  R_1 = (P_1 + P_2) + P_3 and R_2 = P_1 + (P_2 + P_3) formed by the division-free weighted formulas of lang/ChordHom,
  the y-coordinates Y/W^3 of R_1 and R_2 agree:
      Y(R_1) W(R_2)^3 = Y(R_2) W(R_1)^3                                                           (assoc_y_hom)
  The proof assembles the generated certificate in lang/gen/assoc_y (193 modules, data/assoc/assoc_y_gen.py):
  Y(R_1) W(R_2)^3 − Y(R_2) W(R_1)^3 = Σ Q_i (y_i^2 − f(x_i)), 48,192 terms, Q_i with 51,337, 44,606 and 22,192 terms.
  No hypothesis on the points beyond lying on the curve.
    r1Y, r2Y, assoc_y_hom1, assoc_y_hom
  Lean 4 core plus lang/AssocX and the generated modules; proofs by hand (rewriting, lib_ring), no axioms.
-/
import lang.AssocX
import lang.gen.assoc_y.AYSum

namespace AssocYHom

open DetChain LibRing ChordThird ChordPoint ChordHom PolyRefl1 PolyRefl2 PolyRefl4 PolySum PolySumPL AssocMirror AssocS AssocR
  AssocX AYW AYR1 AYR2 AYTab AYSum

section
variable {R : Type} (K : CRing R)

/-- Y of R_1 = (P_1 + P_2) + P_3. -/
def r1Y (o a2 x1 y1 x2 y2 x3 y3 : R) : R :=
  addY K a2 (sumX K o a2 x1 y1 x2 y2) (sumY K o a2 x1 y1 x2 y2) (sumW K o x1 x2) x3 y3 o

/-- Y of R_2 = P_1 + (P_2 + P_3). -/
def r2Y (o a2 x1 y1 x2 y2 x3 y3 : R) : R :=
  addY K a2 x1 y1 o (sumX K o a2 x2 y2 x3 y3) (sumY K o a2 x2 y2 x3 y3) (sumW K o x2 x3)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem assoc_y_hom1 (x1 x2 x3 y1 y2 y3 a2 a4 a6 : R) (h1 : K.mul y1 y1 = gc K a2 a4 a6 x1)
    (h2 : K.mul y2 y2 = gc K a2 a4 a6 x2) (h3 : K.mul y3 y3 = gc K a2 a4 a6 x3) :
    K.mul (r1Y K (ofN K 1) a2 x1 y1 x2 y2 x3 y3) (hcube K (r2W K (ofN K 1) a2 x1 x2 y2 x3 y3))
      = K.mul (r2Y K (ofN K 1) a2 x1 y1 x2 y2 x3 y3) (hcube K (r1W K (ofN K 1) a2 x1 y1 x2 y2 x3)) := by
  have hSX : sumX K (ofN K 1) a2 x1 y1 x2 y2 = (lv K (env9 K x1 x2 x3 y1 y2 y3 a2 a4 a6) litSXp litSXn) := s_SX K (env9 K x1 x2 x3 y1 y2 y3 a2 a4 a6)
  have hSY : sumY K (ofN K 1) a2 x1 y1 x2 y2 = (lv K (env9 K x1 x2 x3 y1 y2 y3 a2 a4 a6) litSYp litSYn) := s_SY K (env9 K x1 x2 x3 y1 y2 y3 a2 a4 a6)
  have hSW : sumW K (ofN K 1) x1 x2 = (lv K (env9 K x1 x2 x3 y1 y2 y3 a2 a4 a6) litSWp litSWn) := s_SW K (env9 K x1 x2 x3 y1 y2 y3 a2 a4 a6)
  have hTX : sumX K (ofN K 1) a2 x2 y2 x3 y3 = (lv K (env9 K x1 x2 x3 y1 y2 y3 a2 a4 a6) litTXp litTXn) := s_TX K (env9 K x1 x2 x3 y1 y2 y3 a2 a4 a6)
  have hTY : sumY K (ofN K 1) a2 x2 y2 x3 y3 = (lv K (env9 K x1 x2 x3 y1 y2 y3 a2 a4 a6) litTYp litTYn) := s_TY K (env9 K x1 x2 x3 y1 y2 y3 a2 a4 a6)
  have hTW : sumW K (ofN K 1) x2 x3 = (lv K (env9 K x1 x2 x3 y1 y2 y3 a2 a4 a6) litTWp litTWn) := s_TW K (env9 K x1 x2 x3 y1 y2 y3 a2 a4 a6)
  have hR1W : hW K (lv K (env9 K x1 x2 x3 y1 y2 y3 a2 a4 a6) litSWp litSWn) (ofN K 1) (hV K (lv K (env9 K x1 x2 x3 y1 y2 y3 a2 a4 a6) litSXp litSXn) (lv K (env9 K x1 x2 x3 y1 y2 y3 a2 a4 a6) litSWp litSWn) x3 (ofN K 1)) = (lv K (env9 K x1 x2 x3 y1 y2 y3 a2 a4 a6) litR1Wp litR1Wn) := r_R1W K (env9 K x1 x2 x3 y1 y2 y3 a2 a4 a6)
  have hR2W : hW K (ofN K 1) (lv K (env9 K x1 x2 x3 y1 y2 y3 a2 a4 a6) litTWp litTWn) (hV K x1 (ofN K 1) (lv K (env9 K x1 x2 x3 y1 y2 y3 a2 a4 a6) litTXp litTXn) (lv K (env9 K x1 x2 x3 y1 y2 y3 a2 a4 a6) litTWp litTWn)) = (lv K (env9 K x1 x2 x3 y1 y2 y3 a2 a4 a6) litR2Wp litR2Wn) := r_R2W K (env9 K x1 x2 x3 y1 y2 y3 a2 a4 a6)
  have hW1c : hcube K (lv K (env9 K x1 x2 x3 y1 y2 y3 a2 a4 a6) litR1Wp litR1Wn) = (lv K (env9 K x1 x2 x3 y1 y2 y3 a2 a4 a6) litW1cp litW1cn) := AYW.y_W1c K (env9 K x1 x2 x3 y1 y2 y3 a2 a4 a6)
  have hW2c : hcube K (lv K (env9 K x1 x2 x3 y1 y2 y3 a2 a4 a6) litR2Wp litR2Wn) = (lv K (env9 K x1 x2 x3 y1 y2 y3 a2 a4 a6) litW2cp litW2cn) := AYW.y_W2c K (env9 K x1 x2 x3 y1 y2 y3 a2 a4 a6)
  have hR1X : addX K a2 (lv K (env9 K x1 x2 x3 y1 y2 y3 a2 a4 a6) litSXp litSXn) (lv K (env9 K x1 x2 x3 y1 y2 y3 a2 a4 a6) litSYp litSYn) (lv K (env9 K x1 x2 x3 y1 y2 y3 a2 a4 a6) litSWp litSWn) x3 y3 (ofN K 1) = (lv K (env9 K x1 x2 x3 y1 y2 y3 a2 a4 a6) litR1Xp litR1Xn) := r_R1X K (env9 K x1 x2 x3 y1 y2 y3 a2 a4 a6)
  have hR2X : addX K a2 x1 y1 (ofN K 1) (lv K (env9 K x1 x2 x3 y1 y2 y3 a2 a4 a6) litTXp litTXn) (lv K (env9 K x1 x2 x3 y1 y2 y3 a2 a4 a6) litTYp litTYn) (lv K (env9 K x1 x2 x3 y1 y2 y3 a2 a4 a6) litTWp litTWn) = (lv K (env9 K x1 x2 x3 y1 y2 y3 a2 a4 a6) litR2Xp litR2Xn) := r_R2X K (env9 K x1 x2 x3 y1 y2 y3 a2 a4 a6)
  have hU1 : hU K (lv K (env9 K x1 x2 x3 y1 y2 y3 a2 a4 a6) litSYp litSYn) (lv K (env9 K x1 x2 x3 y1 y2 y3 a2 a4 a6) litSWp litSWn) y3 (ofN K 1) = (lv K (env9 K x1 x2 x3 y1 y2 y3 a2 a4 a6) litU1p litU1n) := AYR1.y_U1 K (env9 K x1 x2 x3 y1 y2 y3 a2 a4 a6)
  have hV1 : hV K (lv K (env9 K x1 x2 x3 y1 y2 y3 a2 a4 a6) litSXp litSXn) (lv K (env9 K x1 x2 x3 y1 y2 y3 a2 a4 a6) litSWp litSWn) x3 (ofN K 1) = (lv K (env9 K x1 x2 x3 y1 y2 y3 a2 a4 a6) litV1p litV1n) := AYR1.y_V1 K (env9 K x1 x2 x3 y1 y2 y3 a2 a4 a6)
  have hV1s : hsq K (lv K (env9 K x1 x2 x3 y1 y2 y3 a2 a4 a6) litV1p litV1n) = (lv K (env9 K x1 x2 x3 y1 y2 y3 a2 a4 a6) litV1sp litV1sn) := AYR1.y_V1s K (env9 K x1 x2 x3 y1 y2 y3 a2 a4 a6)
  have hV1c : hcube K (lv K (env9 K x1 x2 x3 y1 y2 y3 a2 a4 a6) litV1p litV1n) = (lv K (env9 K x1 x2 x3 y1 y2 y3 a2 a4 a6) litV1cp litV1cn) := AYR1.y_V1c K (env9 K x1 x2 x3 y1 y2 y3 a2 a4 a6)
  have hY1 : K.add (K.mul (lv K (env9 K x1 x2 x3 y1 y2 y3 a2 a4 a6) litU1p litU1n) (K.add (K.mul (K.mul (lv K (env9 K x1 x2 x3 y1 y2 y3 a2 a4 a6) litSXp litSXn) (hsq K (ofN K 1))) (lv K (env9 K x1 x2 x3 y1 y2 y3 a2 a4 a6) litV1sp litV1sn)) (K.neg (lv K (env9 K x1 x2 x3 y1 y2 y3 a2 a4 a6) litR1Xp litR1Xn)))) (K.neg (K.mul (K.mul (lv K (env9 K x1 x2 x3 y1 y2 y3 a2 a4 a6) litSYp litSYn) (hcube K (ofN K 1))) (lv K (env9 K x1 x2 x3 y1 y2 y3 a2 a4 a6) litV1cp litV1cn))) = (lv K (env9 K x1 x2 x3 y1 y2 y3 a2 a4 a6) litR1Yp litR1Yn) := AYR1.y_R1Y K (env9 K x1 x2 x3 y1 y2 y3 a2 a4 a6)
  have hU2 : hU K y1 (ofN K 1) (lv K (env9 K x1 x2 x3 y1 y2 y3 a2 a4 a6) litTYp litTYn) (lv K (env9 K x1 x2 x3 y1 y2 y3 a2 a4 a6) litTWp litTWn) = (lv K (env9 K x1 x2 x3 y1 y2 y3 a2 a4 a6) litU2p litU2n) := AYR2.y_U2 K (env9 K x1 x2 x3 y1 y2 y3 a2 a4 a6)
  have hV2 : hV K x1 (ofN K 1) (lv K (env9 K x1 x2 x3 y1 y2 y3 a2 a4 a6) litTXp litTXn) (lv K (env9 K x1 x2 x3 y1 y2 y3 a2 a4 a6) litTWp litTWn) = (lv K (env9 K x1 x2 x3 y1 y2 y3 a2 a4 a6) litV2p litV2n) := AYR2.y_V2 K (env9 K x1 x2 x3 y1 y2 y3 a2 a4 a6)
  have hV2s : hsq K (lv K (env9 K x1 x2 x3 y1 y2 y3 a2 a4 a6) litV2p litV2n) = (lv K (env9 K x1 x2 x3 y1 y2 y3 a2 a4 a6) litV2sp litV2sn) := AYR2.y_V2s K (env9 K x1 x2 x3 y1 y2 y3 a2 a4 a6)
  have hV2c : hcube K (lv K (env9 K x1 x2 x3 y1 y2 y3 a2 a4 a6) litV2p litV2n) = (lv K (env9 K x1 x2 x3 y1 y2 y3 a2 a4 a6) litV2cp litV2cn) := AYR2.y_V2c K (env9 K x1 x2 x3 y1 y2 y3 a2 a4 a6)
  have hY2 : K.add (K.mul (lv K (env9 K x1 x2 x3 y1 y2 y3 a2 a4 a6) litU2p litU2n) (K.add (K.mul (K.mul x1 (hsq K (lv K (env9 K x1 x2 x3 y1 y2 y3 a2 a4 a6) litTWp litTWn))) (lv K (env9 K x1 x2 x3 y1 y2 y3 a2 a4 a6) litV2sp litV2sn)) (K.neg (lv K (env9 K x1 x2 x3 y1 y2 y3 a2 a4 a6) litR2Xp litR2Xn)))) (K.neg (K.mul (K.mul y1 (hcube K (lv K (env9 K x1 x2 x3 y1 y2 y3 a2 a4 a6) litTWp litTWn))) (lv K (env9 K x1 x2 x3 y1 y2 y3 a2 a4 a6) litV2cp litV2cn))) = (lv K (env9 K x1 x2 x3 y1 y2 y3 a2 a4 a6) litR2Yp litR2Yn) := AYR2.y_R2Y K (env9 K x1 x2 x3 y1 y2 y3 a2 a4 a6)
  have c : K.add (K.mul (lv K (env9 K x1 x2 x3 y1 y2 y3 a2 a4 a6) litR1Yp litR1Yn) (lv K (env9 K x1 x2 x3 y1 y2 y3 a2 a4 a6) litW2cp litW2cn)) (K.add (K.mul (lv K (env9 K x1 x2 x3 y1 y2 y3 a2 a4 a6) litR2Yp litR2Yn) (K.neg (lv K (env9 K x1 x2 x3 y1 y2 y3 a2 a4 a6) litW1cp litW1cn))) (K.add (K.mul (lvc K (env9 K x1 x2 x3 y1 y2 y3 a2 a4 a6) apC0 anC0 343) (K.neg (K.add (K.mul y1 y1) (K.neg (gc K a2 a4 a6 x1))))) (K.add (K.mul (lvc K (env9 K x1 x2 x3 y1 y2 y3 a2 a4 a6) apC1 anC1 298) (K.neg (K.add (K.mul y2 y2) (K.neg (gc K a2 a4 a6 x2))))) (K.mul (lvc K (env9 K x1 x2 x3 y1 y2 y3 a2 a4 a6) apC2 anC2 148) (K.neg (K.add (K.mul y3 y3) (K.neg (gc K a2 a4 a6 x3)))))))) = K.zero := by
    have c0 := cross K (env9 K x1 x2 x3 y1 y2 y3 a2 a4 a6)
    have eA : lvc K (env9 K x1 x2 x3 y1 y2 y3 a2 a4 a6) apA anA 136 = lv K (env9 K x1 x2 x3 y1 y2 y3 a2 a4 a6) litR1Yp litR1Yn := rfl
    have eB : lvc K (env9 K x1 x2 x3 y1 y2 y3 a2 a4 a6) apB anB 136 = lv K (env9 K x1 x2 x3 y1 y2 y3 a2 a4 a6) litR2Yp litR2Yn := rfl
    have eW2 : evalL K (env9 K x1 x2 x3 y1 y2 y3 a2 a4 a6) (PL.add (PL.lit AYW.litW2cp) (PL.neg (PL.lit AYW.litW2cn))) = lv K (env9 K x1 x2 x3 y1 y2 y3 a2 a4 a6) litW2cp litW2cn := rfl
    have eW1 : evalL K (env9 K x1 x2 x3 y1 y2 y3 a2 a4 a6) (PL.neg (PL.add (PL.lit AYW.litW1cp) (PL.neg (PL.lit AYW.litW1cn)))) = K.neg (lv K (env9 K x1 x2 x3 y1 y2 y3 a2 a4 a6) litW1cp litW1cn) := rfl
    have eQ0 : evalL K (env9 K x1 x2 x3 y1 y2 y3 a2 a4 a6) (PL.neg (PL.add (PL.mul (PL.var 3) (PL.var 3)) (PL.neg (plF (PL.var 6) (PL.var 7) (PL.var 8) (PL.var 0))))) = K.neg (K.add (K.mul y1 y1) (K.neg (gc K a2 a4 a6 x1))) := rfl
    have eQ1 : evalL K (env9 K x1 x2 x3 y1 y2 y3 a2 a4 a6) (PL.neg (PL.add (PL.mul (PL.var 4) (PL.var 4)) (PL.neg (plF (PL.var 6) (PL.var 7) (PL.var 8) (PL.var 1))))) = K.neg (K.add (K.mul y2 y2) (K.neg (gc K a2 a4 a6 x2))) := rfl
    have eQ2 : evalL K (env9 K x1 x2 x3 y1 y2 y3 a2 a4 a6) (PL.neg (PL.add (PL.mul (PL.var 5) (PL.var 5)) (PL.neg (plF (PL.var 6) (PL.var 7) (PL.var 8) (PL.var 2))))) = K.neg (K.add (K.mul y3 y3) (K.neg (gc K a2 a4 a6 x3))) := rfl
    rw [eA, eB, eW2, eW1, eQ0, eQ1, eQ2] at c0
    exact c0
  rw [h1, h2, h3] at c
  unfold r1Y r2Y r1W r2W
  rw [hSX, hSY, hSW, hTX, hTY, hTW, hR1W, hR2W, hW1c, hW2c]
  unfold addY
  rw [hR1X, hR2X, hU1, hV1, hV1s, hV1c, hY1, hU2, hV2, hV2s, hV2c, hY2]
  have e : K.mul (lv K (env9 K x1 x2 x3 y1 y2 y3 a2 a4 a6) litR1Yp litR1Yn) (lv K (env9 K x1 x2 x3 y1 y2 y3 a2 a4 a6) litW2cp litW2cn)
      = K.add (K.add (K.mul (lv K (env9 K x1 x2 x3 y1 y2 y3 a2 a4 a6) litR1Yp litR1Yn) (lv K (env9 K x1 x2 x3 y1 y2 y3 a2 a4 a6) litW2cp litW2cn)) (K.add (K.mul (lv K (env9 K x1 x2 x3 y1 y2 y3 a2 a4 a6) litR2Yp litR2Yn) (K.neg (lv K (env9 K x1 x2 x3 y1 y2 y3 a2 a4 a6) litW1cp litW1cn))) (K.add (K.mul (lvc K (env9 K x1 x2 x3 y1 y2 y3 a2 a4 a6) apC0 anC0 343) (K.neg (K.add (gc K a2 a4 a6 x1) (K.neg (gc K a2 a4 a6 x1))))) (K.add (K.mul (lvc K (env9 K x1 x2 x3 y1 y2 y3 a2 a4 a6) apC1 anC1 298) (K.neg (K.add (gc K a2 a4 a6 x2) (K.neg (gc K a2 a4 a6 x2))))) (K.mul (lvc K (env9 K x1 x2 x3 y1 y2 y3 a2 a4 a6) apC2 anC2 148) (K.neg (K.add (gc K a2 a4 a6 x3) (K.neg (gc K a2 a4 a6 x3))))))))) (K.mul (lv K (env9 K x1 x2 x3 y1 y2 y3 a2 a4 a6) litR2Yp litR2Yn) (lv K (env9 K x1 x2 x3 y1 y2 y3 a2 a4 a6) litW1cp litW1cn)) := by
    lib_ring
  rw [e, c]
  lib_ring

/-- **y-associativity of the chord law in weighted coordinates.** -/
theorem assoc_y_hom (x1 x2 x3 y1 y2 y3 a2 a4 a6 : R) (h1 : K.mul y1 y1 = gc K a2 a4 a6 x1)
    (h2 : K.mul y2 y2 = gc K a2 a4 a6 x2) (h3 : K.mul y3 y3 = gc K a2 a4 a6 x3) :
    K.mul (r1Y K K.one a2 x1 y1 x2 y2 x3 y3) (hcube K (r2W K K.one a2 x1 x2 y2 x3 y3))
      = K.mul (r2Y K K.one a2 x1 y1 x2 y2 x3 y3) (hcube K (r1W K K.one a2 x1 y1 x2 y2 x3)) := by
  have m := assoc_y_hom1 K x1 x2 x3 y1 y2 y3 a2 a4 a6 h1 h2 h3
  rw [one_eq K] at m
  exact m

end

end AssocYHom

#print axioms AssocYHom.r1Y
#print axioms AssocYHom.r2Y
#print axioms AssocYHom.assoc_y_hom1
#print axioms AssocYHom.assoc_y_hom

/-
  lang/AssocDbl3 — LGL Shimura step, piece E10 (associativity of the chord law, the position R = 3P of the tangent case,
  affine form). For a point P = (x_1, y_1) of y^2 = x^3 + a_2 x^2 + a_4 x + a_6 over any commutative ring, with
  S = 2P, T = P + S = 3P, A = S + T, F = P + T = 4P and B = P + F (chord sums with the inverses
  d, dA, dF, dB of the x-differences):
      x(2P + 3P) = x(P + (P + 3P))                                                                   (x_three)
  is lang/AssocTXAff.assoc_tx at R = T, and, with inverses of x_A − x_1, x_S − x_F and x_1 − x_B,
      y(2P + 3P) = y(P + (P + 3P))                                                                   (y_three)
  follows from two x-coordinates without a certificate: x(A + P) = x(S + (T + P)) (lang/AssocXAff.assoc_x)
  = x(S + F) = x(P + (P + F)) (assoc_tx at R = F) = x(B + P) (lang/ChordSym), and lang/AssocY.same_y.
    xS, yS, xT, yT, xA, yA, xF, yF, xB, yB, ysum_swap, S_on, T_on, F_on, x_three, y_three
  Lean 4 core plus lang/AssocTXAff, lang/AssocY, lang/ChordSym; proofs by hand (rewriting, lib_ring),
  no axioms.
-/
import lang.AssocTXAff
import lang.AssocY
import lang.ChordSym
import lang.TangentCancel

namespace AssocDbl3

open DetChain LibRing ChordThird ChordPoint ChordRat ChordNeg TangentThird TangentPoint TangentCancel

section
variable {R : Type} (K : CRing R)

/-- S = 2P (as lang/AssocDbl2.xS, yS). -/
def xS (a2 a4 x1 e : R) : R := x3t K (pp K a2 (tslope K a2 a4 x1 e)) x1
def yS (a2 a4 x1 y1 e : R) : R := yD K a2 x1 y1 (tslope K a2 a4 x1 e)

/-- T = P + 2P. -/
def xT (a2 a4 x1 y1 e d : R) : R := x3 K (pp K a2 (slope K y1 (yS K a2 a4 x1 y1 e) d)) x1 (xS K a2 a4 x1 e)
def yT (a2 a4 x1 y1 e d : R) : R := ySum K a2 x1 y1 (xS K a2 a4 x1 e) (yS K a2 a4 x1 y1 e) d
/-- A = 2P + 3P. -/
def xA (a2 a4 x1 y1 e d dA : R) : R := x3 K (pp K a2 (slope K (yS K a2 a4 x1 y1 e) (yT K a2 a4 x1 y1 e d) dA)) (xS K a2 a4 x1 e) (xT K a2 a4 x1 y1 e d)
def yA (a2 a4 x1 y1 e d dA : R) : R := ySum K a2 (xS K a2 a4 x1 e) (yS K a2 a4 x1 y1 e) (xT K a2 a4 x1 y1 e d) (yT K a2 a4 x1 y1 e d) dA
/-- F = P + 3P. -/
def xF (a2 a4 x1 y1 e d dF : R) : R := x3 K (pp K a2 (slope K y1 (yT K a2 a4 x1 y1 e d) dF)) x1 (xT K a2 a4 x1 y1 e d)
def yF (a2 a4 x1 y1 e d dF : R) : R := ySum K a2 x1 y1 (xT K a2 a4 x1 y1 e d) (yT K a2 a4 x1 y1 e d) dF
/-- B = P + (P + 3P). -/
def xB (a2 a4 x1 y1 e d dF dB : R) : R := x3 K (pp K a2 (slope K y1 (yF K a2 a4 x1 y1 e d dF) dB)) x1 (xF K a2 a4 x1 y1 e d dF)
def yB (a2 a4 x1 y1 e d dF dB : R) : R := ySum K a2 x1 y1 (xF K a2 a4 x1 y1 e d dF) (yF K a2 a4 x1 y1 e d dF) dB

/-- the chord sum read in the other order. -/
theorem ysum_swap (a2 x1 y1 x2 y2 d : R) (hd : K.mul d (K.add x1 (K.neg x2)) = K.one) :
    ySum K a2 x2 y2 x1 y1 (K.neg d) = ySum K a2 x1 y1 x2 y2 d := by
  unfold ySum
  rw [ChordSym.slope_swap K y1 y2 d, ChordSym.x3_swap K _ x1 x2, ChordSym.cs_swap K x1 y1 x2 y2 d hd]

theorem S_on (x1 y1 a2 a4 a6 e : R) (h1 : K.mul y1 y1 = gc K a2 a4 a6 x1) (he : K.mul e (K.add y1 y1) = K.one) :
    K.mul (yS K a2 a4 x1 y1 e) (yS K a2 a4 x1 y1 e) = gc K a2 a4 a6 (xS K a2 a4 x1 e) :=
  neg_on K a2 a4 a6 _ _ (tangent_point K a2 a4 a6 x1 y1 e h1 he)

theorem T_on (x1 y1 a2 a4 a6 e d : R) (h1 : K.mul y1 y1 = gc K a2 a4 a6 x1) (he : K.mul e (K.add y1 y1) = K.one)
    (hd : K.mul d (K.add x1 (K.neg (xS K a2 a4 x1 e))) = K.one) : K.mul (yT K a2 a4 x1 y1 e d) (yT K a2 a4 x1 y1 e d) = gc K a2 a4 a6 (xT K a2 a4 x1 y1 e d) :=
  AssocY.sum_on K a2 a4 a6 x1 y1 (xS K a2 a4 x1 e) (yS K a2 a4 x1 y1 e) d h1 (S_on K x1 y1 a2 a4 a6 e h1 he) hd

theorem F_on (x1 y1 a2 a4 a6 e d dF : R) (h1 : K.mul y1 y1 = gc K a2 a4 a6 x1) (he : K.mul e (K.add y1 y1) = K.one)
    (hd : K.mul d (K.add x1 (K.neg (xS K a2 a4 x1 e))) = K.one) (hdF : K.mul dF (K.add x1 (K.neg (xT K a2 a4 x1 y1 e d))) = K.one) :
    K.mul (yF K a2 a4 x1 y1 e d dF) (yF K a2 a4 x1 y1 e d dF) = gc K a2 a4 a6 (xF K a2 a4 x1 y1 e d dF) :=
  AssocY.sum_on K a2 a4 a6 x1 y1 (xT K a2 a4 x1 y1 e d) (yT K a2 a4 x1 y1 e d) dF h1 (T_on K x1 y1 a2 a4 a6 e d h1 he hd) hdF

/-- **x(2P + 3P) = x(P + (P + 3P)).** -/
theorem x_three (x1 y1 a2 a4 a6 e d dA dF dB : R) (h1 : K.mul y1 y1 = gc K a2 a4 a6 x1)
    (he : K.mul e (K.add y1 y1) = K.one) (hd : K.mul d (K.add x1 (K.neg (xS K a2 a4 x1 e))) = K.one)
    (hdA : K.mul dA (K.add (xS K a2 a4 x1 e) (K.neg (xT K a2 a4 x1 y1 e d))) = K.one) (hdF : K.mul dF (K.add x1 (K.neg (xT K a2 a4 x1 y1 e d))) = K.one)
    (hdB : K.mul dB (K.add x1 (K.neg (xF K a2 a4 x1 y1 e d dF))) = K.one) : (xA K a2 a4 x1 y1 e d dA) = (xB K a2 a4 x1 y1 e d dF dB) :=
  AssocTXAff.assoc_tx K x1 (xT K a2 a4 x1 y1 e d) y1 (yT K a2 a4 x1 y1 e d) a2 a4 a6 e dF dA dB h1 (T_on K x1 y1 a2 a4 a6 e d h1 he hd) he hdF hdA hdB

/-- **y(2P + 3P) = y(P + (P + 3P)).** -/
theorem y_three (x1 y1 a2 a4 a6 e d dA dF dB : R) (h1 : K.mul y1 y1 = gc K a2 a4 a6 x1)
    (he : K.mul e (K.add y1 y1) = K.one) (hd : K.mul d (K.add x1 (K.neg (xS K a2 a4 x1 e))) = K.one)
    (hdA : K.mul dA (K.add (xS K a2 a4 x1 e) (K.neg (xT K a2 a4 x1 y1 e d))) = K.one) (hdF : K.mul dF (K.add x1 (K.neg (xT K a2 a4 x1 y1 e d))) = K.one)
    (hdB : K.mul dB (K.add x1 (K.neg (xF K a2 a4 x1 y1 e d dF))) = K.one)
    (dAP dSF dPB : R) (hdAP : K.mul dAP (K.add (xA K a2 a4 x1 y1 e d dA) (K.neg x1)) = K.one)
    (hdSF : K.mul dSF (K.add (xS K a2 a4 x1 e) (K.neg (xF K a2 a4 x1 y1 e d dF))) = K.one) (hdPB : K.mul dPB (K.add x1 (K.neg (xB K a2 a4 x1 y1 e d dF dB))) = K.one) :
    (yA K a2 a4 x1 y1 e d dA) = (yB K a2 a4 x1 y1 e d dF dB) := by
  have hx := x_three K x1 y1 a2 a4 a6 e d dA dF dB h1 he hd hdA hdF hdB
  have hS := S_on K x1 y1 a2 a4 a6 e h1 he
  have hT := T_on K x1 y1 a2 a4 a6 e d h1 he hd
  have hF := F_on K x1 y1 a2 a4 a6 e d dF h1 he hd hdF
  -- x(A + P) = x(S + (T + P)) = x(S + F)
  have he' : K.mul dSF (K.add (xS K a2 a4 x1 e) (K.neg (x3 K (pp K a2 (slope K (yT K a2 a4 x1 y1 e d) y1 (K.neg dF))) (xT K a2 a4 x1 y1 e d) x1))) = K.one := by
    rw [ChordSym.slope_swap K y1 (yT K a2 a4 x1 y1 e d) dF, ChordSym.x3_swap K _ x1 (xT K a2 a4 x1 y1 e d)]
    exact hdSF
  have ha := AssocXAff.assoc_x K (xS K a2 a4 x1 e) (xT K a2 a4 x1 y1 e d) x1 (yS K a2 a4 x1 y1 e) (yT K a2 a4 x1 y1 e d) y1 a2 a4 a6 dA dAP (K.neg dF) dSF hS hT h1 hdA hdAP
    (ChordSym.swap_unit K x1 (xT K a2 a4 x1 y1 e d) dF hdF) he'
  rw [ysum_swap K a2 x1 y1 (xT K a2 a4 x1 y1 e d) (yT K a2 a4 x1 y1 e d) dF hdF, ChordSym.slope_swap K y1 (yT K a2 a4 x1 y1 e d) dF, ChordSym.x3_swap K _ x1 (xT K a2 a4 x1 y1 e d)] at ha
  have hAP : x3 K (pp K a2 (slope K (yA K a2 a4 x1 y1 e d dA) y1 dAP)) (xA K a2 a4 x1 y1 e d dA) x1 = x3 K (pp K a2 (slope K (yS K a2 a4 x1 y1 e) (yF K a2 a4 x1 y1 e d dF) dSF)) (xS K a2 a4 x1 e) (xF K a2 a4 x1 y1 e d dF) := ha
  -- x(S + F) = x(P + (P + F)) = x(P + B)
  have hSF : x3 K (pp K a2 (slope K (yS K a2 a4 x1 y1 e) (yF K a2 a4 x1 y1 e d dF) dSF)) (xS K a2 a4 x1 e) (xF K a2 a4 x1 y1 e d dF) = x3 K (pp K a2 (slope K y1 (yB K a2 a4 x1 y1 e d dF dB) dPB)) x1 (xB K a2 a4 x1 y1 e d dF dB) :=
    AssocTXAff.assoc_tx K x1 (xF K a2 a4 x1 y1 e d dF) y1 (yF K a2 a4 x1 y1 e d dF) a2 a4 a6 e dB dSF dPB h1 hF he hdB hdSF hdPB
  -- x(P + B) = x(B + P)
  have hPB : x3 K (pp K a2 (slope K y1 (yB K a2 a4 x1 y1 e d dF dB) dPB)) x1 (xB K a2 a4 x1 y1 e d dF dB) = x3 K (pp K a2 (slope K (yB K a2 a4 x1 y1 e d dF dB) y1 (K.neg dPB))) (xB K a2 a4 x1 y1 e d dF dB) x1 := by
    rw [ChordSym.slope_swap K y1 (yB K a2 a4 x1 y1 e d dF dB) dPB, ChordSym.x3_swap K _ x1 (xB K a2 a4 x1 y1 e d dF dB)]
  have hall := hAP.trans (hSF.trans hPB)
  rw [← hx] at hall
  have nn : K.neg (K.neg y1) = y1 := by lib_ring
  have hAB : x3 K (pp K a2 (slope K (yA K a2 a4 x1 y1 e d dA) (K.neg (K.neg y1)) dAP)) (xA K a2 a4 x1 y1 e d dA) x1
      = x3 K (pp K a2 (slope K (yB K a2 a4 x1 y1 e d dF dB) (K.neg (K.neg y1)) (K.neg dPB))) (xA K a2 a4 x1 y1 e d dA) x1 := by
    rw [nn]
    exact hall
  have hA : K.mul (yA K a2 a4 x1 y1 e d dA) (yA K a2 a4 x1 y1 e d dA) = gc K a2 a4 a6 (xA K a2 a4 x1 y1 e d dA) := AssocY.sum_on K a2 a4 a6 (xS K a2 a4 x1 e) (yS K a2 a4 x1 y1 e) (xT K a2 a4 x1 y1 e d) (yT K a2 a4 x1 y1 e d) dA hS hT hdA
  have hB : K.mul (yB K a2 a4 x1 y1 e d dF dB) (yB K a2 a4 x1 y1 e d dF dB) = gc K a2 a4 a6 (xA K a2 a4 x1 y1 e d dA) := by
    rw [hx]
    exact AssocY.sum_on K a2 a4 a6 x1 y1 (xF K a2 a4 x1 y1 e d dF) (yF K a2 a4 x1 y1 e d dF) dB h1 hF hdB
  have hf2 : K.mul (K.neg dPB) (K.add (xA K a2 a4 x1 y1 e d dA) (K.neg x1)) = K.one := by
    rw [hx]
    exact ChordSym.swap_unit K x1 (xB K a2 a4 x1 y1 e d dF dB) dPB hdPB
  have hh : K.mul (K.neg e) (K.add (K.neg y1) (K.neg y1)) = K.one := by
    have k : K.mul (K.neg e) (K.add (K.neg y1) (K.neg y1)) = K.mul e (K.add y1 y1) := by lib_ring
    rw [k]
    exact he
  exact AssocY.same_y K a2 a4 a6 (xA K a2 a4 x1 y1 e d dA) (yA K a2 a4 x1 y1 e d dA) (yB K a2 a4 x1 y1 e d dF dB) x1 (K.neg y1) dAP (K.neg dPB) (K.neg e) hA hB hdAP hf2 hh hAB

end

end AssocDbl3

#print axioms AssocDbl3.xS
#print axioms AssocDbl3.yS
#print axioms AssocDbl3.xT
#print axioms AssocDbl3.yT
#print axioms AssocDbl3.xA
#print axioms AssocDbl3.yA
#print axioms AssocDbl3.xF
#print axioms AssocDbl3.yF
#print axioms AssocDbl3.xB
#print axioms AssocDbl3.yB
#print axioms AssocDbl3.ysum_swap
#print axioms AssocDbl3.S_on
#print axioms AssocDbl3.T_on
#print axioms AssocDbl3.F_on
#print axioms AssocDbl3.x_three
#print axioms AssocDbl3.y_three

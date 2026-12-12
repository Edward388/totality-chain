/-
  ym/RefDataG — T45, G78j route (B): RefData with the exact part M0 + 2 as a parameter (and no fixed bound on the
  junction): refOKG, rungOKG, rung_of_okG for every list length Mk ≥ M0 + 2 (RefLadderG.rung_fullG).
  Lean 4 core only, no axioms.
-/
import ym.RefLadderG

namespace RefDataG

open YMChain LinkIntegral SU2Char HeatPair MigdalCone

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) (F : OField.OF K O)

/-- all checks of one reference -/
def refOKG (H : List Nat) (P a d c e w : Nat) : Bool :=
  RefGood.posOK H (P + 3) && GeoTail.vvOK H P &&
  Nat.ble ((HeatLadder.coN H P + HeatLadder.coN H (P + 2)) * HeatLadder.coN H (P + 2) * d)
    ((HeatLadder.coN H (P + 1) * d + HeatLadder.coN H (P + 2) * a) * HeatLadder.coN H (P + 1)) &&
  Nat.ble ((HeatLadder.coN H (P + 1) * e + c * HeatLadder.coN H (P + 2)) * c * d)
    (HeatLadder.coN H (P + 2) * (e * d + c * a) * e) &&
  Nat.ble (a * HeatLadder.coN H (P + 2)) (d * HeatLadder.coN H (P + 1)) &&
  Nat.ble (HeatLadder.coN H 1 * HeatLadder.coN H 1) ((HeatLadder.coN H 0 + HeatLadder.coN H 2) * HeatLadder.coN H 0) &&
  RefGood.anonOK H (P + 2) &&
  Nat.ble 1 a && Nat.ble 1 d && Nat.ble 1 e && Nat.ble 1 w && Nat.beq (e * e) (c * c + w) &&
  Nat.ble (a * (e * e * e)) (c * d * w) && Nat.blt (2 * c) e && Nat.ble 1 P

/-- the soundness of refOK -/
theorem refOKG_sound (H : List Nat) (P a d c e w : Nat) (h : refOKG H P a d c e w = true) :
    RefGood.posOK H (P + 3) = true ∧ GeoTail.vvOK H P = true ∧
    (HeatLadder.coN H P + HeatLadder.coN H (P + 2)) * HeatLadder.coN H (P + 2) * d
      ≤ (HeatLadder.coN H (P + 1) * d + HeatLadder.coN H (P + 2) * a) * HeatLadder.coN H (P + 1) ∧
    (HeatLadder.coN H (P + 1) * e + c * HeatLadder.coN H (P + 2)) * c * d ≤ HeatLadder.coN H (P + 2) * (e * d + c * a) * e ∧
    a * HeatLadder.coN H (P + 2) ≤ d * HeatLadder.coN H (P + 1) ∧
    HeatLadder.coN H 1 * HeatLadder.coN H 1 ≤ (HeatLadder.coN H 0 + HeatLadder.coN H 2) * HeatLadder.coN H 0 ∧
    RefGood.anonOK H (P + 2) = true ∧ 1 ≤ a ∧ 1 ≤ d ∧ 1 ≤ e ∧ 1 ≤ w ∧ e * e = c * c + w ∧
    a * (e * e * e) ≤ c * d * w ∧ 2 * c < e ∧ 1 ≤ P := by
  unfold refOKG at h
  have b15 := RefBounds.and_true' _ _ h
  have b14 := RefBounds.and_true' _ _ b15.1
  have b13 := RefBounds.and_true' _ _ b14.1
  have b12 := RefBounds.and_true' _ _ b13.1
  have b11 := RefBounds.and_true' _ _ b12.1
  have b10 := RefBounds.and_true' _ _ b11.1
  have b9 := RefBounds.and_true' _ _ b10.1
  have b8 := RefBounds.and_true' _ _ b9.1
  have b7 := RefBounds.and_true' _ _ b8.1
  have b6 := RefBounds.and_true' _ _ b7.1
  have b5 := RefBounds.and_true' _ _ b6.1
  have b4 := RefBounds.and_true' _ _ b5.1
  have b3 := RefBounds.and_true' _ _ b4.1
  have b2 := RefBounds.and_true' _ _ b3.1
  exact ⟨b2.1, b2.2, Nat.le_of_ble_eq_true b3.2, Nat.le_of_ble_eq_true b4.2, Nat.le_of_ble_eq_true b5.2,
    Nat.le_of_ble_eq_true b6.2, b7.2, Nat.le_of_ble_eq_true b8.2, Nat.le_of_ble_eq_true b9.2, Nat.le_of_ble_eq_true b10.2,
    Nat.le_of_ble_eq_true b11.2, Nat.eq_of_beq_eq_true b12.2, Nat.le_of_ble_eq_true b13.2,
    Nat.lt_of_succ_le (Nat.le_of_ble_eq_true b14.2), Nat.le_of_ble_eq_true b15.2⟩

/-- all checks of one rung -/
def rungOKG (M0 : Nat) (K1 : List Nat) (P1 a1 d1 c1 e1 : Nat) (K2 : List Nat) (P2 a2 d2 : Nat) (Hlo Hup PL PH : List Nat)
    (T S J err τ : Nat) : Bool :=
  Nat.beq Hlo.length (M0 + 2) && Nat.beq Hup.length (M0 + 2) && Nat.beq (M0 + 2) (P1 + 2 + 1 + T) &&
  RefBounds.headLE Hlo K1 (P1 + 2 + 1) && RefBounds.tailLo Hlo (P1 + 2) (HeatLadder.coN K1 (P1 + 2)) a1 d1 T &&
  RefBounds.headLE K1 Hup (P1 + 2 + 1) && RefBounds.tailUp Hup (P1 + 2) (HeatLadder.coN K1 (P1 + 2)) c1 e1 T &&
  Nat.ble (c1 * HeatLadder.coN Hup (M0 + 1) * (M0 + 1 + 1 + 1) + 2 * c1 * τ) (e1 * τ) &&
  Nat.ble (τ * (CertSound.dotN 0 Hup (fun k => k + 1) + τ + CertSound.dotN 0 Hup (fun k => k + 1)) *
      ((CertSound.dotN 0 Hup (fun k => k + 1) + τ) * (CertSound.dotN 0 Hup (fun k => k + 1) + τ) +
        CertSound.dotN 0 Hup (fun k => k + 1) * CertSound.dotN 0 Hup (fun k => k + 1))) err &&
  RungCheck.rungsLU Hlo Hup K2 M0 M0 err (P2 + 2) &&
  Nat.ble ((CertSound.cgcN (HeatLadder.ZN Hup M0) (HeatLadder.ZN Hup M0) (P2 + 2 + 1) + err) ^ 4 * (P2 + 2 + 1) ^ 3 * S)
    (CertSound.cgcN (HeatLadder.ZN Hlo M0) (HeatLadder.ZN Hlo M0) (P2 + 2) ^ 4 * (P2 + 2 + 2) ^ 3 * HeatLadder.coN PL J) &&
  Nat.ble (HeatLadder.coN PL 0 * d2) (a2 * S) && Nat.ble (a2 * S) (HeatLadder.coN PH 0 * d2) &&
  PairLo.stepsOK (0 :: PL) (0 :: PH) S J && Nat.ble 1 S && Nat.ble 1 J && Nat.ble (P2 + 2 + J + 1) (4 * (M0 + 2))

/-- **one rung of the ladder from the Bool checks** (any list length Mk ≥ M0 + 2) -/
theorem rung_of_okG (M0 : Nat) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (K1 : List Nat) (P1 a1 d1 c1 e1 w1 : Nat)
    (K2 : List Nat) (P2 a2 d2 c2 e2 w2 : Nat) (Hlo Hup PL PH : List Nat) (T S J err τ Mk : Nat)
    (r1 : refOKG K1 P1 a1 d1 c1 e1 w1 = true) (r2 : refOKG K2 P2 a2 d2 c2 e2 w2 = true)
    (hr : rungOKG M0 K1 P1 a1 d1 c1 e1 K2 P2 a2 d2 Hlo Hup PL PH T S J err τ = true) (hM : M0 + 2 ≤ Mk) :
    ∀ (Y : List R), L1Full.Good K O Y → Y.length = Mk + 2 →
      FlowCmp.Below K O Y (RefB.refL K O F (fun n => cN K (HeatLadder.coN K1 n)) (P1 + 2) (RefScalar.rat K O F a1 d1) (Mk + 1)) →
      FlowCmp.Below K O (FlowStep.mk K O F Y Mk)
        (RefB.refL K O F (fun n => cN K (HeatLadder.coN K2 n)) (P2 + 2) (RefScalar.rat K O F a2 d2) (4 * Mk + 4)) := by
  obtain ⟨pos1, vv1, j11, j21, ry1, base1, an1, ha1, hd1, he1, hw1, hew1, hR1, h2c1, _⟩ :=
    refOKG_sound K1 P1 a1 d1 c1 e1 w1 r1
  obtain ⟨pos2, vv2, j12, j22, ry2, base2, _, ha2, hd2, he2, hw2, hew2, hR2, _, _⟩ :=
    refOKG_sound K2 P2 a2 d2 c2 e2 w2 r2
  unfold rungOKG at hr
  have b17 := RefBounds.and_true' _ _ hr
  have b16 := RefBounds.and_true' _ _ b17.1
  have b15 := RefBounds.and_true' _ _ b16.1
  have b14 := RefBounds.and_true' _ _ b15.1
  have b13 := RefBounds.and_true' _ _ b14.1
  have b12 := RefBounds.and_true' _ _ b13.1
  have b11 := RefBounds.and_true' _ _ b12.1
  have b10 := RefBounds.and_true' _ _ b11.1
  have b9 := RefBounds.and_true' _ _ b10.1
  have b8 := RefBounds.and_true' _ _ b9.1
  have b7 := RefBounds.and_true' _ _ b8.1
  have b6 := RefBounds.and_true' _ _ b7.1
  have b5 := RefBounds.and_true' _ _ b6.1
  have b4 := RefBounds.and_true' _ _ b5.1
  have b3 := RefBounds.and_true' _ _ b4.1
  have b2 := RefBounds.and_true' _ _ b3.1
  have hJ4 : P2 + 2 + J + 1 ≤ 4 * (M0 + 2) := Nat.le_of_ble_eq_true b17.2
  have hJ1 : 1 ≤ J := Nat.le_of_ble_eq_true b16.2
  have hS : 1 ≤ S := Nat.le_of_ble_eq_true b15.2
  have hNT : M0 + 2 = P1 + 2 + 1 + T := Nat.eq_of_beq_eq_true b3.2
  obtain ⟨u, hu⟩ := LibNatSub.le_ex hM
  have h3 : P1 + 3 ≤ M0 + 2 := by rw [hNT]; lib_nat_le
  have hP1 : P1 + 4 ≤ Mk + 1 := by rw [hu]; exact Nat.le_trans (Nat.add_le_add_right h3 1) (by lib_nat_le)
  have hLb : M0 + 2 ≤ Mk + 2 := by rw [hu]; lib_nat_le
  have hN1 : P1 + 2 ≤ M0 + 1 := Nat.le_of_succ_le_succ h3
  have h4M : 4 * (M0 + 2) ≤ 4 * Mk + 4 := by rw [hu]; lib_nat_le
  have hJ : P2 + 2 + J + 1 ≤ 4 * Mk + 4 := Nat.le_trans hJ4 h4M
  have hP2 : P2 + 4 ≤ 4 * Mk + 4 :=
    Nat.le_trans (Nat.le_trans (by lib_nat_le : P2 + 4 ≤ P2 + 2 + 1 + 1) (Nat.add_le_add_right (Nat.add_le_add_left hJ1 _) 1)) hJ
  exact RefLadderG.rung_fullG K O F h1 h10 M0 Mk P1 P2 T a1 d1 c1 e1 w1 a2 d2 c2 e2 w2 S J err τ K1 K2 Hlo Hup PL PH
    ha1 hd1 he1 hw1 hew1 hR1 h2c1 pos1 vv1 j11 j21 ry1 base1 an1
    ha2 hd2 he2 hw2 hew2 hR2 pos2 vv2 j12 j22 ry2 base2
    hP1 hLb hN1 hNT hP2 hJ hS
    (Nat.eq_of_beq_eq_true b2.1) (Nat.eq_of_beq_eq_true b2.2) b4.2 b5.2 b6.2 b7.2
    (Nat.le_of_ble_eq_true b8.2) (Nat.le_of_ble_eq_true b9.2) b10.2 (Nat.le_of_ble_eq_true b11.2)
    (Nat.le_of_ble_eq_true b12.2) (Nat.le_of_ble_eq_true b13.2) b14.2

end RefDataG

#print axioms RefDataG.refOKG_sound
#print axioms RefDataG.rung_of_okG

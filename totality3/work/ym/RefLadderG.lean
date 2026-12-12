/-
  ym/RefLadderG — T45, G78g route (B): one full rung from natural-number data only. Reference j is
  refL (K_j head, junction P_j + 2, end ratio a_j/d_j, last index E_j) with tail-ratio bound ρ_j = c_j/e_j,
  w_j = e_j² − c_j². The scalar facts come from RefScalar.package, the v-good/a-noninc conditions from RefGood,
  the junction lower bound from PairLo.z_lower (λ = PL_J / S), and the rung itself from RefRung.rung_rr.
  Exact part M0 + 2 characters (general M0; RefLadder is the case M0 = 68). Lean 4 core only, no axioms.
-/
import ym.RefScalar
import ym.RefGood
import ym.PairLo
import ym.RefRung

namespace RefLadderG

open YMChain LinkIntegral SU2Char HeatPair MigdalCone

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) (F : OField.OF K O)

/-- ρ ≤ 1 from c < e -/
theorem rat_le_one (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (c e : Nat) (he : 1 ≤ e) (hce : c ≤ e) :
    O.le (RefScalar.rat K O F c e) K.one := by
  have p := SU2CharExp.pos_of_ge_one K O h1 h10 e he
  refine O.pos_cancel _ _ _ p.1 p.2 ?_
  rw [RefScalar.rat_mul K O F h1 h10 c e he]
  exact O.le_trans _ _ _ (SU2CharExp.cN_mono K O h1 _ _ hce) (TripleE.le_of_eq' K O _ _ (by lib_ring))

/-- **one full rung from natural-number data** -/
theorem rung_fullG (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (M0 : Nat)
    (Mk P1 P2 T a1 d1 c1 e1 w1 a2 d2 c2 e2 w2 S J err τ : Nat) (K1 K2 Hlo Hup PL PH : List Nat)
    -- reference 1
    (ha1 : 1 ≤ a1) (hd1 : 1 ≤ d1) (he1 : 1 ≤ e1) (hw1 : 1 ≤ w1) (hew1 : e1 * e1 = c1 * c1 + w1)
    (hR1 : a1 * (e1 * e1 * e1) ≤ c1 * d1 * w1) (h2c1 : 2 * c1 < e1)
    (pos1 : RefGood.posOK K1 (P1 + 3) = true) (vv1 : GeoTail.vvOK K1 P1 = true)
    (j11 : (HeatLadder.coN K1 P1 + HeatLadder.coN K1 (P1 + 2)) * HeatLadder.coN K1 (P1 + 2) * d1
      ≤ (HeatLadder.coN K1 (P1 + 1) * d1 + HeatLadder.coN K1 (P1 + 2) * a1) * HeatLadder.coN K1 (P1 + 1))
    (j21 : (HeatLadder.coN K1 (P1 + 1) * e1 + c1 * HeatLadder.coN K1 (P1 + 2)) * c1 * d1
      ≤ HeatLadder.coN K1 (P1 + 2) * (e1 * d1 + c1 * a1) * e1)
    (ry1 : a1 * HeatLadder.coN K1 (P1 + 2) ≤ d1 * HeatLadder.coN K1 (P1 + 1))
    (base1 : HeatLadder.coN K1 1 * HeatLadder.coN K1 1 ≤ (HeatLadder.coN K1 0 + HeatLadder.coN K1 2) * HeatLadder.coN K1 0)
    (an1 : RefGood.anonOK K1 (P1 + 2) = true)
    -- reference 2
    (ha2 : 1 ≤ a2) (hd2 : 1 ≤ d2) (he2 : 1 ≤ e2) (hw2 : 1 ≤ w2) (hew2 : e2 * e2 = c2 * c2 + w2)
    (hR2 : a2 * (e2 * e2 * e2) ≤ c2 * d2 * w2)
    (pos2 : RefGood.posOK K2 (P2 + 3) = true) (vv2 : GeoTail.vvOK K2 P2 = true)
    (j12 : (HeatLadder.coN K2 P2 + HeatLadder.coN K2 (P2 + 2)) * HeatLadder.coN K2 (P2 + 2) * d2
      ≤ (HeatLadder.coN K2 (P2 + 1) * d2 + HeatLadder.coN K2 (P2 + 2) * a2) * HeatLadder.coN K2 (P2 + 1))
    (j22 : (HeatLadder.coN K2 (P2 + 1) * e2 + c2 * HeatLadder.coN K2 (P2 + 2)) * c2 * d2
      ≤ HeatLadder.coN K2 (P2 + 2) * (e2 * d2 + c2 * a2) * e2)
    (ry2 : a2 * HeatLadder.coN K2 (P2 + 2) ≤ d2 * HeatLadder.coN K2 (P2 + 1))
    (base2 : HeatLadder.coN K2 1 * HeatLadder.coN K2 1 ≤ (HeatLadder.coN K2 0 + HeatLadder.coN K2 2) * HeatLadder.coN K2 0)
    -- sizes
    (hP1 : P1 + 4 ≤ Mk + 1) (hLb : M0 + 2 ≤ Mk + 2) (hN1 : P1 + 2 ≤ M0 + 1) (hNT : M0 + 2 = P1 + 2 + 1 + T)
    (hP2 : P2 + 4 ≤ 4 * Mk + 4) (hJ : P2 + 2 + J + 1 ≤ 4 * Mk + 4) (hS : 1 ≤ S)
    -- the rung checks
    (hlo : Hlo.length = M0 + 2) (hupl : Hup.length = M0 + 2)
    (cl : RefBounds.headLE Hlo K1 (P1 + 2 + 1) = true)
    (tl : RefBounds.tailLo Hlo (P1 + 2) (HeatLadder.coN K1 (P1 + 2)) a1 d1 T = true)
    (cu : RefBounds.headLE K1 Hup (P1 + 2 + 1) = true)
    (tu : RefBounds.tailUp Hup (P1 + 2) (HeatLadder.coN K1 (P1 + 2)) c1 e1 T = true)
    (tauN : c1 * HeatLadder.coN Hup (M0 + 1) * (M0 + 1 + 1 + 1) + 2 * c1 * τ ≤ e1 * τ)
    (mass : τ * (CertSound.dotN 0 Hup (fun k => k + 1) + τ + CertSound.dotN 0 Hup (fun k => k + 1)) *
      ((CertSound.dotN 0 Hup (fun k => k + 1) + τ) * (CertSound.dotN 0 Hup (fun k => k + 1) + τ) +
        CertSound.dotN 0 Hup (fun k => k + 1) * CertSound.dotN 0 Hup (fun k => k + 1)) ≤ err)
    (ok : RungCheck.rungsLU Hlo Hup K2 M0 M0 err (P2 + 2) = true)
    (jn : (CertSound.cgcN (HeatLadder.ZN Hup M0) (HeatLadder.ZN Hup M0) (P2 + 2 + 1) + err) ^ 4 * (P2 + 2 + 1) ^ 3 * S
        ≤ CertSound.cgcN (HeatLadder.ZN Hlo M0) (HeatLadder.ZN Hlo M0) (P2 + 2) ^ 4 * (P2 + 2 + 2) ^ 3 * HeatLadder.coN PL J)
    (pl : HeatLadder.coN PL 0 * d2 ≤ a2 * S) (ph : a2 * S ≤ HeatLadder.coN PH 0 * d2)
    (ps : PairLo.stepsOK (0 :: PL) (0 :: PH) S J = true) :
    ∀ (Y : List R), L1Full.Good K O Y → Y.length = Mk + 2 →
      FlowCmp.Below K O Y (RefB.refL K O F (fun n => cN K (HeatLadder.coN K1 n)) (P1 + 2) (RefScalar.rat K O F a1 d1) (Mk + 1)) →
      FlowCmp.Below K O (FlowStep.mk K O F Y Mk)
        (RefB.refL K O F (fun n => cN K (HeatLadder.coN K2 n)) (P2 + 2) (RefScalar.rat K O F a2 d2) (4 * Mk + 4)) := by
  intro Y hYg hYl hYb
  have sc1 := RefScalar.package K O F h1 h10 a1 d1 c1 e1 w1 ha1 hd1 he1 hw1 hew1 hR1
  have sc2 := RefScalar.package K O F h1 h10 a2 d2 c2 e2 w2 ha2 hd2 he2 hw2 hew2 hR2
  have hra1 := RefScalar.rat_mul K O F h1 h10 a1 d1 hd1
  have hρc1 := RefScalar.rat_mul K O F h1 h10 c1 e1 he1
  have hra2 := RefScalar.rat_mul K O F h1 h10 a2 d2 hd2
  have hρc2 := RefScalar.rat_mul K O F h1 h10 c2 e2 he2
  have r10 := RefScalar.rat_nn K O F h1 h10 a1 d1 hd1
  have r1n := RefScalar.rat_ne K O F h1 h10 a1 d1 ha1 hd1
  have r20 := RefScalar.rat_nn K O F h1 h10 a2 d2 hd2
  have r2n := RefScalar.rat_ne K O F h1 h10 a2 d2 ha2 hd2
  have hNE1 : P1 + 2 ≤ Mk + 1 := Nat.le_trans (Nat.le_add_right _ 2) hP1
  -- the references
  have G1 := RefGood.ref_good K O F h1 h10 K1 P1 _ _ (Mk + 1) a1 d1 c1 e1 hP1 r10 r1n (fun k => (sc1.1 k).1)
    (fun k => (sc1.1 k).2) hra1 hd1 hρc1 he1 (sc1.2.1 (Mk + 1)) pos1 vv1 j11 j21 ry1 base1
  have A1 := RefGood.ref_anon K O F h1 K1 (P1 + 2) _ _ (Mk + 1) hNE1
    (rat_le_one K O F h1 h10 c1 e1 he1 (Nat.le_trans (by lib_nat_le : c1 ≤ 2 * c1) (Nat.le_of_lt h2c1)))
    (fun m => ⟨(sc1.2.1 (Mk + 1) m).1, (sc1.2.1 (Mk + 1) m).2.1⟩) G1.1 an1
  have G2 := RefGood.ref_good K O F h1 h10 K2 P2 _ _ (4 * Mk + 4) a2 d2 c2 e2 hP2 r20 r2n (fun k => (sc2.1 k).1)
    (fun k => (sc2.1 k).2) hra2 hd2 hρc2 he2 (sc2.2.1 (4 * Mk + 4)) pos2 vv2 j12 j22 ry2 base2
  -- the junction lower bound λ = PL_J / S
  obtain ⟨t, ht⟩ := LibNatSub.le_ex hJ
  have zl := PairLo.z_lower K O F h1 h10 _ PL PH S a2 d2 J hS hra2 hd2 pl ph (fun k => (sc2.1 k).1) (fun k => (sc2.1 k).2)
    sc2.2.2 ps (4 * Mk + 4) (P2 + 2) t ht
  have hlam := RefScalar.rat_mul K O F h1 h10 (HeatLadder.coN PL J) S hS
  have sp := SU2CharExp.pos_of_ge_one K O h1 h10 S hS
  have hz2 : O.le (RefScalar.rat K O F (HeatLadder.coN PL J) S) (RefB.zB K O F (RefScalar.rat K O F a2 d2) (4 * Mk + 4) (P2 + 2)) := by
    refine O.pos_cancel _ _ _ sp.1 sp.2 ?_
    rw [hlam]; exact zl
  -- sizes
  obtain ⟨Tm, hTm⟩ := LibNatSub.le_ex hLb
  have hP2' : P2 + 2 ≤ 4 * Mk + 4 := Nat.le_trans (Nat.le_add_right _ 2) hP2
  obtain ⟨T2, hT2⟩ := LibNatSub.le_ex hP2'
  have hN2 : P2 + 2 < 4 * Mk + 4 := Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_trans (Nat.le_succ _) hP2)
  exact RefRung.rung_rr K O F h1 h10 Y Mk K1 K2 Hlo Hup (P1 + 2) (P2 + 2) T T2 Tm M0 err τ a1 d1 c1 e1
    (HeatLadder.coN PL J) S _ _ _ hYg hYl hYb G1 A1 G2 r10 hra1 hd1 hρc1 he1 h2c1 (sc1.2.1 (Mk + 1)) r20 r2n
    _ hlam hS (fun k => (sc2.1 k).1) (fun k => (sc2.1 k).2) hz2 hlo hupl hNT hN1 hTm hT2 hN2 cl tl cu tu tauN mass ok jn

end RefLadderG

#print axioms RefLadderG.rat_le_one
#print axioms RefLadderG.rung_fullG

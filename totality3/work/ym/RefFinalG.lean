/-
  ym/RefFinalG — T45, G78j route (B): the Wilson start and the end of the ladder for references checked by
  RefDataG.refOKG (no fixed bound on the junction): copies of WStartGen.wstart_gen and RefFinal.end_of_ok.
  Lean 4 core only, no axioms.
-/
import ym.WStartGen
import ym.RefFinal
import ym.RefDataG

namespace RefFinalG

open YMChain LinkIntegral SU2Char HeatPair MigdalCone SU2CharExp WStartRef

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) (F : OField.OF K O)

/-- **the start below Ref 0** (any truncation Kk, any bound t ≤ Tn, the v-good property of the Wilson list given) -/
theorem wstart_genG (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (t : R) (ht0 : O.le K.zero t) (htne : t ≠ K.zero)
    (Kk Tn : Nat) (ht4 : O.le t (cN K Tn)) (M : Nat) (hg : L1Full.Good K O (WilsonCone.wl K O F t Kk (M + 2)))
    (K0 : List Nat) (P a d c e w : Nat) (hMP : P + 4 ≤ M + 1)
    (r0 : RefDataG.refOKG K0 P a d c e w = true) (den a1 b1 : Nat) (rest : List Nat) (hden : 1 ≤ den)
    (hs : smallOK K0 a1 den (P + 2) = true) (hcov : coverOK K0 (Kk + 1) (P + 2) den (a1 :: b1 :: rest) = true)
    (hlast : lastN b1 rest = Tn * den) (hNj : Tn * d ≤ (P + 2 + 1) * a) :
    FlowCmp.Below K O (WilsonCone.wl K O F t Kk (M + 2))
      (RefB.refL K O F (fun n => cN K (HeatLadder.coN K0 n)) (P + 2) (RefScalar.rat K O F a d) (M + 1)) := by
  obtain ⟨_, _, _, _, _, _, _, ha, hd, he, hw, hew, hR, _, _⟩ := RefDataG.refOKG_sound K0 P a d c e w r0
  have sc := RefScalar.package K O F h1 h10 a d c e w ha hd he hw hew hR
  have r00 := RefScalar.rat_nn K O F h1 h10 a d hd
  have r0n := RefScalar.rat_ne K O F h1 h10 a d ha hd
  have hdd : ∀ k, O.le K.zero (RefB.den K O F (RefScalar.rat K O F a d) k) := fun k => (sc.1 k).1
  have hdn : ∀ k, RefB.den K O F (RefScalar.rat K O F a d) k ≠ K.zero := fun k => (sc.1 k).2
  -- the Wilson list
  have c0 := WilsonGood.cS_nn K O F h1 h10 t ht0 0 (Kk + 1)
  have c0ne := WilsonGood.c_ne K O F h1 h10 t ht0 htne 0 Kk
  have i0 := F.inv_pos _ c0 c0ne
  -- sizes: N = P + 2, M + 1 = N + T
  have hNE : P + 2 ≤ M + 1 := Nat.le_trans (Nat.le_add_right _ 2) hMP
  obtain ⟨T, hT⟩ := LibNatSub.le_ex hNE
  have hYl : (WilsonCone.wl K O F t Kk (M + 2)).length = P + 2 + T + 1 := by
    unfold WilsonCone.wl; rw [WilsonGood.len_lmap, show M + 2 = M + 1 + 1 from rfl, hT]
  have hM'l : (RefB.refL K O F (fun n => cN K (HeatLadder.coN K0 n)) (P + 2) (RefScalar.rat K O F a d) (M + 1)).length
      = P + 2 + T + 1 := by
    rw [RefB.refL_len, hT]
  -- head cross inequalities
  have hhead : ∀ n, n < P + 2 →
      O.le (K.mul (co K (WilsonCone.wl K O F t Kk (M + 2)) (n + 1))
        (co K (RefB.refL K O F (fun n => cN K (HeatLadder.coN K0 n)) (P + 2) (RefScalar.rat K O F a d) (M + 1)) n))
      (K.mul (co K (WilsonCone.wl K O F t Kk (M + 2)) n)
        (co K (RefB.refL K O F (fun n => cN K (HeatLadder.coN K0 n)) (P + 2) (RefScalar.rat K O F a d) (M + 1)) (n + 1))) := by
    intro n hn
    have hn1 : n + 1 < M + 2 := Nat.lt_of_le_of_lt hn (Nat.lt_of_le_of_lt hNE (Nat.lt_succ_self _))
    have hn0 : n < M + 2 := Nat.lt_trans (Nat.lt_succ_self n) hn1
    rw [RefGood.co_head K O F K0 (P + 2) _ (M + 1) n hNE (Nat.le_of_lt hn),
      RefGood.co_head K O F K0 (P + 2) _ (M + 1) (n + 1) hNE hn]
    unfold WilsonCone.wl
    rw [RatioStep.co_lmap K _ (M + 2) 0 (n + 1) hn1, RatioStep.co_lmap K _ (M + 2) 0 n hn0, Nat.zero_add, Nat.zero_add]
    have x := WStartGen.cross_gen K O F h1 h10 Kk Tn K0 (P + 2) den a1 b1 rest hden hs hcov hlast t ht0 ht4 n hn
    have y := O.mul_le_mul_right _ _ (F.inv (cS K O F t 0 (Kk + 1))) x i0
    exact O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ (by lib_ring)) (O.le_trans _ _ _ y (TripleE.le_of_eq' K O _ _ (by lib_ring)))
  -- the tail of Ref 0
  have zp := RefTail.z_pos K O F h10 _ r00 r0n hdd hdn (M + 1)
  have hN : O.le (RatioSeq.yr K O F (WilsonCone.wl K O F t Kk (M + 2)) (P + 2))
      (RefB.zB K O F (RefScalar.rat K O F a d) (M + 1) (P + 2)) := by
    have hNL : P + 2 < M + 2 := Nat.lt_of_le_of_lt hNE (Nat.lt_succ_self _)
    have y := WilsonStartB.wl_yr_le K O F h1 h10 t _ ht0 htne Tn a d (P + 2) hd ht4 (RefScalar.rat_mul K O F h1 h10 a d hd)
      hNj Kk (M + 2) hg hNL
    have hlt : P + 2 < M + 1 := Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_trans (Nat.le_add_right _ 1) hMP)
    exact O.le_trans _ _ _ y ((sc.2.1 (M + 1) (P + 2)).2.2 hlt)
  exact RungB.below_of_ref K O F h10 _ _ hg
    (RefGood.ref_good K O F h1 h10 K0 P _ _ (M + 1) a d c e
      hMP
      r00 r0n hdd hdn (RefScalar.rat_mul K O F h1 h10 a d hd) hd (RefScalar.rat_mul K O F h1 h10 c e he) he (sc.2.1 (M + 1))
      (RefDataG.refOKG_sound K0 P a d c e w r0).1 (RefDataG.refOKG_sound K0 P a d c e w r0).2.1
      (RefDataG.refOKG_sound K0 P a d c e w r0).2.2.1 (RefDataG.refOKG_sound K0 P a d c e w r0).2.2.2.1
      (RefDataG.refOKG_sound K0 P a d c e w r0).2.2.2.2.1 (RefDataG.refOKG_sound K0 P a d c e w r0).2.2.2.2.2.1)
    (P + 2) T hYl hM'l hhead (RefB.zB K O F (RefScalar.rat K O F a d) (M + 1))
    (fun n hn => RefTail.ref_ratio K O F _ (P + 2) _ (M + 1) n hn) (fun k => (zp (P + 2 + k)).1)
    (fun k hk => (zp (P + 2 + k)).2 (by rw [hT]; exact Nat.add_lt_add_left hk (P + 2)))
    (fun k hk => RefTail.z_dec_le K O F h10 _ r00 r0n hdd hdn (M + 1) (P + 2 + k)
      (by rw [hT, show P + 2 + k + 1 = P + 2 + (k + 1) by lib_nat]; exact Nat.add_le_add_left hk (P + 2)))
    (fun k hk => by
      have v := RefB.zB_vv K O F _ (M + 1) (P + 2 + k)
        (by rw [hT, show P + 2 + k + 2 = P + 2 + (k + 2) by lib_nat]; exact Nat.add_le_add_left hk (P + 2)) hdn
      rw [show P + 2 + (k + 1) = P + 2 + k + 1 by lib_nat, show P + 2 + (k + 2) = P + 2 + k + 2 by lib_nat]
      exact v)
    (RefB.zB_ge K O F _ (M + 1) (P + 2 + T) (Nat.le_of_eq hT)) hN

/-- the end reference from its Bool data -/
theorem end_of_okG (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (H : List Nat) (P a d c e w E : Nat)
    (r : RefDataG.refOKG H P a d c e w = true) (hPE : P + 4 ≤ E) (hend : RefEnd.endOK H (P + 2) = true) (h7 : 7 * c ≤ e) :
    RatioStep.RC K O (RefScalar.rat K O F 1 7)
      (RefB.refL K O F (fun n => cN K (HeatLadder.coN H n)) (P + 2) (RefScalar.rat K O F a d) E) := by
  obtain ⟨pos, vv, j1, j2, ry, base, _, ha, hd, he, hw, hew, hR, _, _⟩ := RefDataG.refOKG_sound H P a d c e w r
  have sc := RefScalar.package K O F h1 h10 a d c e w ha hd he hw hew hR
  have G := RefGood.ref_good K O F h1 h10 H P _ _ E a d c e hPE (RefScalar.rat_nn K O F h1 h10 a d hd)
    (RefScalar.rat_ne K O F h1 h10 a d ha hd) (fun k => (sc.1 k).1) (fun k => (sc.1 k).2)
    (RefScalar.rat_mul K O F h1 h10 a d hd) hd (RefScalar.rat_mul K O F h1 h10 c e he) he (sc.2.1 E) pos vv j1 j2 ry base
  exact RefEnd.end_rc K O F h1 h10 H P E a d c e w ha hd he hw hew hR G.1 (Nat.le_trans (Nat.le_add_right _ 2) hPE) hend h7

end RefFinalG

#print axioms RefFinalG.wstart_genG
#print axioms RefFinalG.end_of_okG

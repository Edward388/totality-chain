/-
  ym/WStartGen — T45, G78i: the Wilson start below the first reference for any truncation Kk and any bound t ≤ Tn
  (the v-good property of the Wilson list is a hypothesis: WilsonGood4.wl_good8 / wl_good16 / wl_good64). Same proof
  as WStartRef.wstart: small t by the termwise ratio, a chain of t-cells up to Tn, the junction Tn/(N+1) ≤ a/d ≤ z_N.
  Lean 4 core only, no axioms.
-/
import ym.WStartRef

namespace WStartGen

open YMChain LinkIntegral SU2Char HeatPair MigdalCone SU2CharExp WStartRef

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) (F : OField.OF K O)

/-- **all 0 ≤ t ≤ Tn**: small t up to the first grid point, then the chain of cells up to Tn -/
theorem cross_gen (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Kk Tn : Nat) (H : List Nat) (N den a b : Nat) (rest : List Nat)
    (hden : 1 ≤ den) (hs : smallOK H a den N = true) (hcov : coverOK H (Kk + 1) N den (a :: b :: rest) = true)
    (hlast : lastN b rest = Tn * den) (t : R) (ht0 : O.le K.zero t) (ht4 : O.le t (cN K Tn)) (n : Nat) (hn : n < N) :
    O.le (K.mul (cS K O F t (n + 1) (Kk + 1)) (cN K (HeatLadder.coN H n))) (K.mul (cS K O F t n (Kk + 1)) (cN K (HeatLadder.coN H (n + 1)))) := by
  cases O.le_total (K.mul t (cN K den)) (cN K a) with
  | inl hl => exact small K O F h1 h10 H (Kk + 1) N a den hden hs t ht0 hl n hn
  | inr hg =>
    refine cover_sound K O F h1 h10 H (Kk + 1) N den hden rest a b hcov t hg ?_ n hn
    rw [hlast, SU2CharExp.cN_mul]
    exact O.mul_le_mul_right _ _ _ ht4 (SU2CharExp.cN_nn K O h1 den)

/-- **the start below Ref 0** (any truncation Kk, any bound t ≤ Tn, the v-good property of the Wilson list given) -/
theorem wstart_gen (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (t : R) (ht0 : O.le K.zero t) (htne : t ≠ K.zero)
    (Kk Tn : Nat) (ht4 : O.le t (cN K Tn)) (M : Nat) (hg : L1Full.Good K O (WilsonCone.wl K O F t Kk (M + 2)))
    (K0 : List Nat) (P a d c e w : Nat) (hMP : P + 4 ≤ M + 1)
    (r0 : RefData.refOK K0 P a d c e w = true) (den a1 b1 : Nat) (rest : List Nat) (hden : 1 ≤ den)
    (hs : smallOK K0 a1 den (P + 2) = true) (hcov : coverOK K0 (Kk + 1) (P + 2) den (a1 :: b1 :: rest) = true)
    (hlast : lastN b1 rest = Tn * den) (hNj : Tn * d ≤ (P + 2 + 1) * a) :
    FlowCmp.Below K O (WilsonCone.wl K O F t Kk (M + 2))
      (RefB.refL K O F (fun n => cN K (HeatLadder.coN K0 n)) (P + 2) (RefScalar.rat K O F a d) (M + 1)) := by
  obtain ⟨_, _, _, _, _, _, _, ha, hd, he, hw, hew, hR, _, _⟩ := RefData.refOK_sound K0 P a d c e w r0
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
    have x := cross_gen K O F h1 h10 Kk Tn K0 (P + 2) den a1 b1 rest hden hs hcov hlast t ht0 ht4 n hn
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
      (RefData.refOK_sound K0 P a d c e w r0).1 (RefData.refOK_sound K0 P a d c e w r0).2.1
      (RefData.refOK_sound K0 P a d c e w r0).2.2.1 (RefData.refOK_sound K0 P a d c e w r0).2.2.2.1
      (RefData.refOK_sound K0 P a d c e w r0).2.2.2.2.1 (RefData.refOK_sound K0 P a d c e w r0).2.2.2.2.2.1)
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

/-- t ≤ T gives t² ≤ T² -/
theorem sq_le (h1 : O.le K.zero K.one) (t : R) (ht0 : O.le K.zero t) (T : Nat) (ht : O.le t (cN K T)) :
    O.le (K.mul t t) (cN K (T * T)) := by
  have u := O.mul_le_mul_right _ _ t ht ht0
  have v := O.mul_le_mul_right _ _ (cN K T) ht (SU2CharExp.cN_nn K O h1 T)
  rw [SU2CharExp.cN_mul]
  exact O.le_trans _ _ _ u (O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ (by lib_ring)) v)

end WStartGen

#print axioms WStartGen.cross_gen
#print axioms WStartGen.wstart_gen
#print axioms WStartGen.sq_le

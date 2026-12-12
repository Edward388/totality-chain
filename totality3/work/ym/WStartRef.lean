/-
  ym/WStartRef — T45, G78g route (B): the Wilson start (β = 2t ≤ 8, truncation 29) lies below the first reference
  Ref 0 = refL (K0 head, junction P + 2, end ratio a/d, last index M + 1) for every 0 < t ≤ 4. Head cross
  inequalities: for t ≤ t0 = a0/den from the termwise ratio (n+1)c_{n+1} ≤ t c_n (WilsonHeatStart) and the check
  a0·K_n ≤ den·(n+1)·K_{n+1}; for t ∈ [t0, 4] from a chain of t-cells (WilsonHeatLR.cellOK). Junction: the Wilson
  ratio at N is ≤ T/(N+1) ≤ a/d ≤ z_N (WilsonStartB.wl_yr_le, RefScalar.package). Lean 4 core only, no axioms.
-/
import ym.RefData
import ym.WilsonStartB
import ym.WilsonHeatLR
import ym.WilsonHeatStart

namespace WStartRef

open YMChain LinkIntegral SU2Char HeatPair MigdalCone SU2CharExp

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) (F : OField.OF K O)

/-- the last point of a chain -/
def lastN : Nat → List Nat → Nat
  | a, [] => a
  | _, b :: rest => lastN b rest

/-- consecutive t-cells [p_i/den, p_{i+1}/den] -/
def coverOK (H : List Nat) (Kk N den : Nat) : List Nat → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => WilsonHeatLR.cellOK a den b den Kk H N && coverOK H Kk N den (b :: rest)

/-- the small-t check a0·K_n ≤ den·(n+1)·K_{n+1}, n < N -/
def smallOK (H : List Nat) (a0 den : Nat) : Nat → Bool
  | 0 => true
  | N + 1 => smallOK H a0 den N && Nat.ble (a0 * HeatLadder.coN H N) (den * ((N + 1) * HeatLadder.coN H (N + 1)))

theorem smallOK_le (H : List Nat) (a0 den : Nat) : ∀ N, smallOK H a0 den N = true → ∀ n, n < N →
    a0 * HeatLadder.coN H n ≤ den * ((n + 1) * HeatLadder.coN H (n + 1))
  | 0, _, n, hn => absurd hn (Nat.not_lt_zero n)
  | N + 1, h, n, hn => by
    have h' := RefBounds.and_true' _ _ h
    cases Nat.lt_or_ge n N with
    | inl hl => exact smallOK_le H a0 den N h'.1 n hl
    | inr hg => rw [Nat.le_antisymm (Nat.le_of_lt_succ hn) hg]; exact Nat.le_of_ble_eq_true h'.2

/-- t between two grid points as reals -/
theorem rat_le_of (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (a den : Nat) (hden : 1 ≤ den) (t : R)
    (h : O.le (cN K a) (K.mul t (cN K den))) : O.le (RefScalar.rat K O F a den) t := by
  have p := SU2CharExp.pos_of_ge_one K O h1 h10 den hden
  refine O.pos_cancel _ _ _ p.1 p.2 ?_
  rw [RefScalar.rat_mul K O F h1 h10 a den hden]; exact h

theorem le_rat_of (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (a den : Nat) (hden : 1 ≤ den) (t : R)
    (h : O.le (K.mul t (cN K den)) (cN K a)) : O.le t (RefScalar.rat K O F a den) := by
  have p := SU2CharExp.pos_of_ge_one K O h1 h10 den hden
  refine O.pos_cancel _ _ _ p.1 p.2 ?_
  rw [RefScalar.rat_mul K O F h1 h10 a den hden]; exact h

/-- **one cell** -/
theorem cell (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (H : List Nat) (Kk N den a b : Nat) (hden : 1 ≤ den)
    (hc : WilsonHeatLR.cellOK a den b den Kk H N = true) (t : R)
    (ha : O.le (cN K a) (K.mul t (cN K den))) (hb : O.le (K.mul t (cN K den)) (cN K b)) (n : Nat) (hn : n < N) :
    O.le (K.mul (cS K O F t (n + 1) Kk) (cN K (HeatLadder.coN H n))) (K.mul (cS K O F t n Kk) (cN K (HeatLadder.coN H (n + 1)))) :=
  WilsonHeatLR.wl_cell_nat K O F h1 h10 t _ _ (RefScalar.rat_nn K O F h1 h10 a den hden)
    (rat_le_of K O F h1 h10 a den hden t ha) (le_rat_of K O F h1 h10 b den hden t hb) a den b den n Kk _ _ hden hden
    (RefScalar.rat_mul K O F h1 h10 a den hden) (RefScalar.rat_mul K O F h1 h10 b den hden)
    (WilsonHeatLR.cellOK_le a den b den Kk H N hc n hn)

/-- **a chain of cells covers [p_0, last]** -/
theorem cover_sound (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (H : List Nat) (Kk N den : Nat) (hden : 1 ≤ den) :
    ∀ (rest : List Nat) (a b : Nat), coverOK H Kk N den (a :: b :: rest) = true → ∀ t : R,
      O.le (cN K a) (K.mul t (cN K den)) → O.le (K.mul t (cN K den)) (cN K (lastN b rest)) → ∀ n, n < N →
      O.le (K.mul (cS K O F t (n + 1) Kk) (cN K (HeatLadder.coN H n))) (K.mul (cS K O F t n Kk) (cN K (HeatLadder.coN H (n + 1))))
  | [], a, b, h, t, ha, hb, n, hn => by
    have h' := RefBounds.and_true' _ _ h
    exact cell K O F h1 h10 H Kk N den a b hden h'.1 t ha hb n hn
  | c :: rest, a, b, h, t, ha, hb, n, hn => by
    have h' := RefBounds.and_true' _ _ h
    cases O.le_total (K.mul t (cN K den)) (cN K b) with
    | inl hl => exact cell K O F h1 h10 H Kk N den a b hden h'.1 t ha hl n hn
    | inr hg => exact cover_sound h1 h10 H Kk N den hden rest b c h'.2 t hg hb n hn

/-- **small t** -/
theorem small (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (H : List Nat) (Kk N a0 den : Nat) (hden : 1 ≤ den)
    (hs : smallOK H a0 den N = true) (t : R) (ht0 : O.le K.zero t) (ht : O.le (K.mul t (cN K den)) (cN K a0))
    (n : Nat) (hn : n < N) :
    O.le (K.mul (cS K O F t (n + 1) Kk) (cN K (HeatLadder.coN H n))) (K.mul (cS K O F t n Kk) (cN K (HeatLadder.coN H (n + 1)))) := by
  have p := SU2CharExp.pos_of_ge_one K O h1 h10 den hden
  refine WilsonHeatStart.lr_from_ratio K O h1 h10 n t _ _ _ _ (WilsonGood.cS_nn K O F h1 h10 t ht0 n Kk)
    (SU2CharExp.cN_nn K O h1 _) (WilsonHeatStart.cS_ratio K O F h1 h10 t ht0 n Kk) ?_
  -- t·K_n ≤ (n+1)·K_{n+1}: multiply by den
  refine O.pos_cancel _ _ _ p.1 p.2 ?_
  have c := SU2CharExp.cN_mono K O h1 _ _ (smallOK_le H a0 den N hs n hn)
  rw [SU2CharExp.cN_mul, SU2CharExp.cN_mul, SU2CharExp.cN_mul] at c
  have u := O.mul_le_mul_right _ _ (cN K (HeatLadder.coN H n)) ht (SU2CharExp.cN_nn K O h1 _)
  exact O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ (by lib_ring)) (O.le_trans _ _ _ u
    (O.le_trans _ _ _ c (TripleE.le_of_eq' K O _ _ (by lib_ring))))

/-- **all 0 ≤ t ≤ 4**: small t up to the first grid point, then the chain of cells up to 4 -/
theorem cross_all (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (H : List Nat) (N den a b : Nat) (rest : List Nat)
    (hden : 1 ≤ den) (hs : smallOK H a den N = true) (hcov : coverOK H (28 + 1) N den (a :: b :: rest) = true)
    (hlast : lastN b rest = 4 * den) (t : R) (ht0 : O.le K.zero t) (ht4 : O.le t (cN K 4)) (n : Nat) (hn : n < N) :
    O.le (K.mul (cS K O F t (n + 1) (28 + 1)) (cN K (HeatLadder.coN H n))) (K.mul (cS K O F t n (28 + 1)) (cN K (HeatLadder.coN H (n + 1)))) := by
  cases O.le_total (K.mul t (cN K den)) (cN K a) with
  | inl hl => exact small K O F h1 h10 H (28 + 1) N a den hden hs t ht0 hl n hn
  | inr hg =>
    refine cover_sound K O F h1 h10 H (28 + 1) N den hden rest a b hcov t hg ?_ n hn
    rw [hlast, SU2CharExp.cN_mul]
    exact O.mul_le_mul_right _ _ _ ht4 (SU2CharExp.cN_nn K O h1 den)

/-- **the start below Ref 0** -/
theorem wstart (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (t : R) (ht0 : O.le K.zero t) (htne : t ≠ K.zero)
    (ht4 : O.le t (cN K 4)) (M : Nat) (hM : 63 ≤ M) (K0 : List Nat) (P a d c e w : Nat)
    (r0 : RefData.refOK K0 P a d c e w = true) (den a1 b1 : Nat) (rest : List Nat) (hden : 1 ≤ den)
    (hs : smallOK K0 a1 den (P + 2) = true) (hcov : coverOK K0 (28 + 1) (P + 2) den (a1 :: b1 :: rest) = true)
    (hlast : lastN b1 rest = 4 * den) (hNj : 4 * d ≤ (P + 2 + 1) * a) :
    FlowCmp.Below K O (WilsonCone.wl K O F t 28 (M + 2))
      (RefB.refL K O F (fun n => cN K (HeatLadder.coN K0 n)) (P + 2) (RefScalar.rat K O F a d) (M + 1)) := by
  obtain ⟨_, _, _, _, _, _, _, ha, hd, he, hw, hew, hR, _, hP⟩ := RefData.refOK_sound K0 P a d c e w r0
  have sc := RefScalar.package K O F h1 h10 a d c e w ha hd he hw hew hR
  have r00 := RefScalar.rat_nn K O F h1 h10 a d hd
  have r0n := RefScalar.rat_ne K O F h1 h10 a d ha hd
  have hdd : ∀ k, O.le K.zero (RefB.den K O F (RefScalar.rat K O F a d) k) := fun k => (sc.1 k).1
  have hdn : ∀ k, RefB.den K O F (RefScalar.rat K O F a d) k ≠ K.zero := fun k => (sc.1 k).2
  -- the Wilson list
  have ht16 : O.le (K.mul t t) (cN K 16) := by
    have u := O.mul_le_mul_right _ _ t ht4 ht0
    have v := O.mul_le_mul_right _ _ (cN K 4) ht4 (SU2CharExp.cN_nn K O h1 4)
    rw [show (16 : Nat) = 4 * 4 from rfl, SU2CharExp.cN_mul]
    exact O.le_trans _ _ _ u (O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ (by lib_ring)) v)
  have hL : 65 ≤ M + 2 := Nat.le_trans (by decide : 65 ≤ 63 + 2) (Nat.add_le_add_right hM 2)
  have hg := WilsonGood4.wl_good8 K O F h1 h10 t ht0 htne ht16 (M + 2) hL
  have c0 := WilsonGood.cS_nn K O F h1 h10 t ht0 0 (28 + 1)
  have c0ne := WilsonGood.c_ne K O F h1 h10 t ht0 htne 0 28
  have i0 := F.inv_pos _ c0 c0ne
  -- sizes: N = P + 2, M + 1 = N + T
  have hNE : P + 2 ≤ M + 1 := Nat.le_trans (Nat.add_le_add_right hP 2) (Nat.le_trans (by decide : 60 + 2 ≤ 63 + 1)
    (Nat.add_le_add_right hM 1))
  obtain ⟨T, hT⟩ := LibNatSub.le_ex hNE
  have hYl : (WilsonCone.wl K O F t 28 (M + 2)).length = P + 2 + T + 1 := by
    unfold WilsonCone.wl; rw [WilsonGood.len_lmap, show M + 2 = M + 1 + 1 from rfl, hT]
  have hM'l : (RefB.refL K O F (fun n => cN K (HeatLadder.coN K0 n)) (P + 2) (RefScalar.rat K O F a d) (M + 1)).length
      = P + 2 + T + 1 := by
    rw [RefB.refL_len, hT]
  -- head cross inequalities
  have hhead : ∀ n, n < P + 2 →
      O.le (K.mul (co K (WilsonCone.wl K O F t 28 (M + 2)) (n + 1))
        (co K (RefB.refL K O F (fun n => cN K (HeatLadder.coN K0 n)) (P + 2) (RefScalar.rat K O F a d) (M + 1)) n))
      (K.mul (co K (WilsonCone.wl K O F t 28 (M + 2)) n)
        (co K (RefB.refL K O F (fun n => cN K (HeatLadder.coN K0 n)) (P + 2) (RefScalar.rat K O F a d) (M + 1)) (n + 1))) := by
    intro n hn
    have hn1 : n + 1 < M + 2 := Nat.lt_of_le_of_lt hn (Nat.lt_of_le_of_lt hNE (Nat.lt_succ_self _))
    have hn0 : n < M + 2 := Nat.lt_trans (Nat.lt_succ_self n) hn1
    rw [RefGood.co_head K O F K0 (P + 2) _ (M + 1) n hNE (Nat.le_of_lt hn),
      RefGood.co_head K O F K0 (P + 2) _ (M + 1) (n + 1) hNE hn]
    unfold WilsonCone.wl
    rw [RatioStep.co_lmap K _ (M + 2) 0 (n + 1) hn1, RatioStep.co_lmap K _ (M + 2) 0 n hn0, Nat.zero_add, Nat.zero_add]
    have x := cross_all K O F h1 h10 K0 (P + 2) den a1 b1 rest hden hs hcov hlast t ht0 ht4 n hn
    have y := O.mul_le_mul_right _ _ (F.inv (cS K O F t 0 (28 + 1))) x i0
    exact O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ (by lib_ring)) (O.le_trans _ _ _ y (TripleE.le_of_eq' K O _ _ (by lib_ring)))
  -- the tail of Ref 0
  have zp := RefTail.z_pos K O F h10 _ r00 r0n hdd hdn (M + 1)
  have hN : O.le (RatioSeq.yr K O F (WilsonCone.wl K O F t 28 (M + 2)) (P + 2))
      (RefB.zB K O F (RefScalar.rat K O F a d) (M + 1) (P + 2)) := by
    have hNL : P + 2 < M + 2 := Nat.lt_of_le_of_lt hNE (Nat.lt_succ_self _)
    have y := WilsonStartB.wl_yr_le K O F h1 h10 t _ ht0 htne 4 a d (P + 2) hd ht4 (RefScalar.rat_mul K O F h1 h10 a d hd)
      hNj 28 (M + 2) hg hNL
    have hlt : P + 2 < M + 1 := Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_trans (Nat.add_le_add_right hP 3)
      (Nat.le_trans (by decide : 60 + 3 ≤ 63 + 1) (Nat.add_le_add_right hM 1)))
    exact O.le_trans _ _ _ y ((sc.2.1 (M + 1) (P + 2)).2.2 hlt)
  exact RungB.below_of_ref K O F h10 _ _ hg
    (RefGood.ref_good K O F h1 h10 K0 P _ _ (M + 1) a d c e
      (Nat.le_trans (Nat.add_le_add_right hP 4) (Nat.le_trans (by decide : 60 + 4 ≤ 63 + 1) (Nat.add_le_add_right hM 1)))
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

end WStartRef

#print axioms WStartRef.smallOK_le
#print axioms WStartRef.rat_le_of
#print axioms WStartRef.le_rat_of
#print axioms WStartRef.cell
#print axioms WStartRef.cover_sound
#print axioms WStartRef.small
#print axioms WStartRef.cross_all
#print axioms WStartRef.wstart

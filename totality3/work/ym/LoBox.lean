/-
  ym/LoBox — T45, CL1-b3 (Band0, region of BandP, step 47m-12r): the lower bound of the kernel of the box at shifted points.
  This is the condition Lo of ym/ExchTwo for the kernel of ym/KerPt.  A tree link of a point near the base is near 1, and it stays near 1 after a small shift.
    mv1      |u r - 1| ≤ |u - 1| + |r - 1|
    tt_s     t = (1 - re)/2 ≤ τ for |u - 1|² ≤ 4 τ
    s3_b s6_b   the sums over the tree links for t ≤ τ, with the number of the links
    lo       **θ E(Ma - En(x', y')) ≤ V(x', y') at the shifted points**, for θ c^(J+2) E(3 J τ²) ≤ 1, J the length of the list of the tree links
  Lean 4 core only, no axioms.
-/
import ym.StepCut
import ym.StepPair

namespace LoBox

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec (to_sub of_cert nn_add)
open TwistGap (V3 H4 qn qm qc)
open SheetSum (qo)
open GaussSum CellLoss
open PlaqMove (Nb)
open CurlMove (Sm)
open SliceGp (Un Cf vl vl_un)
open EnBase (Cp E0 pt)
open GaugeNear (di)
open SU2Char (cN)
open GaugeAct (ul Cl)
open TreeExp
open KerPt (tl LL rep tt lx ar Vp)
open ExpGain (ex ex_nn)
open ExpSwap (Bd)
open StpBox (Pe rp Sh)
open PtVec (Nr shf)

/-- **the size of a product** -/
theorem mv1 (u r : H4 Q) (β c : Q) (hu : Sm ratR ratO β u) (hr : Sm ratR ratO c r) : Nb ratR ratO (di ratR (qm ratR u r) (qo ratR)) (ratR.add β c) := by
  have a1 : Nb ratR ratO (di ratR (qm ratR u r) (qm ratR (qo ratR) r)) β := NearStep.nb_e ratR ratO (NearStep.di_r ratR r u (qo ratR) hr.un) hu.nb
  have a2 : Nb ratR ratO (di ratR (qm ratR (qo ratR) r) (qo ratR)) c := by
    rw [FlatStep.one_qm']
    exact hr.nb
  exact NearStep.tri ratR ratO PolyLoss.rtQ _ _ _ _ _ a1 a2

/-- **the number of a link near 1** -/
theorem tt_s (u : Un ratR) (z τ : Q) (h : Nb ratR ratO (di ratR u.1 (qo ratR)) z) (hz : ratO.le (ratR.mul z z) (ratR.mul (cN ratR 4) τ)) : ratO.le (tt u) τ := by
  have e1 : qn ratR (di ratR u.1 (qo ratR)) = ratR.add (ratR.add ratR.one (ratR.neg u.1.w)) (ratR.add ratR.one (ratR.neg u.1.w)) := CurlMove.qn_m1 ratR u.1 u.2
  have g := ratO.le_trans _ _ _ h.2 hz
  rw [e1] at g
  have hf : ratR.add WedgeLoss.hf WedgeLoss.hf = ratR.one := WedgeLoss.hf2
  have h0 : ratO.le ratR.zero WedgeLoss.hf := StepPair.hf_nn
  refine of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ h0 h0) (to_sub ratR ratO _ _ g)) ?_
  show ratR.add τ (ratR.neg (ratR.add ratR.one (ratR.neg (ratR.mul WedgeLoss.hf (ratR.add ratR.one u.1.w))))) =
    ratR.mul (ratR.mul WedgeLoss.hf WedgeLoss.hf) (ratR.add (ratR.mul (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one ratR.zero)))) τ) (ratR.neg (ratR.add (ratR.add ratR.one (ratR.neg u.1.w)) (ratR.add ratR.one (ratR.neg u.1.w)))))
  generalize u.1.w = w
  generalize WedgeLoss.hf = c at hf
  refine Eq.trans (b := ratR.add (ratR.mul (ratR.mul (ratR.add c c) (ratR.add c c)) τ) (ratR.neg (ratR.add (ratR.add c c) (ratR.neg (ratR.mul c (ratR.add (ratR.add c c) w)))))) ?_ ?_
  · rw [hf]
    lib_ring
  · refine Eq.trans (b := ratR.add (ratR.mul (ratR.mul (ratR.add c c) (ratR.add c c)) τ) (ratR.neg (ratR.mul (ratR.add c c) (ratR.mul c (ratR.add ratR.one (ratR.neg w)))))) ?_ (by lib_ring)
    rw [hf]
    refine Eq.trans (b := ratR.add τ (ratR.neg (ratR.add (ratR.add c c) (ratR.neg (ratR.mul c (ratR.add ratR.one w)))))) ?_ (by lib_ring)
    rw [hf]
    lib_ring

/-! ## the sums -/

/-- the length of the list -/
def ln (k : Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => k + ln k m
theorem len_ap {A : Type} (l' : List A) : ∀ l : List A, (l ++ l').length = l.length + l'.length
  | [] => (Nat.zero_add _).symm
  | _ :: l => (congrArg Nat.succ (len_ap l' l)).trans (Nat.succ_add _ _).symm
theorem len_rep (t : Q) : ∀ k, (rep t k).length = k
  | 0 => rfl
  | k + 1 => congrArg Nat.succ (len_rep t k)
theorem len_ll (k : Nat) : ∀ m f, (LL k m f).length = ln k m
  | 0, _ => rfl
  | m + 1, f => by
    show (rep (tt (f 0)) k ++ LL k m (fun i => f (i + 1))).length = k + ln k m
    rw [len_ap, len_rep, len_ll k m]

theorem sq_m (t τ : Q) (t0 : ratO.le ratR.zero t) (h : ratO.le t τ) : ratO.le (ratR.mul t t) (ratR.mul τ τ) := CSGap.sq_mono ratR ratO t τ t0 h
theorem s1_b (τ : Q) : ∀ l, (∀ t, t ∈ l → ratO.le ratR.zero t ∧ ratO.le t τ) → ratO.le (S1 l) (ratR.mul (cN ratR l.length) τ)
  | [], _ => R2aAbs.leq ratR ratO _ _ (by
    show ratR.zero = ratR.mul ratR.zero τ
    lib_ring)
  | t :: l, h => of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ (h t (List.Mem.head _)).2) (to_sub ratR ratO _ _ (s1_b τ l (fun s hs => h s (List.Mem.tail _ hs))))) (by
    show ratR.add (ratR.mul (ratR.add ratR.one (cN ratR l.length)) τ) (ratR.neg (ratR.add t (S1 l))) = _
    generalize cN ratR l.length = u
    generalize S1 l = v
    lib_ring)
theorem s2_b (τ : Q) : ∀ l, (∀ t, t ∈ l → ratO.le ratR.zero t ∧ ratO.le t τ) → ratO.le (S2 l) (ratR.mul (cN ratR l.length) (ratR.mul τ τ))
  | [], _ => R2aAbs.leq ratR ratO _ _ (by
    show ratR.zero = ratR.mul ratR.zero _
    lib_ring)
  | t :: l, h => of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ (sq_m t τ (h t (List.Mem.head _)).1 (h t (List.Mem.head _)).2)) (to_sub ratR ratO _ _ (s2_b τ l (fun s hs => h s (List.Mem.tail _ hs))))) (by
    show ratR.add (ratR.mul (ratR.add ratR.one (cN ratR l.length)) (ratR.mul τ τ)) (ratR.neg (ratR.add (ratR.mul t t) (S2 l))) = _
    generalize cN ratR l.length = u
    generalize S2 l = v
    lib_ring)
theorem s2_0 : ∀ l, ratO.le ratR.zero (S2 l)
  | [] => ratO.le_refl _
  | t :: l => nn_add ratR ratO _ _ (TwistGap.sq0 ratR ratO t) (s2_0 l)

/-- the bound of S3 -/
def B3 (J : Nat) (τ : Q) : Q := ratR.add (ratR.mul (cN ratR J) τ) (ratR.add (ratR.mul (cN ratR J) (ratR.mul τ τ)) (ratR.mul (cN ratR J) (ratR.mul τ τ)))
/-- the bound of S6 -/
def B6 (J : Nat) (τ : Q) : Q := ratR.add (ratR.mul (cN ratR J) (ratR.mul τ τ)) (ratR.add (ratR.mul (cN ratR J) (ratR.mul τ τ)) (ratR.mul (cN ratR J) (ratR.mul τ τ)))
theorem s3_b (τ : Q) (l : List Q) (h : ∀ t, t ∈ l → ratO.le ratR.zero t ∧ ratO.le t τ) : ratO.le (S3 l) (B3 l.length τ) := by
  rw [s3_e]
  exact ratO.add_le_add _ _ _ _ (s1_b τ l h) (ratO.add_le_add _ _ _ _ (s2_b τ l h) (s2_b τ l h))
theorem s6_b (τ : Q) (l : List Q) (h : ∀ t, t ∈ l → ratO.le ratR.zero t ∧ ratO.le t τ) : ratO.le (S6 l) (B6 l.length τ) :=
  ratO.add_le_add _ _ _ _ (s2_b τ l h) (ratO.add_le_add _ _ _ _ (s2_b τ l h) (s2_b τ l h))

/-! ## the lower bound -/

variable (nl m : Nat) (a b : Q) (s t : Nat → Nat) (L : List Nat) (P0 : List (Nat × Nat × Nat × Nat)) (hL : ∀ l, l ∈ L → l < nl) (hP : ∀ p, p ∈ P0 → Cl nl s t p)
  (k0 : Nat) (d e : Q) (M ε K0 : Q) (hM : ratO.le ratR.zero M) (hε : ratO.le ratR.zero ε) (hK : Bd M K0) (hw : ∀ x y : Cp nl m, Bd M (ar nl m a b s t L P0 x y))
  (hz : ∀ x y : Cp nl m, Bd M (ratR.add (KerPt.Ma a b L P0 K0) (ratR.neg (E0 nl m a b (cN ratR k0) s t L P0 (tl m (fun i => i)) x y))))
  (hz1 : ∀ x y : Cp nl m, ratO.le (ratR.add K0 (ar nl m a b s t L P0 x y)) M)
  (B : Cf ratR nl) (hB : ∀ i, i ∈ tl m (fun i => i) → vl ratR nl B i = qo ratR)
  (iv : V3 Q → Q) (l : Q) (hi : ∀ v, ratR.mul (CayLink.sv ratR v) (iv v) = ratR.one) (i0 : ∀ v, ratO.le ratR.zero (iv v)) (hl : ratR.add l l = ratR.one)
  (r β' τ : Q) (r0 : ratO.le ratR.zero r) (τ0 : ratO.le ratR.zero τ) (τ1 : ratO.le (ratR.add τ τ) ratR.one)
  (hτ : ratO.le (ratR.mul (ratR.add β' (ratR.add r r)) (ratR.add β' (ratR.add r r))) (ratR.mul (cN ratR 4) τ))

include hB hi i0 hl r0 hτ in
/-- **the tree links of a shifted point** -/
theorem tree (x x' : Cp nl m) (δ : VecSol.Vc Q (BoxPt.dm nl m)) (hx : Nr ratR ratO nl m β' (pt nl m B x)) (hd : Sh ratR ratO nl m r δ) (h : Pe (pt nl m B x') (shf ratR (pt nl m B x) (rp ratR nl m iv l δ)))
    (i : Nat) (hi' : i < m) : ratO.le ratR.zero (tt (ul nl x'.2 i)) ∧ ratO.le (tt (ul nl x'.2 i)) τ := by
  refine ⟨(KerPt.tt_b _).1, tt_s _ _ τ ?_ hτ⟩
  have R := StpBox.rs ratR ratO nl m iv l hi i0 hl r r0 δ hd
  have g := mv1 _ _ _ _ (hx.g i) (R.g i).1
  have e1 : (ul nl x'.2 i).1 = (pt nl m B x').g i := by
    rw [GaugeAct.ul_vl]
    show _ = qm ratR (qc ratR (vl ratR nl B i)) (vl ratR nl x'.2 i)
    rw [hB i (KerPt.mem_tl m (fun i => i) i hi')]
    have o := EnBase.can (qo ratR) (vl ratR nl x'.2 i) (by
      dsimp only [qn, qo, TwistGap.nr, TwistGap.dot]
      lib_ring)
    rw [FlatStep.one_qm'] at o
    exact o.symm
  rw [e1, h.g i]
  exact g

include hL hP hM hε hK hw hz hz1 hB hi i0 hl r0 τ1 hτ in
/-- **the condition Lo for the kernel of the box** -/
theorem lo (N : Nat) (T : T4 M ε (N + 1)) (hd : ratR.mul e d = ex (N + 1) K0) (hV : ∀ x y : Cp nl m, ratO.le ratR.zero (Vp nl m a b s t L P0 k0 d e (N + 1) x y))
    (h3 : ratO.le (B3 (ln (k0 * 4) m + ln (k0 * 4) m) τ) M) (h6 : ratO.le (B6 (ln (k0 * 4) m + ln (k0 * 4) m) τ) M) (θ : Q) (θ0 : ratO.le ratR.zero θ)
    (hθ : ratO.le (ratR.mul θ (ratR.mul (cp ε (ln (k0 * 4) m + ln (k0 * 4) m + 2)) (ex (N + 1) (B6 (ln (k0 * 4) m + ln (k0 * 4) m) τ)))) ratR.one) :
    ExchTwo.Lo nl m (vl ratR nl B) a b (cN ratR k0) s t L P0 (tl m (fun i => i)) iv l (pt nl m B) r β' (KerPt.Ma a b L P0 K0) θ (N + 1) (Vp nl m a b s t L P0 k0 d e (N + 1)) :=
  fun x y x' y' δ δ' hx hy hs hs' px py => by
  rw [EnBase.en_eq nl m a b (cN ratR k0) s t L P0 (tl m (fun i => i)) B hB x' y']
  have tx := tree nl m B hB iv l hi i0 hl r β' τ r0 hτ x x' δ hx hs px
  have ty := tree nl m B hB iv l hi i0 hl r β' τ r0 hτ y y' δ' hy hs' py
  have al : ∀ u, u ∈ lx nl m k0 x' y' → ratO.le ratR.zero u ∧ ratO.le u τ := fun u hu => by
    cases KerPt.mem_ap _ _ _ hu with
    | inl h => exact KerPt.all_ll (fun u => ratO.le ratR.zero u ∧ ratO.le u τ) _ m _ (fun i g => tx i g) u h
    | inr h => exact KerPt.all_ll (fun u => ratO.le ratR.zero u ∧ ratO.le u τ) _ m _ (fun i g => ty i g) u h
  have le : (lx nl m k0 x' y').length = ln (k0 * 4) m + ln (k0 * 4) m := by
    unfold KerPt.lx
    rw [len_ap, len_ll, len_ll]
  have hf : Hf (lx nl m k0 x' y') := fun u hu => ⟨(al u hu).1, ratO.le_trans _ _ _ (ratO.add_le_add _ _ _ _ (al u hu).2 (al u hu).2) τ1⟩
  have b3 := s3_b τ _ al
  have b6 := s6_b τ _ al
  rw [le] at b3 b6
  have low := KerPt.v_low nl m a b s t L P0 hL hP k0 d e M ε K0 hM hε hK hw hz N T hd x' y' hf (ratO.le_trans _ _ _ b3 h3) (ratO.le_trans _ _ _ b6 h6) (hz1 x' y')
  rw [le] at low
  have n6 : ratO.le ratR.zero (S6 (lx nl m k0 x' y')) := nn_add ratR ratO _ _ (s2_0 _) (nn_add ratR ratO _ _ (s2_0 _) (s2_0 _))
  have q := TrunStep.ex_mo (N + 1) _ _ n6 b6
  have c0 := cp_nn ε hε (ln (k0 * 4) m + ln (k0 * 4) m + 2)
  have V0 := hV x' y'
  have p1 := ratO.mul_nonneg _ _ θ0 (to_sub ratR ratO _ _ low)
  have p2 := ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ θ0 c0) V0) (to_sub ratR ratO _ _ q)
  have p3 := ratO.mul_nonneg _ _ V0 (to_sub ratR ratO _ _ hθ)
  refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ p1 p2) p3) ?_
  generalize Vp nl m a b s t L P0 k0 d e (N + 1) x' y' = x1
  generalize ex (N + 1) (S6 (lx nl m k0 x' y')) = x2
  generalize ex (N + 1) (B6 (ln (k0 * 4) m + ln (k0 * 4) m) τ) = x3
  generalize cp ε (ln (k0 * 4) m + ln (k0 * 4) m + 2) = x4
  generalize ex (N + 1) (ratR.add (KerPt.Ma a b L P0 K0) (ratR.neg (E0 nl m a b (cN ratR k0) s t L P0 (tl m (fun i => i)) x' y'))) = x5
  lib_ring

end LoBox
#print axioms LoBox.mv1
#print axioms LoBox.tt_s
#print axioms LoBox.len_ap
#print axioms LoBox.len_rep
#print axioms LoBox.len_ll
#print axioms LoBox.sq_m
#print axioms LoBox.s1_b
#print axioms LoBox.s2_b
#print axioms LoBox.s2_0
#print axioms LoBox.s3_b
#print axioms LoBox.s6_b
#print axioms LoBox.tree
#print axioms LoBox.lo

/-
  ym/BoxEx — T45, CL1-b3 (Band0, region of BandP, step 47m-12u): the exchange of the first points for the box, over one base.
  The theorem exch3 of ym/ExchNum is applied to the points (time links, slice) over a base B with tree links 1.  Its hypotheses are supplied by
    ym/LocKern.cu     the condition on the cut kernel, with sets which contain all points
    ym/GtUni.gtU      the bound of the terms of the path, with a constant which does not depend on the base
    ym/DelBox.bdel    the vector between the two first points
    ym/InvBox.sf_p    the shifts
  and Lo (ym/LoBox.lo) and Iv2 (ym/InvBox.iv2) are kept as hypotheses on the second kernel.
    fk       the truncated exponential of the energy, cut at the energy D of a step
    box      **the exchange of the first points of two paths from one cell**, for all end points
  Lean 4 core only, no axioms.
-/
import ym.DelBox
import ym.GtUni

namespace BoxEx

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec (to_sub of_cert nn_add)
open TwistGap (V3 H4 qn qm qc)
open SheetSum (qo)
open GaussSum CellLoss
open PlaqMove (Nb)
open SliceGp (Cf vl vl_un)
open EnBase (Cp E0 pt)
open GaugeNear (di)
open SU2Char (cN)
open KerPt (tl)
open LocKern (Ne Vb)
open StepCut (te kc)
open ExpGain (ex ex_nn)
open ExpSwap (Bd)
open NearQuad (four)
open ExchFirst (Ub)
open ExchNum (Gc)
open PtVec (Nr Er En)
open StpBox (Fl)

variable (nl m : Nat) (a b n : Q) (s t : Nat → Nat) (L : List Nat) (P : List (Nat × Nat × Nat × Nat)) (D Ma : Q) (Kt : Nat)

/-- the tree links -/
def Tr : List Nat := tl m (fun i => i)
/-- **the exponential of the energy, cut at the energy of a step** -/
def fk : Cp nl m → Cp nl m → Q := kc nl m a b n s t L P D (fun x y => ex Kt (ratR.add Ma (ratR.neg (E0 nl m a b n s t L P (tl m (fun i => i)) x y))))

theorem fk_c (x y : Cp nl m) : fk nl m a b n s t L P D Ma Kt x y = ratR.zero ∨ fk nl m a b n s t L P D Ma Kt x y = ex Kt (ratR.add Ma (ratR.neg (E0 nl m a b n s t L P (tl m (fun i => i)) x y))) := by
  cases StepCut.kc_c nl m a b n s t L P D (fun x y => ex Kt (ratR.add Ma (ratR.neg (E0 nl m a b n s t L P (tl m (fun i => i)) x y)))) x y with
  | inl e => exact Or.inl e
  | inr e => exact Or.inr e.2

theorem fk_nn (M0 : Q) (hB : ∀ x y, Bd M0 (ratR.add Ma (ratR.neg (E0 nl m a b n s t L P (tl m (fun i => i)) x y)))) (x y : Cp nl m) : ratO.le ratR.zero (fk nl m a b n s t L P D Ma Kt x y) := by
  cases fk_c nl m a b n s t L P D Ma Kt x y with
  | inl e =>
    rw [e]
    exact ratO.le_refl _
  | inr e =>
    rw [e]
    exact ex_nn Kt _ (hB x y).1

/-- **the data of the lattice**: the links of the slice, the tree links are the first m links and lead to larger vertices, the root is the vertex m -/
structure Lat : Prop where
  a0 : ratO.le ratR.zero a
  b0 : ratO.le ratR.zero b
  n0 : ratO.le ratR.zero n
  hL : ∀ l, l ∈ L → s l ≤ m ∧ t l ≤ m
  cL : ∀ l, l < nl → l ∈ L
  hs : ∀ i, i < m → s i = i
  ht : ∀ i, i < m → i < t i ∧ t i ≤ m
  hm : m ≤ nl

variable (Z : Lat nl m a b n s t L) (ia i' : Q) (ia0 : ratO.le ratR.zero ia) (in0 : ratO.le ratR.zero i') (ha : ratR.mul ia a = ratR.one) (hn : ratR.mul i' n = ratR.one)
  (p : Q) (p0 : ratO.le ratR.zero p) (iv : V3 Q → Q) (l : Q) (hi : ∀ v, ratR.mul (CayLink.sv ratR v) (iv v) = ratR.one) (i0 : ∀ v, ratO.le ratR.zero (iv v)) (hl : ratR.add l l = ratR.one)
  (r β' : Q) (r0 : ratO.le ratR.zero r) (r1 : ratO.le (ratR.add r r) ratR.one) (β0 : ratO.le ratR.zero β')
  (ε : Q) (ε0 : ratO.le ratR.zero ε) (h1 : ratO.le (Er ratR a b n L P (tl m (fun i => i)) β' (ratR.mul β' β') β' p) ε)
  (h2 : ratO.le (Er ratR a b n L P (tl m (fun i => i)) (ratR.add β' (ratR.add r r)) (ratR.add (ratR.add (ratR.mul β' β') (ratR.add (ratR.mul r r) (ratR.mul r r))) (ratR.mul β' (ratR.add r r))) (ratR.add β' (ratR.add r r)) p) ε)
  (M0 ε' Gm : Q) (hG : ratO.le ratR.zero Gm) (hM : ratO.le ratR.zero M0) (hε : ratO.le ratR.zero ε')
  (hB0 : ∀ x y : Cp nl m, Bd M0 (ratR.add Ma (ratR.neg (E0 nl m a b n s t L P (tl m (fun i => i)) x y))))

/-- the bound of the terms of a path -/
def F0 : Q := GtUni.Fu ratR a b n L P (tl m (fun i => i))

/-- the constant of the exchange over N steps -/
def Rc (ϑ κ κ' κ1 κ1' A0 A1 : Q) (N : Nat) : Q :=
  ratR.mul (EndSwap.pc ratR (fun _ => ratR.mul (ratR.mul (ratR.add ratR.one (ratR.add ε' ε')) (ex Kt (four ε))) (ratR.mul ϑ ϑ)) 0 N) (ratR.mul (ratR.add ratR.one (ratR.add ε' ε')) (ex Kt (Gc a b n L P (tl m (fun i => i)) κ κ' κ1 κ1' A0 A1 β' r)))

include Z ia0 in0 ha hn p0 hi i0 hl r0 r1 β0 ε0 h1 h2 hG hM hε hB0 in
/-- **the exchange of the first points for the box** -/
theorem box (h3 : ExchUni.Th (ratR.add M0 (ratR.add (ratR.add (F0 m a b n L P) (F0 m a b n L P)) (four ε))) ε' Kt) (tw : ExchEnd.T2 (ratR.add (ratR.add (F0 m a b n L P) (F0 m a b n L P)) Gm) ε' Kt)
    (B : Cf ratR nl) (hB : ∀ i, i ∈ tl m (fun i => i) → vl ratR nl B i = qo ratR) (fP : Fl ratR ratO (vl ratR nl B) P p)
    (N : Nat) (hN : 1 ≤ N) (w : Cp nl m → Q) (ls : List (Cp nl m)) (V2 : Cp nl m → Cp nl m → Q) (w0 : ∀ z, ratO.le ratR.zero (w z)) (V20 : ∀ x y, ratO.le ratR.zero (V2 x y))
    (θ ϑ : Q) (θ0 : ratO.le ratR.zero θ) (ϑ0 : ratO.le ratR.zero ϑ) (hθ : ratR.mul ϑ θ = ratR.one)
    (LO : ExchTwo.Lo nl m (vl ratR nl B) a b n s t L P (tl m (fun i => i)) iv l (pt nl m B) r β' Ma θ Kt V2) (IV : ExchTwo.Iv2 nl m (InvBox.sf nl m) w ls V2)
    (c0 σ : Q) (c00 : ratO.le ratR.zero c0) (cβ : ratO.le c0 β') (c2 : ratO.le (ratR.mul (ratR.add c0 c0) (ratR.add c0 c0)) (ratR.add ratR.one ratR.one)) (σ0 : ratO.le ratR.zero σ)
    (w1 : ratO.le (Ub ratR a b n L P (tl m (fun i => i)) (ratR.add (ratR.add c0 c0) (ratR.add c0 c0))) (ratR.mul a (ratR.mul σ σ)))
    (w2 : ratO.le (Ub ratR a b n L P (tl m (fun i => i)) (ratR.add (ratR.add c0 c0) (ratR.add c0 c0))) (ratR.mul n (ratR.mul σ σ)))
    (bx : ratO.le (PathSize.Bx ratR m σ) (ratR.add r r)) (bh : ratO.le (PathSize.Bh ratR m σ) (ratR.add r r))
    (κ κ' κ1 κ1' A1 : Q) (k0 : ratO.le ratR.zero κ) (k0' : ratO.le ratR.zero κ') (ke : ratR.mul κ κ' = ratR.one) (k1 : ratO.le ratR.zero κ1) (k1' : ratO.le ratR.zero κ1') (ke1 : ratR.mul κ1 κ1' = ratR.one)
    (A10 : ratO.le ratR.zero A1) (hA1 : ratO.le (Ub ratR a b n L P (tl m (fun i => i)) (ratR.add (ratR.add c0 c0) (ratR.add c0 c0))) (ratR.mul (cN ratR N) (FormSwap.tw ratR A1)))
    (hGm : ratO.le (Gc a b n L P (tl m (fun i => i)) κ κ' κ1 κ1' (Ub ratR a b n L P (tl m (fun i => i)) (ratR.add (ratR.add c0 c0) (ratR.add c0 c0))) A1 β' r) Gm)
    (y o : Cp nl m) (e : o.1 = y.1) (yh : ∀ v, v < m → Nb ratR ratO (di ratR (vl ratR m y.1 v) (qo ratR)) β')
    (yg : ∀ i, i < nl → Nb ratR ratO (di ratR (vl ratR nl y.2 i) (vl ratR nl B i)) c0) (og : ∀ i, i < nl → Nb ratR ratO (di ratR (vl ratR nl o.2 i) (vl ratR nl B i)) c0) (z z0 : Cp nl m) :
    (pow ratR w (Vb nl m te (fk nl m a b n s t L P D Ma Kt) β' B) ls N y z = ratR.zero ∨ pow ratR w (Vb nl m te (fk nl m a b n s t L P D Ma Kt) β' B) ls N o z0 = ratR.zero) ∨
      ratO.le (ratR.mul (pow ratR w (Vb nl m te (fk nl m a b n s t L P D Ma Kt) β' B) ls N y z) (pow ratR w (Vb nl m te (fk nl m a b n s t L P D Ma Kt) β' B) ls N o z0))
        (ratR.mul (Rc m a b n L P Kt r β' ε ε' ϑ κ κ' κ1 κ1' (Ub ratR a b n L P (tl m (fun i => i)) (ratR.add (ratR.add c0 c0) (ratR.add c0 c0))) A1 N) (ratR.mul (pow ratR w V2 ls N o z) (pow ratR w V2 ls N y z0))) := by
  cases LocKern.ends nl m te StepCut.te_1 (fk nl m a b n s t L P D Ma Kt) β' B w ls N y z with
  | inl q => exact Or.inl (Or.inl q)
  | inr nz =>
    cases LocKern.ends nl m te StepCut.te_1 (fk nl m a b n s t L P D Ma Kt) β' B w ls N o z0 with
    | inl q => exact Or.inl (Or.inr q)
    | inr nz0 =>
      refine Or.inr ?_
      have uB := vl_un ratR nl B
      have rt := PolyLoss.rtQ
      have r2 := nn_add ratR ratO _ _ r0 r0
      have cc := nn_add ratR ratO _ _ c00 c00
      have c4 := nn_add ratR ratO _ _ cc cc
      have U0 := fun c => ExchNum.ub_nn a b n L P (tl m (fun i => i)) Z.a0 Z.b0 Z.n0 c
      have F00 : ratO.le ratR.zero (F0 m a b n L P) := nn_add ratR ratO _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ (U0 _) (U0 _)) (nn_add ratR ratO _ _ (U0 _) (U0 _))) (U0 _)
      obtain ⟨δ, ho, bδ, zδ⟩ := DelBox.bdel iv l hi hl nl m B y o e c0 c00 c2 yg og
      have zb : ∀ v, Nb ratR ratO (BoxPt.hc ratR nl m δ v) (ratR.add r r) := fun v => by
        rw [zδ v]
        exact PathSize.nb_z ratR ratO _ r2
      have af := (ExchFirst.up ratR ratO nl m (vl ratR nl B) a b n s t L P (tl m (fun i => i)) Z.a0 Z.b0 Z.n0 rt uB δ _ c4 bδ (fun v => by
        rw [zδ v]
        exact PathSize.nb_z ratR ratO _ c4)).1
      have ny : Ne nl m β' B y := ⟨fun v hv => (yh v hv).2, fun i hi' => (CurlMove.nb_mono ratR ratO _ _ _ (yg i hi') cβ).2⟩
      have no : Ne nl m β' B o := ⟨fun v hv => by
        rw [e]
        exact (yh v hv).2, fun i hi' => (CurlMove.nb_mono ratR ratO _ _ _ (og i hi') cβ).2⟩
      have cu := LocKern.cu nl m te StepCut.te_1 a b n s t L P (tl m (fun i => i)) (fk nl m a b n s t L P D Ma Kt) Ma Kt (fk_c nl m a b n s t L P D Ma Kt) β' β0 B hB
      exact ExchNum.exch3 nl m (vl ratR nl B) a b n s t L P (tl m (fun i => i)) Z.a0 Z.b0 Z.n0 uB ia i' ia0 in0 ha hn Z.hL Z.cL
        (fun i hi' => ⟨Z.cL i (Nat.lt_of_lt_of_le hi' Z.hm), KerPt.mem_tl m (fun i => i) i hi'⟩) (fun i hi' => Or.inl ⟨Z.hs i hi', (Z.ht i hi').1⟩)
        p p0 fP iv l hi i0 hl (pt nl m B) (EnBase.un nl m B) (InvBox.sf nl m) (InvBox.sf_p nl m B) (EnBase.xt nl m B) r β' r0 r1 β0 ε ε0 h1 h2
        Ma M0 ε' Gm (F0 m a b n L P) hG hM hε F00
        (fun h hh t0 x x' => GtUni.gtU nl m (vl ratR nl B) a b n s t L P (tl m (fun i => i)) Z.a0 Z.b0 Z.n0 uB (pt nl m B) (EnBase.un nl m B) h hh t0 x x')
        (fun x y => by
          rw [EnBase.en_eq nl m a b n s t L P (tl m (fun i => i)) B hB x y]
          exact hB0 x y)
        Kt h3 tw N w ls (Vb nl m te (fk nl m a b n s t L P D Ma Kt) β' B) V2 (fun _ _ => True) (fun _ _ => True) θ ϑ w0
        (LocKern.vb_nn nl m te _ (fk_nn nl m a b n s t L P D Ma Kt M0 hB0) β' B) V20 θ0 ϑ0 hθ cu cu (fun _ _ _ _ => Or.inr trivial) (fun _ _ _ _ => Or.inr trivial) LO IV
        y o δ σ ho σ0 (ratO.le_trans _ _ _ af w1) (ratO.le_trans _ _ _ af w2) bx bh zb trivial trivial
        (LocKern.ne_nr nl m β' β0 B y ny) (LocKern.ne_nr nl m β' β0 B o no) κ κ' κ1 κ1' _ A1 k0 k0' ke k1 k1' ke1 hN af (U0 _) A10 hA1 hGm
        z z0 (LocKern.ne_nr nl m β' β0 B z nz) (LocKern.ne_nr nl m β' β0 B z0 nz0)

end BoxEx
#print axioms BoxEx.fk_c
#print axioms BoxEx.fk_nn
#print axioms BoxEx.box

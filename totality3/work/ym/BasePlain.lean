/-
  ym/BasePlain — T45, CL1-b3 (Band0, region of BandP, step 47m-15di): **a base in the torus as the centre of a cell, and a configuration seen from it**.
    y0        the configuration seen from the base with the shifts v0, v1, v2, v3
    plain     **the action at the point x of the grid through Y is that of ym/BoxLow at y0** (ym/BoxTurn without the turn)
    y0_u one_p   y0 is a configuration of unit quaternions, which are scalar on the tree
    bs        the base as a point of Cf: its free links are those of the torus
    back4     2 − 2 w ≤ 4 u from 1 − u ≤ (1 + w)/2
    sees      **if the function z_m of every free link m is at least 1 − u then y is within s of 1, seen from the base, 4 u ≤ s²**
    split     every y is of this kind or 2^(k₂) g(y) ≤ 1, g the function of the cell with the exponent k₁ k₂, k₁ u ≥ 1
  These are the two cases of the lower bound of the doubled box in ym/CellRep; the bound itself is not put in here.
  BandP, Band0 and T45 stay open.  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.CellHit
import ym.BmpMean
import ym.BoxSee

namespace BasePlain

open YMChain QBinom UVRec TwistGap SheetSum
open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open TreeAll
open AxOne hiding ex
open FreeLnk
open GridBox hiding mv
open GaugeNear (di)
open CurlMove (m1)
open PlaqMove (Nb)
open SliceGp (Un Cf cfG vl vl_un)
open CayLink (cy sv)
open SU2Char (cN)
open LinkIntegral (pwR)
open BoxTurn (gp Ad hw)
open BoxAt (tB')
open TorCurl (n2 tt)
open GridCfg (yc nu ty ty_1 ty_2 d4_l mk yc_mk)
open BmpMean (gf zi zf half0 hf0)

theorem back4 (x w u D : Q) (hx : ratR.add x x = ratR.one) (hD : ratR.add D (ratR.add w w) = ratR.add ratR.one ratR.one) (h : ratO.le (ratR.add ratR.one (ratR.neg u)) (ratR.mul x (ratR.add ratR.one w))) :
    ratO.le D (ratR.add (ratR.add u u) (ratR.add u u)) := by
  have eD : D = ratR.add (ratR.add ratR.one ratR.one) (ratR.neg (ratR.add w w)) := by
    rw [← hD]
    lib_ring
  have q := to_sub ratR ratO _ _ h
  refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ q q) (nn_add ratR ratO _ _ q q)) ?_
  have e : ratR.add (ratR.add (ratR.add (ratR.mul x (ratR.add ratR.one w)) (ratR.neg (ratR.add ratR.one (ratR.neg u)))) (ratR.add (ratR.mul x (ratR.add ratR.one w)) (ratR.neg (ratR.add ratR.one (ratR.neg u)))))
      (ratR.add (ratR.add (ratR.mul x (ratR.add ratR.one w)) (ratR.neg (ratR.add ratR.one (ratR.neg u)))) (ratR.add (ratR.mul x (ratR.add ratR.one w)) (ratR.neg (ratR.add ratR.one (ratR.neg u))))) =
      ratR.add (ratR.mul (ratR.add (ratR.add x x) (ratR.add x x)) (ratR.add ratR.one w)) (ratR.neg (ratR.add (ratR.add (ratR.add ratR.one (ratR.neg u)) (ratR.add ratR.one (ratR.neg u))) (ratR.add (ratR.add ratR.one (ratR.neg u)) (ratR.add ratR.one (ratR.neg u))))) := by lib_ring
  rw [e, hx, eD]
  lib_ring

theorem dich (P R : Nat → Prop) (h : ∀ m, P m ∨ R m) : ∀ n, (∀ m, m < n → P m) ∨ ∃ m, m < n ∧ R m := by
  intro n
  induction n with
  | zero => exact Or.inl (fun m hm => absurd hm (Nat.not_lt_zero m))
  | succ n ih =>
    cases ih with
    | inr g =>
      obtain ⟨m, hm, r⟩ := g
      exact Or.inr ⟨m, Nat.lt_succ_of_lt hm, r⟩
    | inl g =>
      cases h n with
      | inr r => exact Or.inr ⟨n, Nat.lt_succ_self n, r⟩
      | inl p =>
        refine Or.inl (fun m hm => ?_)
        cases Nat.lt_or_ge m n with
        | inl a => exact g m a
        | inr a =>
          have e : m = n := Nat.le_antisymm (Nat.le_of_lt_succ hm) a
          rw [e]
          exact p

theorem le_ex (a b : Nat) (h : a ≤ b) : ∃ k, b = a + k := by
  induction h with
  | refl => exact ⟨0, rfl⟩
  | step _ ih =>
    obtain ⟨k, e⟩ := ih
    exact ⟨k + 1, congrArg Nat.succ e⟩

theorem di0 (x : H4 Q) : TwistGap.qn ratR (di ratR x x) = ratR.zero := by
  cases x with | mk x0 x =>
  cases x
  dsimp only [di, qa, qg, TwistGap.qn, TwistGap.nr, TwistGap.dot, TwistGap.ad, TwistGap.ng]
  lib_ring

section
variable {i j : Nat} (v0 v1 v2 v3 : Q × Q)

/-- the configuration seen from the base -/
def y0 (Y : Nat × Bx i j → H4 Q) (l : Nat × Bx i j) : H4 Q := TwistGap.qm ratR (TwistGap.qc ratR (tt ratR (tB' i v0 j v1 v2 v3 l.1 l.2))) (Y l)

variable (h0 : n2 ratR v0 = ratR.one) (h1 : n2 ratR v1 = ratR.one) (h2 : n2 ratR v2 = ratR.one) (h3 : n2 ratR v3 = ratR.one)

include h0 h1 h2 h3 in
theorem t_u (l : Nat × Bx i j) : TwistGap.qn ratR (tt ratR (tB' i v0 j v1 v2 v3 l.1 l.2)) = ratR.one :=
  (TorCurl.tt_u ratR _).trans (BoxAt.one i v0 j v1 v2 v3 h0 h1 h2 h3 l.1 l.2)

include h0 h1 h2 h3 in
theorem y0_u (Y : Nat × Bx i j → H4 Q) (u : ∀ a, TwistGap.qn ratR (Y a) = ratR.one) (a : Nat × Bx i j) : TwistGap.qn ratR (y0 v0 v1 v2 v3 Y a) = ratR.one :=
  RectStokes.un_mul ratR _ _ ((RectStokes.qn_qc ratR _).trans (t_u v0 v1 v2 v3 h0 h1 h2 h3 a)) (u a)

/-- the base is 1 on the tree -/
theorem t_tree (T : Trs i j) (d : Nat) (z : Bx i j) (h : Tz T d z) : tt ratR (tB' i v0 j v1 v2 v3 d z) = qo ratR := by
  obtain ⟨m, hm, e1, e2⟩ := h
  have b := (T.hg m hm).2.2.2 (v0, v1, v2, v3)
  rw [e1, e2] at b
  exact Eq.trans (congrArg (tt ratR) b) BoxSee.tt1

theorem one_p (T : Trs i j) (Y : Nat × Bx i j → H4 Q) (hT : ∀ d z, Tz T d z → Y (d, z) = qo ratR) (d : Nat) (z : Bx i j) (h : Tz T d z) : (y0 v0 v1 v2 v3 Y (d, z)).v = ⟨ratR.zero, ratR.zero, ratR.zero⟩ := by
  have e : y0 v0 v1 v2 v3 Y (d, z) = TwistGap.qm ratR (TwistGap.qc ratR (qo ratR)) (qo ratR) := by
    show TwistGap.qm ratR (TwistGap.qc ratR (tt ratR (tB' i v0 j v1 v2 v3 d z))) (Y (d, z)) = _
    rw [t_tree v0 v1 v2 v3 T d z h, hT d z h]
  rw [e, RectStokes.inv_l ratR _ GridCfg.qo_u]
  rfl

variable {T : Trs i j} (S : Sg T)

include h0 h1 h2 h3 in
/-- **the action at the point x of the grid through Y** -/
theorem plain (Y : Nat × Bx i j → H4 Q) (x : Nat → Q) : Ad i j (gp S x Y) = BoxLow.Ac S v0 v1 v2 v3 (y0 v0 v1 v2 v3 Y) x := by
  refine BoxTurn.ad_cg i j _ (FlatStep.mv ratR (fun l => tt ratR (tB' i v0 j v1 v2 v3 l.1 l.2)) (BoxNear.gg ratR (GridBox.mv S v0 v1 v2 v3 x) (BoxLow.wt S v0 v1 v2 v3 x) (y0 v0 v1 v2 v3 Y))) (fun d z _ => ?_)
  have u := t_u v0 v1 v2 v3 h0 h1 h2 h3 (d, z)
  have k := BoxTurn.at_t S v0 v1 v2 v3 h0 h1 h2 h3 x (d, z)
  show TwistGap.qm ratR (cy ratR (hw S x (d, z)) (invQ (sv ratR (hw S x (d, z))))) (Y (d, z)) =
    TwistGap.qm ratR (tt ratR (tB' i v0 j v1 v2 v3 d z)) (TwistGap.qm ratR (cy ratR (GridBox.mv S v0 v1 v2 v3 x (d, z)) (BoxLow.wt S v0 v1 v2 v3 x (d, z))) (TwistGap.qm ratR (TwistGap.qc ratR (tt ratR (tB' i v0 j v1 v2 v3 d z))) (Y (d, z))))
  dsimp only at k u
  rw [← RectStokes.qm_assoc ratR (tt ratR (tB' i v0 j v1 v2 v3 d z)), ← k, RectStokes.qm_assoc, ← RectStokes.qm_assoc ratR (tt ratR (tB' i v0 j v1 v2 v3 d z)), RectStokes.inv_r ratR _ u, RectStokes.one_qm]

/-- **the base as a configuration of the free links** -/
def bs : Cf ratR S.b := mk S.b (fun m => ⟨tt ratR (tB' i v0 j v1 v2 v3 (S.t1 (T.v + m)) (T.κ (S.t2 (T.v + m)))), t_u v0 v1 v2 v3 h0 h1 h2 h3 (S.t1 (T.v + m), T.κ (S.t2 (T.v + m)))⟩)

/-- a link is a link of the tree or a free link -/
theorem lk (y : Cf ratR S.b) (d : Nat) (z : Bx i j) (hd : d < 4) :
    Tz T d z ∨ ∃ m, m < S.b ∧ yc S y (d, z) = vl ratR S.b y m ∧ vl ratR S.b (bs v0 v1 v2 v3 h0 h1 h2 h3 S) m = tt ratR (tB' i v0 j v1 v2 v3 d z) := by
  have N := N1 T
  have lt := S.hb.lt d _ hd (N.1 z)
  obtain ⟨e1, e2⟩ := S.hb.val d _ hd (N.1 z)
  cases Nat.lt_or_ge (S.σ ((1 + T.v) * d + T.κ' z)) T.v with
  | inl q => exact Or.inl (in1 S d hd z q)
  | inr q =>
    obtain ⟨m, em⟩ := le_ex _ _ q
    refine Or.inr ⟨m, ?_, ?_, ?_⟩
    · cases Nat.lt_or_ge m S.b with
      | inl a => exact a
      | inr a =>
        rw [em] at lt
        exact absurd lt (Nat.not_lt_of_le (Nat.add_le_add_left a T.v))
    · refine Eq.trans (d4_l _ d hd) ?_
      show ty (fun m => vl ratR S.b y m) T.v (S.σ ((1 + T.v) * d + T.κ' z)) = _
      rw [em, ty_2]
    · have hm : m < S.b := by
        cases Nat.lt_or_ge m S.b with
        | inl a => exact a
        | inr a =>
          rw [em] at lt
          exact absurd lt (Nat.not_lt_of_le (Nat.add_le_add_left a T.v))
      refine Eq.trans (yc_mk S.b _ m hm) ?_
      show tt ratR (tB' i v0 j v1 v2 v3 (S.t1 (T.v + m)) (T.κ (S.t2 (T.v + m)))) = _
      rw [← em, e1, e2, N.2.1 z]

/-- **a configuration near the base** -/
theorem sees (y : Cf ratR S.b) (u s : Q) (s0 : ratO.le ratR.zero s) (hs : ratO.le (ratR.add (ratR.add u u) (ratR.add u u)) (ratR.mul s s))
    (h : ∀ m, m < S.b → ratO.le (ratR.add ratR.one (ratR.neg u)) (zi S.b (bs v0 v1 v2 v3 h0 h1 h2 h3 S) y m)) (a : Nat × Bx i j) :
    Nb ratR ratO (m1 ratR (y0 v0 v1 v2 v3 (yc S y) a)) s := by
  obtain ⟨d, z⟩ := a
  refine ⟨s0, ?_⟩
  have tu := t_u v0 v1 v2 v3 h0 h1 h2 h3 (d, z)
  show ratO.le (TwistGap.qn ratR (m1 ratR (TwistGap.qm ratR (TwistGap.qc ratR (tt ratR (tB' i v0 j v1 v2 v3 d z))) (yc S y (d, z))))) _
  rw [BoxSee.m1_l _ _ tu]
  cases Nat.lt_or_ge d 4 with
  | inr g =>
    have b : tt ratR (tB' i v0 j v1 v2 v3 d z) = qo ratR := by
      rw [BoxHol.tB_cl]
      match d with
      | 0 => exact absurd g (by decide)
      | 1 => exact absurd g (by decide)
      | 2 => exact absurd g (by decide)
      | 3 => exact absurd g (by decide)
      | _ + 4 => rfl
    rw [GridCfg.yc_4 S y d z g, b, di0]
    exact TwistGap.sq0 ratR ratO s
  | inl g =>
    cases lk v0 v1 v2 v3 h0 h1 h2 h3 S y d z g with
    | inl q =>
      rw [GridCfg.yc_t S y d z q, t_tree v0 v1 v2 v3 T d z q, di0]
      exact TwistGap.sq0 ratR ratO s
    | inr q =>
      obtain ⟨m, hm, e1, e2⟩ := q
      rw [e1, ← e2]
      exact ratO.le_trans _ _ _ (back4 _ _ u _ LinkMass.hh1 (CellHit.di_w _ _ (vl_un ratR _ _ m) (vl_un ratR _ _ m)) (h m hm)) hs
end

/-- **near the centre, or the function of the cell is small** -/
theorem split (n k1 k2 : Nat) (b y : Cf ratR n) (u : Q) (u0 : ratO.le ratR.zero u) (hk : ratO.le ratR.one (ratR.mul (cN ratR k1) u)) :
    (∀ m, m < n → ratO.le (ratR.add ratR.one (ratR.neg u)) (zi n b y m)) ∨ ratO.le (ratR.mul (pwR ratR (ratR.add ratR.one ratR.one) k2) (gf (k1 * k2) n b y)) ratR.one := by
  cases dich (fun m => ratO.le (ratR.add ratR.one (ratR.neg u)) (zi n b y m)) (fun m => ratO.le (zi n b y m) (ratR.add ratR.one (ratR.neg u))) (fun m => ratO.le_total _ _) n with
  | inl g => exact Or.inl g
  | inr g =>
    obtain ⟨m, hm, r⟩ := g
    exact Or.inr (BmpMean.far k1 k2 n b y u u0 hk m hm r)

end BasePlain
#print axioms BasePlain.back4
#print axioms BasePlain.dich
#print axioms BasePlain.di0
#print axioms BasePlain.t_u
#print axioms BasePlain.y0_u
#print axioms BasePlain.t_tree
#print axioms BasePlain.one_p
#print axioms BasePlain.plain
#print axioms BasePlain.lk
#print axioms BasePlain.sees
#print axioms BasePlain.split
#print axioms BasePlain.le_ex

/-
  ym/SliceTorus — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-1): the small configurations of the periodic slice of
  a cube of side l as configurations on the torus of ym/TorusComb.
  The links of the slice are numbered as in ym/SliceTree.  Us continues them periodically, constant in a fourth direction whose links are 1.
    small    **a configuration which ym/SliceCut does not cut off (b · energy < d + 1) has all plaquettes of defect at most s**, if
             2 (d + 1) ≤ b s
    axis     **so with 4 e = (8 l²)² s its three holonomies lie near one axis**: for the one with the largest vector part a, every other
             vector part x satisfies |x|² ≤ |a|² and | |a|² x − (a·x) a |² ≤ |a|² e
    near     and in the comb gauge every link is near 1 or near the holonomy of its direction (ym/TorusNear)
  The holonomies are those of the comb gauge at the site 0; the relation to the three closing links in the tree gauge of ym/GaugeFix, the
  coordinates of ym/GoodTr, is not made here.  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.NearComm
import ym.SliceTree
import ym.SliceCut
import ym.MirrorMem

namespace SliceTorus

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open YMChain UVRec TwistGap SheetSum RectStokes CombGauge TorusComb TorusNear NearComm
open GaussSum (sm)
open SliceGp (Cf vl vl_un)
open SU2Char (cN)
open BoxKer (Tr In cu up3 up3_in sts3 pl3)
open TwistBox (inc inc_lt rg fm)
open SliceTree (nu Pb pc)

/-! ## lists -/

theorem fm_of {A B : Type} (f : A → List B) (a : A) (b : B) (hb : b ∈ f a) : ∀ l : List A, a ∈ l → b ∈ fm f l
  | [], h => nomatch h
  | c :: l, h => by
    cases h with
    | head => exact MirrorMem.mem_app_l b _ _ hb
    | tail _ h' => exact MirrorMem.mem_app_r b (f c) _ (fm_of f a b hb l h')
theorem rg_of (x : Nat) : ∀ n, x < n → x ∈ rg n
  | 0, h => absurd h (Nat.not_lt_zero _)
  | n + 1, h => by
    cases Nat.lt_or_ge x n with
    | inl g => exact List.Mem.tail _ (rg_of x n g)
    | inr g =>
      rw [Nat.le_antisymm (Nat.le_of_lt_succ h) g]
      exact List.Mem.head _
theorem sts_of (L : Tr) (z : Tr) (h : In L z) : z ∈ sts3 L :=
  fm_of _ z.1 z (fm_of _ z.2.1 z (fm_of _ z.2.2 z (List.Mem.head _) _ (rg_of _ _ h.2.2)) _ (rg_of _ _ h.2.1)) _ (rg_of _ _ h.1)
theorem pb_of (L : Tr) (m : Nat) (z : Tr) (h : In L z) (p : Nat × Nat) (hp : p ∈ pl3) : pc L m z p ∈ Pb L m :=
  fm_of _ z _ (fm_of _ p _ (List.Mem.head _) _ hp) _ (sts_of L z h)

/-- one term of a sum of losses -/
theorem one_le {A : Type} (f : A → Q) (h1 : ∀ x, ratO.le (f x) ratR.one) : ∀ l : List A,
    ratO.le ratR.zero (ratR.add (cN ratR l.length) (ratR.neg (sm ratR f l))) ∧
    ∀ x, x ∈ l → ratO.le (ratR.add ratR.one (ratR.neg (f x))) (ratR.add (cN ratR l.length) (ratR.neg (sm ratR f l)))
  | [] => ⟨R2aAbs.leq ratR ratO _ _ (by
      show ratR.zero = ratR.add ratR.zero (ratR.neg ratR.zero)
      lib_ring), fun _ h => nomatch h⟩
  | y :: l => by
    obtain ⟨n, i⟩ := one_le f h1 l
    have a := to_sub ratR ratO _ _ (h1 y)
    have e : ratR.add (cN ratR (y :: l).length) (ratR.neg (sm ratR f (y :: l))) =
        ratR.add (ratR.add ratR.one (ratR.neg (f y))) (ratR.add (cN ratR l.length) (ratR.neg (sm ratR f l))) := by
      show ratR.add (ratR.add ratR.one (cN ratR l.length)) (ratR.neg (ratR.add (f y) (sm ratR f l))) = _
      lib_ring
    rw [e]
    refine ⟨nn_add ratR ratO _ _ a n, fun x hx => ?_⟩
    cases hx with
    | head => exact of_cert ratR ratO _ _ _ n (by lib_ring)
    | tail _ h' => exact of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ a (to_sub ratR ratO _ _ (i x h'))) (by lib_ring)

/-! ## coordinates modulo the side -/

def md (s : Nat) : Nat → Nat
  | 0 => 0
  | x + 1 => inc s (md s x)

theorem md_lt (s : Nat) (h : 0 < s) : ∀ x, md s x < s
  | 0 => h
  | x + 1 => inc_lt s _ (md_lt s h x)
theorem md_lo (s : Nat) : ∀ x, x < s → md s x = x
  | 0, _ => rfl
  | x + 1, h => by
    show inc s (md s x) = x + 1
    rw [md_lo s x (Nat.lt_of_succ_lt h)]
    exact SliceTree.inc_low s x h
theorem md_s : ∀ s, 0 < s → md s s = 0
  | 0, h => absurd h (Nat.lt_irrefl 0)
  | q + 1, _ => by
    show inc (q + 1) (md (q + 1) q) = 0
    rw [md_lo (q + 1) q (Nat.lt_succ_self q)]
    exact if_pos rfl
theorem md_per (s : Nat) (h : 0 < s) : ∀ x, md s (x + s) = md s x
  | 0 => by
    rw [Nat.zero_add]
    exact md_s s h
  | x + 1 => by
    rw [Nat.succ_add]
    show inc s (md s (x + s)) = inc s (md s x)
    rw [md_per s h x]

/-! ## the periodic configuration -/

section
variable (l m : Nat) (u : Nat → H4 Q)

def pt (i j k : Nat) : Tr := (md l i, md l j, md l k)
def lk (z : Tr) : Nat → H4 Q
  | 0 => u (nu (cu l) m z 0)
  | 1 => u (nu (cu l) m z 1)
  | 2 => u (nu (cu l) m z 2)
  | _ + 3 => qo ratR
/-- the links of the slice, periodic, constant in the fourth direction -/
def Us (i j k _t μ : Nat) : H4 Q := lk l m u (pt l i j k) μ

variable (hu : ∀ i, qn ratR (u i) = ratR.one)
include hu in
theorem us_un (i j k t : Nat) : ∀ μ, qn ratR (Us l m u i j k t μ) = ratR.one
  | 0 => hu _
  | 1 => hu _
  | 2 => hu _
  | _ + 3 => RectStokes.qo_un ratR

variable (hV : (cu l).1 * (cu l).2.1 * (cu l).2.2 = m + 1)
include hV in
theorem l_pos : 0 < l := SliceTree.pos3 (cu l) m hV

include hV in
theorem per (z : TorusComb.Pt) (μ : Nat) : ∀ ρ, Uc (Us l m u) (sft l z ρ) μ = Uc (Us l m u) z μ
  | 0 => congrArg (fun t => lk l m u (t, md l z.2.1, md l z.2.2.1) (dr μ)) (md_per l (l_pos l m hV) z.1)
  | 1 => congrArg (fun t => lk l m u (md l z.1, t, md l z.2.2.1) (dr μ)) (md_per l (l_pos l m hV) z.2.1)
  | 2 => congrArg (fun t => lk l m u (md l z.1, md l z.2.1, t) (dr μ)) (md_per l (l_pos l m hV) z.2.2.1)
  | _ + 3 => rfl

theorem df_o : SheetSum.df ratR (qo ratR) = ratR.zero := by
  rw [df_unit ratR _ (RectStokes.qo_un ratR)]
  show ratR.add (ratR.add ratR.one (ratR.neg ratR.one)) (ratR.add ratR.one (ratR.neg ratR.one)) = ratR.zero
  lib_ring

/-- a plaquette of the comb gauge is the inverse of a plaquette of the slice -/
theorem pl_df (a b c d : H4 Q) (ha : qn ratR a = ratR.one) (hb : qn ratR b = ratR.one) (hc : qn ratR c = ratR.one) (hd : qn ratR d = ratR.one) :
    SheetSum.df ratR (CombGauge.pl ratR a b c d) = ratR.add (ratR.add ratR.one (ratR.neg (qm ratR (qm ratR (qm ratR b d) (qc ratR c)) (qc ratR a)).w))
      (ratR.add ratR.one (ratR.neg (qm ratR (qm ratR (qm ratR b d) (qc ratR c)) (qc ratR a)).w)) := by
  have e : qc ratR (CombGauge.pl ratR a b c d) = qm ratR (qm ratR (qm ratR b d) (qc ratR c)) (qc ratR a) := by
    unfold CombGauge.pl
    rw [qc_qm, TorusComb.qcc, qc_qm, qm_assoc ratR (qm ratR b d)]
  rw [← TorusComb.df_qc, e]
  exact df_unit ratR _ (un_mul ratR _ _ (un_mul ratR _ _ (un_mul ratR _ _ hb hd) (by rw [qn_qc]; exact hc)) (by rw [qn_qc]; exact ha))

theorem pl_o (b : H4 Q) (hb : qn ratR b = ratR.one) : SheetSum.df ratR (CombGauge.pl ratR (qo ratR) b b (qo ratR)) = ratR.zero := by
  unfold CombGauge.pl
  rw [one_qm, qm_one, inv_r ratR b hb]
  exact df_o

variable (b s : Q) (b0 : ratO.le ratR.zero b) (bn : b ≠ ratR.zero) (s0 : ratO.le ratR.zero s) (d : Nat)
  (hs : ratO.le (ratR.add (cN ratR (d + 1)) (cN ratR (d + 1))) (ratR.mul b s))

include hu b0 bn s0 hs hV in
/-- small plaquettes of the slice give small plaquettes of the torus -/
theorem small0 (h : ratO.le (ratR.mul b (ratR.add (cN ratR (Pb (cu l) m).length) (ratR.neg (sm ratR (FlatStep.pl ratR u) (Pb (cu l) m))))) (cN ratR (d + 1))) :
    Sm ratR ratO s (Us l m u) := by
  have hi : ∀ i j k, In (cu l) (pt l i j k) := fun i j k => ⟨md_lt l (l_pos l m hV) i, md_lt l (l_pos l m hV) j, md_lt l (l_pos l m hV) k⟩
  have uq : ∀ z : H4 Q, qn ratR z = ratR.one → qn ratR (qc ratR z) = ratR.one := fun z h => (qn_qc ratR z).trans h
  have w1 : ∀ p, ratO.le (FlatStep.pl ratR u p) ratR.one := fun p => by
    have t := (TrunStep.wb _ (un_mul ratR _ _ (un_mul ratR _ _ (un_mul ratR _ _ (hu p.1) (hu p.2.1)) (uq _ (hu p.2.2.1))) (uq _ (hu p.2.2.2)))).2
    exact of_cert ratR ratO _ _ _ t rfl
  have key : ∀ p, p ∈ Pb (cu l) m → ratO.le (ratR.add (ratR.add ratR.one (ratR.neg (FlatStep.pl ratR u p))) (ratR.add ratR.one (ratR.neg (FlatStep.pl ratR u p)))) s := fun p hp => by
    have o := (one_le (FlatStep.pl ratR u) w1 (Pb (cu l) m)).2 p hp
    have o' := ratO.mul_nonneg _ _ b0 (to_sub ratR ratO _ _ o)
    have h' := to_sub ratR ratO _ _ h
    refine ratO.pos_cancel _ _ b b0 bn ?_
    refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ (nn_add ratR ratO _ _ o' o') (nn_add ratR ratO _ _ h' h')) (to_sub ratR ratO _ _ hs)) ?_
    generalize FlatStep.pl ratR u p = x
    generalize ratR.add (cN ratR (Pb (cu l) m).length) (ratR.neg (sm ratR (FlatStep.pl ratR u) (Pb (cu l) m))) = y
    generalize cN ratR (d + 1) = z
    lib_ring
  have G32 : ∀ i j k t, d32 ratR (Us l m u) i j k t = SheetSum.df ratR (CombGauge.pl ratR (qo ratR) (Us l m u i j k t 2) (Us l m u i j k t 2) (qo ratR)) := fun _ _ _ _ => rfl
  have G31 : ∀ i j k t, d31 ratR (Us l m u) i j k t = SheetSum.df ratR (CombGauge.pl ratR (qo ratR) (Us l m u i j k t 1) (Us l m u i j k t 1) (qo ratR)) := fun _ _ _ _ => rfl
  have G30 : ∀ i j k t, d30 ratR (Us l m u) i j k t = SheetSum.df ratR (CombGauge.pl ratR (qo ratR) (Us l m u i j k t 0) (Us l m u i j k t 0) (qo ratR)) := fun _ _ _ _ => rfl
  have E21 : ∀ i j k, d21 ratR (Us l m u) i j k = SheetSum.df ratR (CombGauge.pl ratR (u (nu (cu l) m (pt l i j k) 2)) (u (nu (cu l) m (pt l i j k) 1)) (u (nu (cu l) m (up3 (cu l) (pt l i j k) 2) 1)) (u (nu (cu l) m (up3 (cu l) (pt l i j k) 1) 2))) := fun _ _ _ => rfl
  have F21 : ∀ i j k, ratO.le (d21 ratR (Us l m u) i j k) s := fun i j k => by
    rw [E21, pl_df _ _ _ _ (hu _) (hu _) (hu _) (hu _)]
    exact key (pc (cu l) m (pt l i j k) (1, 2)) (pb_of (cu l) m (pt l i j k) (hi _ _ _) (1, 2) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))
  have E20 : ∀ i j k, d20 ratR (Us l m u) i j k = SheetSum.df ratR (CombGauge.pl ratR (u (nu (cu l) m (pt l i j k) 2)) (u (nu (cu l) m (pt l i j k) 0)) (u (nu (cu l) m (up3 (cu l) (pt l i j k) 2) 0)) (u (nu (cu l) m (up3 (cu l) (pt l i j k) 0) 2))) := fun _ _ _ => rfl
  have F20 : ∀ i j k, ratO.le (d20 ratR (Us l m u) i j k) s := fun i j k => by
    rw [E20, pl_df _ _ _ _ (hu _) (hu _) (hu _) (hu _)]
    exact key (pc (cu l) m (pt l i j k) (0, 2)) (pb_of (cu l) m (pt l i j k) (hi _ _ _) (0, 2) (List.Mem.tail _ (List.Mem.head _)))
  have E10 : ∀ i j, d10 ratR (Us l m u) i j = SheetSum.df ratR (CombGauge.pl ratR (u (nu (cu l) m (pt l i j 0) 1)) (u (nu (cu l) m (pt l i j 0) 0)) (u (nu (cu l) m (up3 (cu l) (pt l i j 0) 1) 0)) (u (nu (cu l) m (up3 (cu l) (pt l i j 0) 0) 1))) := fun _ _ => rfl
  have F10 : ∀ i j, ratO.le (d10 ratR (Us l m u) i j) s := fun i j => by
    rw [E10, pl_df _ _ _ _ (hu _) (hu _) (hu _) (hu _)]
    exact key (pc (cu l) m (pt l i j 0) (0, 1)) (pb_of (cu l) m (pt l i j 0) (hi _ _ _) (0, 1) (List.Mem.head _))
  exact {
    e32 := fun i j k t => by rw [G32, pl_o _ (us_un l m u hu i j k t 2)]; exact s0
    e31 := fun i j k t => by rw [G31, pl_o _ (us_un l m u hu i j k t 1)]; exact s0
    e30 := fun i j k t => by rw [G30, pl_o _ (us_un l m u hu i j k t 0)]; exact s0
    e21 := F21
    e20 := F20
    e10 := F10 }
end

/-! ## the small configurations -/

def c3 : Nat → Nat
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | _ + 3 => 0
theorem c3_lt : ∀ i, c3 i < 3
  | 0 => by decide
  | 1 => by decide
  | 2 => by decide
  | _ + 3 => Nat.succ_pos 2
theorem c3_id : ∀ i, i < 3 → c3 i = i
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | i + 3, h => absurd h (Nat.not_lt_of_le (Nat.le_add_left 3 i))

section
variable (l m : Nat) (hV : (cu l).1 * (cu l).2.1 * (cu l).2.2 = m + 1) (b s : Q) (b0 : ratO.le ratR.zero b) (bn : b ≠ ratR.zero) (s0 : ratO.le ratR.zero s) (d : Nat)
  (hs : ratO.le (ratR.add (cN ratR (d + 1)) (cN ratR (d + 1))) (ratR.mul b s))
  (x : Cf ratR (m + m + 3 + m)) (hx : SliceCut.big (m + m + 3 + m) b (Pb (cu l) m) d x = false)

/-- the configuration on the torus -/
def Ux : Nat → Nat → Nat → Nat → Nat → H4 Q := Us l m (vl ratR (m + m + 3 + m) x)

theorem ux_un (i j k t μ : Nat) : qn ratR (Ux l m x i j k t μ) = ratR.one := us_un l m _ (vl_un ratR _ x) i j k t μ

include hV b0 bn s0 hs hx in
/-- **the configurations which are not cut off have small plaquettes** -/
theorem small : Sm ratR ratO s (Ux l m x) := by
  refine small0 l m _ (vl_un ratR _ x) hV b s b0 bn s0 d hs ?_
  exact of_cert ratR ratO _ _ _ (TrunStep.of_nn _ (LibIVTRoot.sgnQ_f _ hx)) (by
    show ratR.add (cN ratR (d + 1)) (ratR.neg (ratR.mul b (SliceCut.df (m + m + 3 + m) (Pb (cu l) m) x))) = _
    generalize ratR.mul b (SliceCut.df (m + m + 3 + m) (Pb (cu l) m) x) = y
    lib_ring)

include hV b0 bn s0 hs hx in
/-- **the three holonomies of a small configuration lie near one axis** -/
theorem axis (e : Q) (he : ∀ y, ratO.le (ratR.mul (cN ratR 4) y) (ratR.mul (cN ratR (8 * (l * l) * (8 * (l * l)))) s) → ratO.le y e) :
    ∃ r, r < 3 ∧ ∀ i, i < 3 → ratO.le (nr ratR (Hol ratR (Ux l m x) l i (0, 0, 0, 0)).v) (nr ratR (Hol ratR (Ux l m x) l r (0, 0, 0, 0)).v) ∧
      ratO.le (nr ratR (off ratR (Hol ratR (Ux l m x) l r (0, 0, 0, 0)).v (Hol ratR (Ux l m x) l i (0, 0, 0, 0)).v)) (ratR.mul (nr ratR (Hol ratR (Ux l m x) l r (0, 0, 0, 0)).v) e) := by
  have un : ∀ μ, qn ratR (Hol ratR (Ux l m x) l μ (0, 0, 0, 0)) = ratR.one := fun μ =>
    hol_un ratR (Pc ratR (Ux l m x)) (fun ρ z => sft l z ρ) (fun z => u3 ratR (Ux l m x) (ux_un l m x) _ _ _ _) μ _
  have cr' : ∀ i j, ratO.le (nr ratR (cr ratR (Hol ratR (Ux l m x) l i (0, 0, 0, 0)).v (Hol ratR (Ux l m x) l j (0, 0, 0, 0)).v)) e := fun i j => he _ (by
    have c := torus_com ratR ratO s (Ux l m x) (ux_un l m x) one_nn s0 (small l m hV b s b0 bn s0 d hs x hx) l (fun z ρ μ => per l m _ hV z μ ρ) i j
    rw [com_df ratR _ _ (un i) (un j)] at c
    exact c)
  obtain ⟨r, _, g⟩ := pick ratR ratO (fun i => nr ratR (Hol ratR (Ux l m x) l (c3 i) (0, 0, 0, 0)).v)
  refine ⟨c3 r, c3_lt r, fun i hi => ⟨?_, axis_le ratR ratO _ _ e (cr' _ _)⟩⟩
  have t := g i (Nat.lt_succ_of_lt hi)
  rw [c3_id i hi] at t
  exact t

include hV b0 bn s0 hs hx in
/-- **in the comb gauge every link is near 1, or near the holonomy of its direction if it closes the torus** -/
theorem near (μ : Nat) (z : TorusComb.Pt) (hz : ht z ≤ 3 * l) :
    ratO.le (SheetSum.df ratR (Vl ratR (Ux l m x) z μ)) (ratR.mul (cN ratR (3 * l * (3 * l))) s) ∧
    ∀ i j k t, i ≤ l → j ≤ l → k ≤ l → t ≤ l → sft 1 z μ = sft l (i, j, k, t) μ →
      ratO.le (SheetSum.df ratR (qm ratR (qm ratR (qm ratR (Pc ratR (Ux l m x) z) (Uc (Ux l m x) z μ)) (qc ratR (Pc ratR (Ux l m x) (i, j, k, t)))) (qc ratR (Hol ratR (Ux l m x) l μ (0, 0, 0, 0)))))
        (ratR.mul (cN ratR ((3 * l + 32 * (l * l)) * (3 * l + 32 * (l * l)))) s) :=
  near_df ratR ratO s (Ux l m x) (ux_un l m x) one_nn s0 (small l m hV b s b0 bn s0 d hs x hx) l (fun z ρ μ => per l m _ hV z μ ρ) μ z hz
end

end SliceTorus

#print axioms SliceTorus.small
#print axioms SliceTorus.axis
#print axioms SliceTorus.near

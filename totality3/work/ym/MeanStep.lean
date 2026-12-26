/-
  ym/MeanStep — T45, CL3, the mean of a plaquette, step 1: comparing the means of two boxes without division.
    nn_mul     the product of two bounded sequences that are nonnegative in the limit is nonnegative in the limit
    Me         |a/A − c/B| ≤ e, written a B ≤ c A + e A B and c A ≤ a B + e A B;  me_tr: the errors add
    me_of      from |a A − c| ≤ e A², |c| ≤ B and B ≤ A² ≤ (1 + e) B:  Me with 2 e
    bq_all     **the insertion of a plaquette of any plane is at most the partition function, in the limit, for sides 4 (n + 1)**
    st3        **one doubling of the side 3 of a box whose loss is at most 1 + e changes the mean of a plaquette of any plane by at most 2 e**
  Lean 4 core only, no axioms.
-/
import ym.SixPlane

namespace MeanStep

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.RatORing HaarGenP HaarGenI IntPos SliceKer LatKer BoxKer StepAct TrBox TrFlux LimLe GSeq BoxIter
open TwistBox (St pls sg)
open RadMom (ab)
open YMChain (Pos)
open ExpRat (cfQ)
open TimeLay (pr)
open PlaqMean (qp)
open BoxDbl (b2 An Vm ta' ta_cl an_bd vsy pr_pos cf_pos bd_const)
open ClosedStep (cm sq le_cg cm_mono sd hd sd_big F0)
open SideLim (dd)
open FluxSwap (PF s0 s0_ab pn_0)
open ClosedCyc (l le_dec)
open ExpLoss (Lz o1)
open InsSwap (O q12 q23)
open GBox (all6 InS w12 w23 s12 s23)
open TrIns (ia wq)
open PairBox (t1 t2)
open SixPlane (Dq side3 k_q an_nn)

/-! ## nonnegative in the limit -/

abbrev NN (x : Sq) : Prop := Le (fun _ => ratR.zero) x

theorem nn_add (x y : Sq) (hx : NN x) (hy : NN y) : NN (fun m => ratR.add (x m) (y m)) :=
  le_cg _ _ _ _ (fun _ => by lib_ring) (fun _ => rfl) (le_add _ _ _ _ hx hy)

theorem nn_sub (x y : Sq) (h : Le x y) : NN (fun m => ratR.add (y m) (ratR.neg (x m))) :=
  le_cg _ _ _ _ (fun m => by lib_ring) (fun _ => rfl) (le_add _ _ _ _ h (le_ref (fun m => ratR.neg (x m))))

theorem of_nn (x y : Sq) (h : NN (fun m => ratR.add (y m) (ratR.neg (x m)))) : Le x y :=
  le_cg _ _ _ _ (fun m => by lib_ring) (fun m => by lib_ring) (le_add _ _ _ _ h (le_ref x))

/-- **products** -/
theorem nn_mul (x y : Sq) (bx : Bd x) (bY : Bd y) (hx : NN x) (hy : NN y) : NN (fun m => ratR.mul (x m) (y m)) := fun δ hδ => by
  obtain ⟨B, B0, hB⟩ := bx
  obtain ⟨C, C0, hC⟩ := bY
  have k1 := pos_add _ _ one_pos (add_nn _ _ (add_nn _ _ B0 C0) hδ.1)
  obtain ⟨η, hη, e⟩ := part _ δ k1 hδ
  -- η ≤ δ
  have ηδ : ratO.le η δ := by
    apply UVRec.of_sub ratR ratO
    refine ratO.le_trans _ _ _ (ratO.mul_nonneg _ _ (add_nn _ _ (add_nn _ _ B0 C0) hδ.1) hη.1) (R2aAbs.leq ratR ratO _ _ ?_)
    refine Eq.trans ?_ (congrArg (fun t => ratR.add t (ratR.neg η)) e)
    lib_ring
  obtain ⟨m, hm⟩ := hx η hη
  obtain ⟨m', hm'⟩ := hy η hη
  refine ⟨m + m', fun i => ?_⟩
  have p := hm (m' + i)
  have q := hm' (m + i)
  rw [← (two_ix m m' i).1] at p
  rw [← (two_ix m m' i).2] at q
  have pB := UVRec.to_sub ratR ratO _ _ (hB (m + m' + i)).1
  have qC := UVRec.to_sub ratR ratO _ _ (hC (m + m' + i)).1
  show ratO.le ratR.zero (ratR.add (ratR.mul (x (m + m' + i)) (y (m + m' + i))) δ)
  generalize x (m + m' + i) = u at *
  generalize y (m + m' + i) = v at *
  have a := ratO.mul_nonneg _ _ p q
  have b := ratO.mul_nonneg _ _ hη.1 pB
  have c := ratO.mul_nonneg _ _ hη.1 qC
  have d := ratO.mul_nonneg _ _ hη.1 (UVRec.to_sub ratR ratO _ _ ηδ)
  refine ratO.le_trans _ _ _ (add_nn _ _ (add_nn _ _ a b) (add_nn _ _ (add_nn _ _ c d) hη.1)) (R2aAbs.leq ratR ratO _ _ ?_)
  refine Eq.trans ?_ (congrArg (fun t => ratR.add (ratR.mul u v) t) e)
  lib_ring

theorem nn_canc (A z : Sq) (h1 : ∀ m, ratO.le ratR.one (A m)) (h : NN (fun m => ratR.mul (A m) (z m))) : NN z :=
  le_cancel _ _ A ratR.one one_pos h1 (le_cg _ _ _ _ (fun m => by lib_ring) (fun _ => rfl) h)

/-! ## the comparison of two means -/

structure Me (a A c B : Sq) (e : Q) : Prop where
  up : Le (fun m => ratR.mul (a m) (B m)) (fun m => ratR.add (ratR.mul (c m) (A m)) (ratR.mul e (ratR.mul (A m) (B m))))
  lo : Le (fun m => ratR.mul (c m) (A m)) (fun m => ratR.add (ratR.mul (a m) (B m)) (ratR.mul e (ratR.mul (A m) (B m))))

/-- bounded, and at least one -/
structure Ge (A : Sq) : Prop where
  bd : Bd A
  ge : ∀ m, ratO.le ratR.one (A m)

theorem Ge.nn {A : Sq} (h : Ge A) : NN A := le_of _ _ (fun m => ratO.le_trans _ _ _ one_nn (h.ge m))

theorem bd_neg' (x : Sq) (h : Bd x) : Bd (fun m => ratR.neg (x m)) := InPlane.bd_neg x h

/-- **the errors add** -/
theorem me_tr (a A c B d C : Sq) (e f : Q) (ba : Bd a) (bc : Bd c) (bd : Bd d) (hA : Ge A) (hB : Ge B) (hC : Ge C) (h : Me a A c B e) (k : Me c B d C f) : Me a A d C (ratR.add e f) := by
  have bn := bd_neg'
  have cAB := bd_mul _ _ (bd_const e) (bd_mul _ _ hA.bd hB.bd)
  have cBC := bd_mul _ _ (bd_const f) (bd_mul _ _ hB.bd hC.bd)
  constructor
  · refine of_nn _ _ (nn_canc B _ hB.ge ?_)
    have p := nn_mul _ _ hC.bd (bd_add _ _ (bd_add _ _ (bd_mul _ _ bc hA.bd) cAB) (bn _ (bd_mul _ _ ba hB.bd))) hC.nn (nn_sub _ _ h.up)
    have q := nn_mul _ _ hA.bd (bd_add _ _ (bd_add _ _ (bd_mul _ _ bd hB.bd) cBC) (bn _ (bd_mul _ _ bc hC.bd))) hA.nn (nn_sub _ _ k.up)
    refine le_cg _ _ _ _ (fun _ => rfl) (fun m => ?_) (nn_add _ _ p q)
    generalize a m = a'
    generalize c m = c'
    generalize d m = d'
    generalize A m = x
    generalize B m = y
    generalize C m = z
    lib_ring
  · refine of_nn _ _ (nn_canc B _ hB.ge ?_)
    have p := nn_mul _ _ hC.bd (bd_add _ _ (bd_add _ _ (bd_mul _ _ ba hB.bd) cAB) (bn _ (bd_mul _ _ bc hA.bd))) hC.nn (nn_sub _ _ h.lo)
    have q := nn_mul _ _ hA.bd (bd_add _ _ (bd_add _ _ (bd_mul _ _ bc hC.bd) cBC) (bn _ (bd_mul _ _ bd hB.bd))) hA.nn (nn_sub _ _ k.lo)
    refine le_cg _ _ _ _ (fun _ => rfl) (fun m => ?_) (nn_add _ _ p q)
    generalize a m = a'
    generalize c m = c'
    generalize d m = d'
    generalize A m = x
    generalize B m = y
    generalize C m = z
    lib_ring

theorem me_mono (a A c B : Sq) (e f : Q) (hA : Ge A) (hB : Ge B) (hef : ratO.le e f) (h : Me a A c B e) : Me a A c B f := by
  have w : Le (fun m => ratR.mul e (ratR.mul (A m) (B m))) (fun m => ratR.mul f (ratR.mul (A m) (B m))) := le_of _ _ (fun m =>
    GramCorr.mr _ _ _ hef (ratO.mul_nonneg _ _ (ratO.le_trans _ _ _ one_nn (hA.ge m)) (ratO.le_trans _ _ _ one_nn (hB.ge m))))
  exact ⟨le_tran _ _ _ h.up (le_add _ _ _ _ (le_ref _) w), le_tran _ _ _ h.lo (le_add _ _ _ _ (le_ref _) w)⟩

theorem me_rf (a A : Sq) : Me a A a A ratR.zero :=
  ⟨le_of _ _ (fun m => R2aAbs.leq ratR ratO _ _ (by lib_ring)), le_of _ _ (fun m => R2aAbs.leq ratR ratO _ _ (by lib_ring))⟩

/-- **from the bound of one doubling** -/
theorem me_of (a A c B : Sq) (e : Q) (h0 : ratO.le ratR.zero e) (ba : Bd a) (bc : Bd c) (hA : Ge A) (hB : Ge B)
    (h1 : Le (fun m => ratR.mul (a m) (A m)) (fun m => ratR.add (c m) (ratR.mul e (sq A m)))) (h2 : Le c (fun m => ratR.add (ratR.mul (a m) (A m)) (ratR.mul e (sq A m))))
    (c1 : Le c B) (c2 : Le (fun m => ratR.neg (c m)) B) (d1 : Le B (sq A)) (d2 : Le (sq A) (cm (ratR.add ratR.one e) B)) : Me a A c B (ratR.add e e) := by
  have bn := bd_neg'
  have bs : Bd (sq A) := bd_mul _ _ hA.bd hA.bd
  have bX : Bd (fun m => ratR.add (sq A m) (ratR.neg (B m))) := bd_add _ _ bs (bn _ hB.bd)
  have bE : Bd (fun m => ratR.mul e (sq A m)) := bd_mul _ _ (bd_const e) bs
  have nX := nn_sub _ _ d1
  have r1 := nn_mul _ _ hB.bd (bd_add _ _ (bd_mul _ _ (bd_const (ratR.add ratR.one e)) hB.bd) (bn _ bs)) hB.nn (nn_sub _ _ d2)
  have r2 := nn_mul _ _ (bd_mul _ _ (bd_const e) hB.bd) bX (le_of _ _ (fun m => ratO.mul_nonneg _ _ h0 (ratO.le_trans _ _ _ one_nn (hB.ge m)))) nX
  have r := nn_add _ _ r1 r2
  constructor
  · refine of_nn _ _ (nn_canc A _ hA.ge ?_)
    have p := nn_mul _ _ hB.bd (bd_add _ _ (bd_add _ _ bc bE) (bn _ (bd_mul _ _ ba hA.bd))) hB.nn (nn_sub _ _ h1)
    have q := nn_mul _ _ (bd_add _ _ hB.bd (bn _ (bn _ bc))) bX (nn_sub _ _ c2) nX
    refine le_cg _ _ _ _ (fun _ => rfl) (fun m => ?_) (nn_add _ _ (nn_add _ _ p q) r)
    unfold sq
    generalize a m = a'
    generalize c m = c'
    generalize A m = x
    generalize B m = y
    lib_ring
  · refine of_nn _ _ (nn_canc A _ hA.ge ?_)
    have p := nn_mul _ _ hB.bd (bd_add _ _ (bd_add _ _ (bd_mul _ _ ba hA.bd) bE) (bn _ bc)) hB.nn (nn_sub _ _ h2)
    have q := nn_mul _ _ (bd_add _ _ hB.bd (bn _ bc)) bX (nn_sub _ _ c1) nX
    refine le_cg _ _ _ _ (fun _ => rfl) (fun m => ?_) (nn_add _ _ (nn_add _ _ p q) r)
    unfold sq
    generalize a m = a'
    generalize c m = c'
    generalize A m = x
    generalize B m = y
    lib_ring

/-! ## the insertion is at most the partition function -/

theorem av_bd (S : Nat) (K : MP) (h : GramCorr.Gr S K) (w : MP) (hw : ∀ x : Cf, x.length = S → UC x → ab ratR ratO (evC SU2.N w (cat [x, x])) ratR.one) :
    ab ratR ratO (tr S (mpMul w K)) (tr S K) := by
  have q := GramCorr.wt S (pk S 1 0 0 w) (pk S 1 0 0 K) ratR.one (fun x hx ux => by
    rw [pk1 S w x hx]
    exact hw x hx ux) (fun x hx ux => by
    rw [pk1 S K x hx]
    exact (h x x hx hx ux ux).1)
  rw [ratR.one_mul] at q
  have e : tr S (mpMul w K) = integN SU2 haarSU2 S (mpMul (pk S 1 0 0 w) (pk S 1 0 0 K)) := LinkOut.int_eq S _ _ (fun x hx _ => by
    rw [pk1 S _ x hx, evC_mul SU2, evC_mul SU2, pk1 S w x hx, pk1 S K x hx])
  rw [e]
  exact q

/-- |a| ≤ A for the plaquette p at the origin -/
def Bq (g : Q) (s : St) (p : Nat × Nat) : Prop :=
  Le (qp s (sg F0) (b2 g) O p) (PF s F0 (b2 g)) ∧ Le (fun m => ratR.neg (qp s (sg F0) (b2 g) O p m)) (PF s F0 (b2 g))

section
variable (g : Q) (hg : ratO.le ratR.zero g)
include hg

theorem bq3 (a b d t : Nat) (p : Nat × Nat) (hp : p ∈ pl3) : Bq g (sd a, sd b, sd d, sd t) p := by
  have z0 : In (sd a, sd b, sd d) (0, 0, 0) := ⟨Nat.succ_pos _, Nat.succ_pos _, Nat.succ_pos _⟩
  have c := TrIns.ins_cl (sd a, sd b, sd d) (t1 (dd t)) g s0 hg s0_ab (0, 0, 0) z0 p hp
  have ac := ta_cl (sd a, sd b, sd d) g s0 hg s0_ab (t1 (dd t))
  have bb : ∀ m, ab ratR ratO (ia (sd a, sd b, sd d) (t1 (dd t)) g s0 (0, 0, 0) p m) (ta' (sd a, sd b, sd d) g s0 (t1 (dd t)) m) := fun m =>
    RadMom.ab_mul ratR ratO _ _ _ (pr_pos _ (cf_pos (od m)) _).1
      (av_bd (Sl (sd a, sd b, sd d)) _ (GramCorr.gr_kp _ _ (vsy (sd a, sd b, sd d) g s0 m) (dd t)) (wq (sd a, sd b, sd d) s0 (0, 0, 0) p) (PairBox.wq_ab (sd a, sd b, sd d) s0 s0_ab (0, 0, 0) z0 p hp))
  have pn : ∀ m, An (sd a, sd b, sd d) g s0 (t1 (dd t)) m = PF (sd a, sd b, sd d, sd t) F0 (b2 g) m := fun m => pn_0 m (sd a, sd b, sd d) _ g
  have kq := k_q g a b d (t1 (dd t)) p (TrIns.p6 p hp)
  constructor
  · exact le_cg _ _ _ _ kq pn (le_tr _ _ _ _ (fun m => (bb m).1) c ac)
  · refine le_cg _ _ _ _ (fun m => congrArg ratR.neg (kq m)) pn (le_tr _ _ _ _ (fun m => ?_) (InPlane.neg_cl _ _ c) ac)
    refine UVRec.of_cert ratR ratO _ _ _ (UVRec.to_sub ratR ratO _ _ (bb m).2) ?_
    lib_ring

/-- **all planes** -/
theorem bq_all (a b d t : Nat) (p : Nat × Nat) (hp : p ∈ pls) : Bq g (sd a, sd b, sd d, sd t) p := by
  have cg : ∀ (s s' : St) (p q : Nat × Nat), (∀ m, qp s (sg F0) (b2 g) O p m = qp s' (sg F0) (b2 g) O q m) → (∀ m, PF s F0 (b2 g) m = PF s' F0 (b2 g) m) → Bq g s' q → Bq g s p :=
    fun s s' p q e1 e2 h => ⟨le_cg _ _ _ _ (fun m => (e1 m).symm) (fun m => (e2 m).symm) h.1, le_cg _ _ _ _ (fun m => congrArg ratR.neg (e1 m).symm) (fun m => (e2 m).symm) h.2⟩
  have i0 : ∀ a b d t, InS (sd a, sd b, sd d, sd t) O := fun a b d t => ⟨Nat.succ_pos _, Nat.succ_pos _, Nat.succ_pos _, Nat.succ_pos _⟩
  have x03 : ∀ a b d t, Bq g (sd a, sd b, sd d, sd t) (0, 3) := fun a b d t =>
    cg _ (w23 (sd a, sd b, sd d, sd t)) (0, 3) (0, 2) (q23 _ (sg F0) (b2 g) O (i0 a b d t) (0, 3) InsSwap.i03) (zn23 _ (sg F0) (b2 g)) (bq3 g hg a b t d (0, 2) InsSwap.j02)
  have x13 : ∀ a b d t, Bq g (sd a, sd b, sd d, sd t) (1, 3) := fun a b d t =>
    cg _ (w23 (sd a, sd b, sd d, sd t)) (1, 3) (1, 2) (q23 _ (sg F0) (b2 g) O (i0 a b d t) (1, 3) InsSwap.i13) (zn23 _ (sg F0) (b2 g)) (bq3 g hg a b t d (1, 2) InsSwap.j12)
  have x23 : Bq g (sd a, sd b, sd d, sd t) (2, 3) :=
    cg _ (w12 (sd a, sd b, sd d, sd t)) (2, 3) (1, 3) (q12 _ (sg F0) (b2 g) O (i0 a b d t) (2, 3) InsSwap.i23) (zn12 _ (sg F0) (b2 g)) (x13 a d b t)
  exact all6 (fun p => Bq g (sd a, sd b, sd d, sd t) p) (bq3 g hg a b d t _ InsSwap.j01) (bq3 g hg a b d t _ InsSwap.j02) (x03 a b d t) (bq3 g hg a b d t _ InsSwap.j12) (x13 a b d t) x23 p hp

theorem pf_ge (a b d t : Nat) : Ge (PF (sd a, sd b, sd d, sd t) F0 (b2 g)) := by
  have pn : ∀ m, An (sd a, sd b, sd d) g s0 (dd (dd t)) m = PF (sd a, sd b, sd d, sd t) F0 (b2 g) m := fun m => pn_0 m (sd a, sd b, sd d) _ g
  refine ⟨(ClosedStep.pf_nb _ ⟨sd_big a, sd_big b, sd_big d, sd_big t⟩ F0 (b2 g) (BoxDbl.b2_nn g hg)).bd, fun m => ?_⟩
  rw [← pn m]
  exact SideLim.an_ge (sd a, sd b, sd d) g s0 ⟨sd_big a, sd_big b, sd_big d⟩ (dd t + dd t) m

theorem q_bd (a b d t : Nat) (p : Nat × Nat) (hp : p ∈ pls) : Bd (qp (sd a, sd b, sd d, sd t) (sg F0) (b2 g) O p) := by
  have q := PairBox.qp_bd (bx (sd a, sd b, sd d) (dd (dd t))) (sg4 (sd a, sd b, sd d) s0 (fun _ => no)) (BoxDbl.sg4_ab (sd a, sd b, sd d) s0 s0_ab _) (b2 g) (BoxDbl.b2_nn g hg) O
    ⟨Nat.succ_pos _, Nat.succ_pos _, Nat.succ_pos _, Nat.succ_pos _⟩ p hp
  obtain ⟨B, B0, hB⟩ := q
  exact ⟨B, B0, fun m => by
    have h := hB m
    rw [k_q g a b d (dd (dd t)) p hp m] at h
    exact h⟩

/-- the means of all planes in two boxes -/
def MB (g : Q) (s s' : St) (e : Q) : Prop :=
  ∀ p, p ∈ pls → Me (qp s (sg F0) (b2 g) O p) (PF s F0 (b2 g)) (qp s' (sg F0) (b2 g) O p) (PF s' F0 (b2 g)) e

/-- **one doubling of the side 3** -/
theorem st3 (i t : Nat) (ht : t = WedgeConv.Mj (i + 2)) (a b d : Nat) (x0 x1 x2 e : Q) (h : Lz g (a, b, d, t) x0 x1 x2 e) (h0 : ratO.le ratR.zero e) (h1 : ratO.le e (l 5000)) :
    MB g (sd a, sd b, sd d, sd t) (sd a, sd b, sd d, sd (dd t)) (ratR.add e e) := fun p hp => by
  have e1 : ratO.le e ratR.one := ratO.le_trans _ _ _ h1 (le_dec (.l 5000) .o (by decide +kernel))
  have hL : 1 < sd a ∧ 1 < sd b ∧ 1 < sd d := ⟨sd_big a, sd_big b, sd_big d⟩
  have pn : ∀ n m, An (sd a, sd b, sd d) g s0 n m = PF (sd a, sd b, sd d, n + 1) F0 (b2 g) m := fun n m => pn_0 m (sd a, sd b, sd d) n g
  have lz : Le (sq (An (sd a, sd b, sd d) g s0 (dd t))) (cm (ratR.add ratR.one e) (An (sd a, sd b, sd d) g s0 (dd (dd t)))) :=
    le_cg _ _ _ _ (fun m => congrArg (fun x => ratR.mul x x) (pn (dd t) m).symm) (fun m => congrArg (ratR.mul (o1 e)) (pn (dd (dd t)) m).symm) h.l3
  have hA := TimeDecay.dbl (sd a, sd b, sd d) g s0 hg s0_ab t e e1 h0 (an_nn (sd a, sd b, sd d) g s0 hg s0_ab hL (dd t + dd t)) lz
  have ee : ratO.le (ratR.mul e e) e := ratO.le_trans _ _ _ (GramCorr.mr _ _ _ e1 h0) (R2aAbs.leq ratR ratO _ _ (ratR.one_mul e))
  have gA := pf_ge g hg a b d t
  have gB := pf_ge g hg a b d (dd t)
  have hB : Le (sq (PF (sd a, sd b, sd d, sd t) F0 (b2 g))) (cm (ratR.add ratR.one e) (PF (sd a, sd b, sd d, sd (dd t)) F0 (b2 g))) :=
    le_tran _ _ _ (le_cg _ _ _ _ (fun m => congrArg (fun x => ratR.mul x x) (pn _ m)) (fun m => congrArg (ratR.mul (ratR.add ratR.one (ratR.mul e e))) (pn _ m)) hA)
      (le_of _ _ (fun m => GramCorr.mr _ _ _ (ratO.add_le_add _ _ _ _ (ratO.le_refl _) ee) (ratO.le_trans _ _ _ one_nn (gB.ge m))))
  have dq := side3 g hg a b d i t ht x0 x1 x2 e h h0 h1 p hp
  have bq := bq_all g hg a b d (dd t) p hp
  exact me_of _ _ _ _ e h0 (q_bd g hg a b d t p hp) (q_bd g hg a b d (dd t) p hp) gA gB dq.1 dq.2 bq.1 bq.2 (ClosedStep.dbl0 g hg (sd a, sd b, sd d) (dd t)) hB

end

end MeanStep

#print axioms MeanStep.nn_mul
#print axioms MeanStep.me_tr
#print axioms MeanStep.me_of
#print axioms MeanStep.av_bd
#print axioms MeanStep.bq_all
#print axioms MeanStep.st3

/-
  ym/InsSwap — T45, CL1-b3 step 4b and CL3: the insertion of a plaquette under the exchange of two directions, and the doubling of any side.
    q01, q12, q23   the insertion PlaqMean.qp of a plaquette of the plane p in a box is the insertion of the exchanged plane in the exchanged box
    qp_sg           the insertion depends on the signs on the six planes only
    Cl s s' p       the two inequalities of ym/PairBox for the boxes s, s' and a plaquette of the plane p at the origin:
                    a A + B ≤ b + A² and b + B ≤ a A + A², A, B the partition functions, a, b the insertions
    cl_all          **Cl holds for every plane p and the doubling of each side whose direction is not in p**, every β ≥ 0 and all sides
  The two directions in the plane itself are not covered.  Lean 4 core only, no axioms.
-/
import ym.PairBox

namespace InsSwap

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.RatORing HaarGenP HaarGenI SphPos IntPos LinkOut SliceKer LatKer Recode BoxKer StepAct LimLe GSeq
open TwistGap UnitAct TrFlux
open TwistBox (St pls sg)
open GBox
open PlaqMean (qp iP iP_val re4_cg)
open BoxDbl (b2 An)
open FluxSwap (PF s0 s0_ab pn_0 zn_ext)
open ClosedStep (F0 le_cg)
open PairBox (t1 t2 pair_box)

/-! ## the six planes -/

theorem i01 : (0, 1) ∈ pls := .head _
theorem i02 : (0, 2) ∈ pls := .tail _ (.head _)
theorem i03 : (0, 3) ∈ pls := .tail _ (.tail _ (.head _))
theorem i12 : (1, 2) ∈ pls := .tail _ (.tail _ (.tail _ (.head _)))
theorem i13 : (1, 3) ∈ pls := .tail _ (.tail _ (.tail _ (.tail _ (.head _))))
theorem i23 : (2, 3) ∈ pls := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
theorem j01 : (0, 1) ∈ pl3 := .head _
theorem j02 : (0, 2) ∈ pl3 := .tail _ (.head _)
theorem j12 : (1, 2) ∈ pl3 := .tail _ (.tail _ (.head _))

/-! ## the exchange 01 -/

theorem m01 : ∀ p, p ∈ pls → so (s01 p.1) (s01 p.2) ∈ pls := all6 _ i01 i12 i13 i02 i03 i23

/-- **the insertion in the exchanged box** -/
theorem q01 (s : St) (σ : St → Nat × Nat → Q) (β : Q) (z : St) (hz : InS s z) (p : Nat × Nat) (hp : p ∈ pls) (m : Nat) :
    qp s (g01 σ) β z p m = qp (w01 s) σ β (w01 z) (so (s01 p.1) (s01 p.2)) m := by
  unfold qp
  rw [n01 s]
  refine (int_recode (C4 s) (c01 s) _ _ (fun c c' hc hc' uc uc' h => ?_)).symm
  have b := TwistBox.pls_lt p hp
  have e : ∀ y μ, InS s y → μ < 4 → lq c' (ix s y μ) = lq c (ix (w01 s) (w01 y) (s01 μ)) := fun y μ hy hμ => by
    refine lq_eq c c' _ _ ?_ ?_ (h (y, μ) ⟨hy, hμ⟩).symm
    · rw [hc]
      exact (c01 s).lt (y, μ) ⟨hy, hμ⟩
    · rw [hc']
      exact (C4 s).lt (y, μ) ⟨hy, hμ⟩
  have a1 : Act s (g01 σ) β (fun z μ => lq c' (ix s z μ)) = Act (w01 s) σ β (fun z μ => lq c (ix (w01 s) z μ)) :=
    (act_ext s (g01 σ) β _ (fun y μ => lq c (ix (w01 s) (w01 y) (s01 μ))) e).trans (act01 s σ β (fun z μ => lq c (ix (w01 s) z μ)))
  have a2 : pt s (g01 σ) ratR.one (fun z μ => lq c' (ix s z μ)) z p = pt (w01 s) σ ratR.one (fun z μ => lq c (ix (w01 s) z μ)) (w01 z) (so (s01 p.1) (s01 p.2)) :=
    Eq.trans (congrArg (ratR.mul (ratR.mul ratR.one (g01 σ z p))) (re4_cg (e z p.1 hz b.1) (e _ p.2 (nx_in s z hz p.1) b.2) (e _ p.1 (nx_in s z hz p.2) b.1) (e z p.2 hz b.2)))
      (pt01 s σ ratR.one (fun z μ => lq c (ix (w01 s) z μ)) z p b.1 b.2)
  rw [iP_val (w01 s) σ β m (w01 z) (w01_in' s z hz) _ (m01 p hp) c (hc.trans (n01 s).symm) uc, iP_val s (g01 σ) β m z hz p hp c' hc' uc', a1, a2]

/-! ## the exchange 12 -/

theorem m12 : ∀ p, p ∈ pls → so (s12 p.1) (s12 p.2) ∈ pls := all6 _ i02 i01 i03 i12 i23 i13

/-- **the insertion in the exchanged box** -/
theorem q12 (s : St) (σ : St → Nat × Nat → Q) (β : Q) (z : St) (hz : InS s z) (p : Nat × Nat) (hp : p ∈ pls) (m : Nat) :
    qp s (g12 σ) β z p m = qp (w12 s) σ β (w12 z) (so (s12 p.1) (s12 p.2)) m := by
  unfold qp
  rw [n12 s]
  refine (int_recode (C4 s) (c12 s) _ _ (fun c c' hc hc' uc uc' h => ?_)).symm
  have b := TwistBox.pls_lt p hp
  have e : ∀ y μ, InS s y → μ < 4 → lq c' (ix s y μ) = lq c (ix (w12 s) (w12 y) (s12 μ)) := fun y μ hy hμ => by
    refine lq_eq c c' _ _ ?_ ?_ (h (y, μ) ⟨hy, hμ⟩).symm
    · rw [hc]
      exact (c12 s).lt (y, μ) ⟨hy, hμ⟩
    · rw [hc']
      exact (C4 s).lt (y, μ) ⟨hy, hμ⟩
  have a1 : Act s (g12 σ) β (fun z μ => lq c' (ix s z μ)) = Act (w12 s) σ β (fun z μ => lq c (ix (w12 s) z μ)) :=
    (act_ext s (g12 σ) β _ (fun y μ => lq c (ix (w12 s) (w12 y) (s12 μ))) e).trans (act12 s σ β (fun z μ => lq c (ix (w12 s) z μ)))
  have a2 : pt s (g12 σ) ratR.one (fun z μ => lq c' (ix s z μ)) z p = pt (w12 s) σ ratR.one (fun z μ => lq c (ix (w12 s) z μ)) (w12 z) (so (s12 p.1) (s12 p.2)) :=
    Eq.trans (congrArg (ratR.mul (ratR.mul ratR.one (g12 σ z p))) (re4_cg (e z p.1 hz b.1) (e _ p.2 (nx_in s z hz p.1) b.2) (e _ p.1 (nx_in s z hz p.2) b.1) (e z p.2 hz b.2)))
      (pt12 s σ ratR.one (fun z μ => lq c (ix (w12 s) z μ)) z p b.1 b.2)
  rw [iP_val (w12 s) σ β m (w12 z) (w12_in' s z hz) _ (m12 p hp) c (hc.trans (n12 s).symm) uc, iP_val s (g12 σ) β m z hz p hp c' hc' uc', a1, a2]

/-! ## the exchange 23 -/

theorem m23 : ∀ p, p ∈ pls → so (s23 p.1) (s23 p.2) ∈ pls := all6 _ i01 i03 i02 i13 i12 i23

/-- **the insertion in the exchanged box** -/
theorem q23 (s : St) (σ : St → Nat × Nat → Q) (β : Q) (z : St) (hz : InS s z) (p : Nat × Nat) (hp : p ∈ pls) (m : Nat) :
    qp s (g23 σ) β z p m = qp (w23 s) σ β (w23 z) (so (s23 p.1) (s23 p.2)) m := by
  unfold qp
  rw [n23 s]
  refine (int_recode (C4 s) (c23 s) _ _ (fun c c' hc hc' uc uc' h => ?_)).symm
  have b := TwistBox.pls_lt p hp
  have e : ∀ y μ, InS s y → μ < 4 → lq c' (ix s y μ) = lq c (ix (w23 s) (w23 y) (s23 μ)) := fun y μ hy hμ => by
    refine lq_eq c c' _ _ ?_ ?_ (h (y, μ) ⟨hy, hμ⟩).symm
    · rw [hc]
      exact (c23 s).lt (y, μ) ⟨hy, hμ⟩
    · rw [hc']
      exact (C4 s).lt (y, μ) ⟨hy, hμ⟩
  have a1 : Act s (g23 σ) β (fun z μ => lq c' (ix s z μ)) = Act (w23 s) σ β (fun z μ => lq c (ix (w23 s) z μ)) :=
    (act_ext s (g23 σ) β _ (fun y μ => lq c (ix (w23 s) (w23 y) (s23 μ))) e).trans (act23 s σ β (fun z μ => lq c (ix (w23 s) z μ)))
  have a2 : pt s (g23 σ) ratR.one (fun z μ => lq c' (ix s z μ)) z p = pt (w23 s) σ ratR.one (fun z μ => lq c (ix (w23 s) z μ)) (w23 z) (so (s23 p.1) (s23 p.2)) :=
    Eq.trans (congrArg (ratR.mul (ratR.mul ratR.one (g23 σ z p))) (re4_cg (e z p.1 hz b.1) (e _ p.2 (nx_in s z hz p.1) b.2) (e _ p.1 (nx_in s z hz p.2) b.1) (e z p.2 hz b.2)))
      (pt23 s σ ratR.one (fun z μ => lq c (ix (w23 s) z μ)) z p b.1 b.2)
  rw [iP_val (w23 s) σ β m (w23 z) (w23_in' s z hz) _ (m23 p hp) c (hc.trans (n23 s).symm) uc, iP_val s (g23 σ) β m z hz p hp c' hc' uc', a1, a2]

/-! ## the signs -/

theorem act_sg (s : St) (σ τ : St → Nat × Nat → Q) (h : ∀ z, InS s z → ∀ p, p ∈ pls → σ z p = τ z p) (β : Q) (u : St → Nat → H4 Q) : Act s σ β u = Act s τ β u :=
  ss_ext _ _ (stG s) (fun z hz => ss_ext _ _ pls (fun p hp => congrArg (fun t => ratR.mul (ratR.mul β t) (pl s u z p.1 p.2)) (h z (stG_in s z hz) p hp)))

theorem qp_sg (s : St) (σ τ : St → Nat × Nat → Q) (h : ∀ z, InS s z → ∀ p, p ∈ pls → σ z p = τ z p) (β : Q) (z : St) (hz : InS s z) (p : Nat × Nat) (hp : p ∈ pls) (m : Nat) :
    qp s σ β z p m = qp s τ β z p m := int_eq _ _ _ (fun c hc uc => by
  rw [iP_val s σ β m z hz p hp c hc uc, iP_val s τ β m z hz p hp c hc uc, act_sg s σ τ h]
  have e : pt s σ ratR.one (fun z μ => lq c (ix s z μ)) z p = pt s τ ratR.one (fun z μ => lq c (ix s z μ)) z p :=
    congrArg (fun t => ratR.mul (ratR.mul ratR.one t) (pl s (fun z μ => lq c (ix s z μ)) z p.1 p.2)) (h z hz p hp)
  rw [e])

/-! ## the doubling of any side -/

/-- the origin -/
abbrev O : St := (0, 0, 0, 0)

/-- **the two inequalities** -/
def Cl (g : Q) (s s' : St) (p : Nat × Nat) : Prop :=
  Le (fun m => ratR.add (ratR.mul (qp s (sg F0) (b2 g) O p m) (PF s F0 (b2 g) m)) (PF s' F0 (b2 g) m))
    (fun m => ratR.add (qp s' (sg F0) (b2 g) O p m) (ratR.mul (PF s F0 (b2 g) m) (PF s F0 (b2 g) m))) ∧
  Le (fun m => ratR.add (qp s' (sg F0) (b2 g) O p m) (PF s' F0 (b2 g) m))
    (fun m => ratR.add (ratR.mul (qp s (sg F0) (b2 g) O p m) (PF s F0 (b2 g) m)) (ratR.mul (PF s F0 (b2 g) m) (PF s F0 (b2 g) m)))

theorem cl_cg (g : Q) (s s' t t' : St) (p q : Nat × Nat) (e1 : ∀ m, qp s (sg F0) (b2 g) O p m = qp t (sg F0) (b2 g) O q m) (e2 : ∀ m, qp s' (sg F0) (b2 g) O p m = qp t' (sg F0) (b2 g) O q m)
    (e3 : ∀ m, PF s F0 (b2 g) m = PF t F0 (b2 g) m) (e4 : ∀ m, PF s' F0 (b2 g) m = PF t' F0 (b2 g) m) (h : Cl g t t' q) : Cl g s s' p :=
  ⟨le_cg _ _ _ _ (fun m => by rw [e1, e3, e4]) (fun m => by rw [e2, e3]) h.1, le_cg _ _ _ _ (fun m => by rw [e2, e4]) (fun m => by rw [e1, e3]) h.2⟩

theorem cl01 (g : Q) (s s' : St) (hs : InS s O) (hs' : InS s' O) (p : Nat × Nat) (hp : p ∈ pls) (h : Cl g (w01 s) (w01 s') (so (s01 p.1) (s01 p.2))) : Cl g s s' p :=
  cl_cg g s s' _ _ p _ (q01 s (sg F0) (b2 g) O hs p hp) (q01 s' (sg F0) (b2 g) O hs' p hp) (zn01 s (sg F0) (b2 g)) (zn01 s' (sg F0) (b2 g)) h

theorem cl12 (g : Q) (s s' : St) (hs : InS s O) (hs' : InS s' O) (p : Nat × Nat) (hp : p ∈ pls) (h : Cl g (w12 s) (w12 s') (so (s12 p.1) (s12 p.2))) : Cl g s s' p :=
  cl_cg g s s' _ _ p _ (q12 s (sg F0) (b2 g) O hs p hp) (q12 s' (sg F0) (b2 g) O hs' p hp) (zn12 s (sg F0) (b2 g)) (zn12 s' (sg F0) (b2 g)) h

theorem cl23 (g : Q) (s s' : St) (hs : InS s O) (hs' : InS s' O) (p : Nat × Nat) (hp : p ∈ pls) (h : Cl g (w23 s) (w23 s') (so (s23 p.1) (s23 p.2))) : Cl g s s' p :=
  cl_cg g s s' _ _ p _ (q23 s (sg F0) (b2 g) O hs p hp) (q23 s' (sg F0) (b2 g) O hs' p hp) (zn23 s (sg F0) (b2 g)) (zn23 s' (sg F0) (b2 g)) h

section
variable (g : Q) (hg : ratO.le ratR.zero g) (a b c n : Nat) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
include hg ha hb hc

/-- the side 3 -/
theorem cl_3 (p : Nat × Nat) (hp : p ∈ pl3) : Cl g (a, b, c, t1 n + 1) (a, b, c, t2 n + 1) p := by
  have q := pair_box (a, b, c) n g s0 hg s0_ab (0, 0, 0) ⟨ha, hb, hc⟩ p hp
  have k : ∀ t m, qp (bx (a, b, c) t) (sg4 (a, b, c) s0 (fun _ => no)) (b2 g) O p m = qp (a, b, c, t + 1) (sg F0) (b2 g) O p m := fun t m =>
    qp_sg (bx (a, b, c) t) _ _ (fun z _ => all6 (fun p => sg4 (a, b, c) s0 (fun _ => no) z p = sg [] z p) rfl rfl rfl rfl rfl rfl) (b2 g) O ⟨ha, hb, hc, Nat.succ_pos t⟩ p (TrIns.p6 p hp) m
  have r : ∀ t m, An (a, b, c) g s0 t m = PF (a, b, c, t + 1) F0 (b2 g) m := fun t m => pn_0 m (a, b, c) t g
  exact ⟨le_cg _ _ _ _ (fun m => congr (congrArg ratR.add (congr (congrArg ratR.mul (k (t1 n) m)) (r (t1 n) m))) (r (t2 n) m))
      (fun m => congr (congrArg ratR.add (k (t2 n) m)) (congr (congrArg ratR.mul (r (t1 n) m)) (r (t1 n) m))) q.1,
    le_cg _ _ _ _ (fun m => congr (congrArg ratR.add (k (t2 n) m)) (r (t2 n) m))
      (fun m => congr (congrArg ratR.add (congr (congrArg ratR.mul (k (t1 n) m)) (r (t1 n) m))) (congr (congrArg ratR.mul (r (t1 n) m)) (r (t1 n) m))) q.2⟩

/-- the side 2 -/
theorem cl_2 : Cl g (a, b, t1 n + 1, c) (a, b, t2 n + 1, c) (0, 1) ∧ Cl g (a, b, t1 n + 1, c) (a, b, t2 n + 1, c) (0, 3) ∧ Cl g (a, b, t1 n + 1, c) (a, b, t2 n + 1, c) (1, 3) := by
  have i1 : InS (a, b, t1 n + 1, c) O := ⟨ha, hb, Nat.succ_pos _, hc⟩
  have i2 : InS (a, b, t2 n + 1, c) O := ⟨ha, hb, Nat.succ_pos _, hc⟩
  have q := cl_3 g hg a b c n ha hb hc
  exact ⟨cl23 g _ _ i1 i2 (0, 1) i01 (q (0, 1) j01), cl23 g _ _ i1 i2 (0, 3) i03 (q (0, 2) j02), cl23 g _ _ i1 i2 (1, 3) i13 (q (1, 2) j12)⟩

/-- the side 1 -/
theorem cl_1 : Cl g (a, t1 n + 1, b, c) (a, t2 n + 1, b, c) (0, 2) ∧ Cl g (a, t1 n + 1, b, c) (a, t2 n + 1, b, c) (0, 3) ∧ Cl g (a, t1 n + 1, b, c) (a, t2 n + 1, b, c) (2, 3) := by
  have i1 : InS (a, t1 n + 1, b, c) O := ⟨ha, Nat.succ_pos _, hb, hc⟩
  have i2 : InS (a, t2 n + 1, b, c) O := ⟨ha, Nat.succ_pos _, hb, hc⟩
  obtain ⟨q1, q2, q3⟩ := cl_2 g hg a b c n ha hb hc
  exact ⟨cl12 g _ _ i1 i2 (0, 2) i02 q1, cl12 g _ _ i1 i2 (0, 3) i03 q2, cl12 g _ _ i1 i2 (2, 3) i23 q3⟩

/-- the side 0 -/
theorem cl_0 : Cl g (t1 n + 1, a, b, c) (t2 n + 1, a, b, c) (1, 2) ∧ Cl g (t1 n + 1, a, b, c) (t2 n + 1, a, b, c) (1, 3) ∧ Cl g (t1 n + 1, a, b, c) (t2 n + 1, a, b, c) (2, 3) := by
  have i1 : InS (t1 n + 1, a, b, c) O := ⟨Nat.succ_pos _, ha, hb, hc⟩
  have i2 : InS (t2 n + 1, a, b, c) O := ⟨Nat.succ_pos _, ha, hb, hc⟩
  obtain ⟨q1, q2, q3⟩ := cl_1 g hg a b c n ha hb hc
  exact ⟨cl01 g _ _ i1 i2 (1, 2) i12 q1, cl01 g _ _ i1 i2 (1, 3) i13 q2, cl01 g _ _ i1 i2 (2, 3) i23 q3⟩

/-- **every plane, every side outside the plane** -/
theorem cl_all :
    (∀ p, p ∈ pl3 → Cl g (a, b, c, t1 n + 1) (a, b, c, t2 n + 1) p) ∧
    (Cl g (a, b, t1 n + 1, c) (a, b, t2 n + 1, c) (0, 1) ∧ Cl g (a, b, t1 n + 1, c) (a, b, t2 n + 1, c) (0, 3) ∧ Cl g (a, b, t1 n + 1, c) (a, b, t2 n + 1, c) (1, 3)) ∧
    (Cl g (a, t1 n + 1, b, c) (a, t2 n + 1, b, c) (0, 2) ∧ Cl g (a, t1 n + 1, b, c) (a, t2 n + 1, b, c) (0, 3) ∧ Cl g (a, t1 n + 1, b, c) (a, t2 n + 1, b, c) (2, 3)) ∧
    (Cl g (t1 n + 1, a, b, c) (t2 n + 1, a, b, c) (1, 2) ∧ Cl g (t1 n + 1, a, b, c) (t2 n + 1, a, b, c) (1, 3) ∧ Cl g (t1 n + 1, a, b, c) (t2 n + 1, a, b, c) (2, 3)) :=
  ⟨cl_3 g hg a b c n ha hb hc, cl_2 g hg a b c n ha hb hc, cl_1 g hg a b c n ha hb hc, cl_0 g hg a b c n ha hb hc⟩

end

end InsSwap

#print axioms InsSwap.q01
#print axioms InsSwap.q12
#print axioms InsSwap.q23
#print axioms InsSwap.qp_sg
#print axioms InsSwap.cl_3
#print axioms InsSwap.cl_all

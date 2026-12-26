/-
  ym/SideIff — T45, CL1-b3, step 4b, route 3, step 3-5b1g: the condition on the three space sides (ym/LossSide) is equivalent to OneCell.
    steps        if the box with sides n satisfies Start, then doubling the time and then the three space sides one after the
                 other has the losses 1.0001, 1.0003, 1.0009, 1.0037 at most (from the constants of ym/ClosedCyc)
    lows         Z0 of a box with one side doubled is at most Z0(box)², in the order of the sides used by ym/LossSide
    side_start   **so the three steps of SideFall lead to 1.0082 < 1.01**
    side_back    **OneCell gives SideFall κ p for κ = 7/1000 and every p**;  side_iff: they are equivalent
  Together with ym/FallIff: OneCell, Fall and SideFall are three forms of one open statement, none stronger than the others.
  Status: OneCell is not proved here.  Lean 4 core only, no axioms.
-/
import ym.FallIff

namespace SideIff

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.RatORing LimLe GSeq BoxDbl SideLim FluxSwap ClosedStep ClosedCyc ClosedOne
open TwistBox (St)
open YMChain (Pos)
open LinkIntegral (pwR)
open LossSplit (hb fb)
open LossGap (Lo Up)
open LossSide (tb h1 h2 s1 s2 Sp SideFall rev)
open FallIff (ex_add pw_one k_pos one_sym)

theorem up_cg (s s' a a' : St) (g u : Q) (e : ∀ m, PF s F0 (b2 g) m = PF a F0 (b2 g) m) (e' : ∀ m, PF s' F0 (b2 g) m = PF a' F0 (b2 g) m) (h : Up s s' F0 g u) :
    Up a a' F0 g u := le_cg _ _ _ _ (fun m => congrArg (fun t => ratR.mul t t) (e m)) (fun m => congrArg (ratR.mul u) (e' m)) h

theorem lo_cg (s s' a a' : St) (g : Q) (e : ∀ m, PF s F0 (b2 g) m = PF a F0 (b2 g) m) (e' : ∀ m, PF s' F0 (b2 g) m = PF a' F0 (b2 g) m)
    (h : Le (PF s' F0 (b2 g)) (sq (PF s F0 (b2 g)))) : Lo a a' F0 g ratR.one := by
  refine le_cg _ _ _ _ (fun m => ?_) (fun m => congrArg (fun t => ratR.mul t t) (e m)) h
  show PF s' F0 (b2 g) m = ratR.mul ratR.one (PF a' F0 (b2 g) m)
  rw [e' m]
  exact (ratR.one_mul _).symm

/-- **the losses of the four steps** -/
theorem steps (g : Q) (hg : ratO.le ratR.zero g) (n : Nat) (h : Start g (n, n, n, n)) :
    Up (fb n) (tb n) F0 g (l 10001) ∧ Up (tb n) (s1 n) F0 g (l 10003) ∧ Up (s1 n) (s2 n) F0 g (l 10009) ∧ Up (s2 n) (fb (dd n)) F0 g (l 10037) := by
  have q1 := step3 g hg (n, n, n, n) _ _ _ _ _ _ _ h c1
  have q3 := step3 g hg (n, n, dd n, n) _ _ _ _ _ _ _ (ex_a g _ _ _ q1) c2
  have q5 := step3 g hg (dd n, dd n, n, n) _ _ _ _ _ _ _ (ex_a g _ _ _ (ex_b g _ _ _ q3)) c3
  have q7 := step3 g hg (dd n, dd n, dd n, n) _ _ _ _ _ _ _ (ex_a g _ _ _ q5) c4
  refine ⟨?_, ?_, ?_, q7.l3⟩
  · exact up_cg (sd n, sd n, sd n, sd n) (sd n, sd n, sd n, sd (dd n)) _ _ g _ (fun _ => rfl) (fun m => rev _ _ _ _ _ m) q1.l3
  · exact up_cg (sd n, sd n, sd (dd n), sd n) (sd n, sd n, sd (dd n), sd (dd n)) _ _ g _ (fun m => swB_0 _ _ m) (fun m => swB_0 _ _ m) q3.l3
  · exact up_cg (sd (dd n), sd (dd n), sd n, sd n) (sd (dd n), sd (dd n), sd n, sd (dd n)) _ _ g _ (fun _ => rfl) (fun m => swA_0 _ _ m) q5.l3

/-- a box with one side doubled -/
theorem lows (g : Q) (hg : ratO.le ratR.zero g) (n : Nat) : Lo (fb n) (h1 n) F0 g ratR.one ∧ Lo (h1 n) (h2 n) F0 g ratR.one ∧ Lo (h2 n) (hb (dd n)) F0 g ratR.one := by
  refine ⟨?_, ?_, ?_⟩
  · exact lo_cg (sd n, sd n, sd n, sd n) (sd n, sd n, sd n, sd (dd n)) _ _ g (fun _ => rfl) (fun m => swB_0 _ _ m) (dbl0 g hg (sd n, sd n, sd n) (dd n))
  · exact lo_cg (sd (dd n), sd n, sd n, sd n) (sd (dd n), sd n, sd n, sd (dd n)) _ _ g (fun m => swA_0 _ _ m) (fun m => swA_0 _ _ m) (dbl0 g hg (sd (dd n), sd n, sd n) (dd n))
  · exact lo_cg (sd n, sd (dd n), sd (dd n), sd n) (sd n, sd (dd n), sd (dd n), sd (dd n)) _ _ g (fun _ => rfl) (fun _ => rfl) (dbl0 g hg (sd n, sd (dd n), sd (dd n)) (dd n))

/-- the room between 1.01 and u − d -/
theorem room (p : Nat) (u d : Q) (hu : ratO.le (l 10170) u) (hd : ratO.le ratR.zero d) (h : ratO.le (ratR.mul d (pwR ratR u p)) (l 70)) :
    ratO.le (l 10100) (ratR.add u (ratR.neg d)) := by
  have o : ratO.le ratR.one (l 10170) := le_dec .o (.l 10170) (by decide +kernel)
  have w := pw_one u (ratO.le_trans _ _ _ o hu) p
  have e : ratO.le (ratR.add (l 10100) (l 70)) (l 10170) := le_dec (.add (.l 10100) (.l 70)) (.l 10170) (by decide +kernel)
  have a := LimLe.add_nn _ _ (UVRec.to_sub ratR ratO _ _ hu) (UVRec.to_sub ratR ratO _ _ h)
  have b := LimLe.add_nn _ _ (ratO.mul_nonneg _ _ hd (UVRec.to_sub ratR ratO _ _ w)) (UVRec.to_sub ratR ratO _ _ e)
  refine UVRec.of_cert ratR ratO _ _ _ (LimLe.add_nn _ _ a b) ?_
  generalize pwR ratR u p = q
  generalize l 10100 = x
  generalize l 70 = y
  generalize l 10170 = z
  lib_ring

/-- **the three steps from Start** -/
theorem side_start (g : Q) (hg : ratO.le ratR.zero g) (n : Nat) (h : Start g (n, n, n, n)) (y : Q) (hy : ratO.le (l 10100) y) : ∃ u0 u1 u2,
    ratO.le ratR.zero u0 ∧ ratO.le ratR.zero u1 ∧ ratO.le ratR.zero u2 ∧ Up (fb n) (tb n) F0 g u0 ∧
    Sp (fb n) (h1 n) (tb n) (s1 n) g u0 u1 ∧ Sp (h1 n) (h2 n) (s1 n) (s2 n) g u1 u2 ∧ Sp (h2 n) (hb (dd n)) (s2 n) (fb (dd n)) g u2 y := by
  obtain ⟨a0, a1, a2, a3⟩ := steps g hg n h
  obtain ⟨b1, b2, b3⟩ := lows g hg n
  refine ⟨l 10001, l 10006, l 10022, le_dec .z (.l 10001) (by decide +kernel), le_dec .z (.l 10006) (by decide +kernel), le_dec .z (.l 10022) (by decide +kernel), a0,
    ⟨ratR.one, _, one_pos, ?_, b1, a1⟩, ⟨ratR.one, _, one_pos, ?_, b2, a2⟩, ⟨ratR.one, _, one_pos, ?_, b3, a3⟩⟩
  · exact le_dec (.mul (.mul (.l 10001) (.l 10001)) (.l 10003)) (.mul (.mul .o .o) (.l 10006)) (by decide +kernel)
  · exact le_dec (.mul (.mul (.l 10006) (.l 10006)) (.l 10009)) (.mul (.mul .o .o) (.l 10022)) (by decide +kernel)
  · have e : ratO.le (ratR.mul (ratR.mul (l 10022) (l 10022)) (l 10037)) (l 10100) := le_dec (.mul (.mul (.l 10022) (.l 10022)) (.l 10037)) (.l 10100) (by decide +kernel)
    refine ratO.le_trans _ _ _ e (ratO.le_trans _ _ _ hy (R2aAbs.leq ratR ratO _ _ ?_))
    exact ((congrArg (fun t => ratR.mul t y) (ratR.one_mul ratR.one)).trans (ratR.one_mul y)).symm

theorem dbl_inj : ∀ a b : Nat, a + a = b + b → a = b
  | 0, 0, _ => rfl
  | 0, b + 1, h => nomatch h
  | a + 1, 0, h => nomatch h
  | a + 1, b + 1, h => by
    have h' : (a + 1 + a) + 1 = (b + 1 + b) + 1 := h
    rw [Nat.succ_add a a, Nat.succ_add b b] at h'
    exact congrArg Nat.succ (dbl_inj a b (Nat.succ.inj (Nat.succ.inj h')))

theorem sd_inj (a b : Nat) (h : sd a = sd b) : a = b := by
  have h' : (a + a + 1 + (a + a + 1)) + 2 = (b + b + 1 + (b + b + 1)) + 2 := h
  exact dbl_inj a b (Nat.succ.inj (dbl_inj _ _ (Nat.succ.inj (Nat.succ.inj h'))))

/-- **the condition gives the law of the three space sides** -/
theorem side_back (p : Nat) (O : OneCell) : SideFall (l 70) p := fun g hg => by
  obtain ⟨K, n0, hn, h⟩ := O g hg
  refine ⟨K + 5, fun k n hk e u d hu hd hdu _ => ?_⟩
  obtain ⟨i, rfl⟩ := ex_add (K + 5) k hk
  have s := all_box g hg _ (one_sym g hg n0 h) i
  rw [it_eq] at s
  have en : n = ClosedCyc.dn (ClosedCyc.dn n0 5) i := sd_inj _ _ (e.trans (sd_pow (dn n0 5) (K + 5) (sd_pow n0 K hn 5) i).symm)
  rw [← en] at s
  exact side_start g hg n s _ (room p u d hu hd hdu)

/-- **equivalence** -/
theorem side_iff (p : Nat) : SideFall (l 70) p ↔ OneCell := ⟨LossSide.one_side (l 70) p k_pos, side_back p⟩

end SideIff

#print axioms SideIff.steps
#print axioms SideIff.lows
#print axioms SideIff.room
#print axioms SideIff.side_start
#print axioms SideIff.sd_inj
#print axioms SideIff.side_back
#print axioms SideIff.side_iff

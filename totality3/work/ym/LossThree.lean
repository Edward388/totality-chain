/-
  ym/LossThree — T45, CL1-b3, step 4b, route 3, step 3-5b1g: the loss without flux, with the states of electric flux in every space direction removed.
  The time is the direction 0 and the three space sides are equal, h = (T/2, L, L, L), s = (T, L, L, L), T = L.
  D = 3 Zq − Z0.  A state with electric flux in j of the three space directions has in Z(03) + Z(02) + Z(01) − Z0 the coefficient
  2, 0, −2, −4 for j = 0, 1, 2, 3, and the three single twists have the same partition function by the symmetry of the box (this
  reading of D is a motivation, it is not proved or used here).
    Ev3 ρ        the condition D(h)² ≤ 2 ρ D(s); if only the states without electric flux are left it reads T0(h)² ≤ ρ T0(s)
    three_split  **Ev3 ρ and Zq(h) ≥ a Z0(h) give Z0(h)² ≤ c Z0(s) for every c with 4 ρ ≤ (3 a − 1)² c, a ≥ 1/3**
    one_three    with ρ = 101/100 and a = 999/1000 this is the condition One of ym/ClosedOne
    cells3       the gain of the ratio of one twist on the boxes h, and Ev3 on all large boxes (Ev3Cell), give OneCell
  Status: Ev3Cell and the gain are not proved here.  Ev3Cell is a gap above the vacuum in the sector without electric flux at the
  scale L, at every coupling.  Lean 4 core only, no axioms.
-/
import ym.LossSplit

namespace LossThree

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.RatORing LimLe GSeq BoxDbl SideLim FluxSwap ClosedStep ClosedCyc ClosedOne StartSmall
open TwistBox (St)
open YMChain (Pos)
open TwistGrow (Ql QGain)
open LossSplit (hb fb hb_big fb_big HQ hq hq_eq hq_big)

/-- three -/
def th : Q := ratR.add (ratR.add ratR.one ratR.one) ratR.one

theorem th_nn : ratO.le ratR.zero th := LimLe.add_nn _ _ LimLe.two_pos.1 one_nn

/-- 3 Zq − Z0 -/
def dd3 (s : St) (g : Q) : Sq := fun m => ratR.add (ratR.mul th (PF s Fq (b2 g) m)) (ratR.mul (ratR.neg ratR.one) (PF s F0 (b2 g) m))

def Ev3 (g ρ : Q) (n : Nat) : Prop := Le (sq (dd3 (hb n) g)) (cm (ratR.mul (ratR.add ratR.one ratR.one) ρ) (dd3 (fb n) g))

theorem bd_d3 (s : St) (hs : Big s) (g : Q) (hg : ratO.le ratR.zero g) : Bd (dd3 s g) :=
  bd_add _ _ (bd_mul _ _ (bd_const _) (pf_nb s hs Fq (b2 g) (b2_nn g hg)).bd) (bd_mul _ _ (bd_const _) (pf_nb s hs F0 (b2 g) (b2_nn g hg)).bd)

/-- 3 a − 1 -/
def ta (a : Q) : Q := ratR.add (ratR.mul th a) (ratR.neg ratR.one)

/-- **the loss from the sector without electric flux** -/
theorem three_split (g : Q) (hg : ratO.le ratR.zero g) (n : Nat) (ρ a c : Q) (hρ : ratO.le ratR.zero ρ) (ha : Pos ratR ratO (ta a))
    (hc : ratO.le (ratR.mul (ratR.mul (ratR.add ratR.one ratR.one) ρ) (ratR.add ratR.one ratR.one)) (ratR.mul (ratR.mul (ta a) (ta a)) c))
    (E : Ev3 g ρ n) (H : HQ g a n) : Le (sq (PF (hb n) F0 (b2 g))) (cm c (PF (fb n) F0 (b2 g))) := by
  have z1 := pf_nb _ (hb_big n) F0 (b2 g) (b2_nn g hg)
  have z2 := pf_nb _ (fb_big n) F0 (b2 g) (b2_nn g hg)
  have x : Le (cm (ta a) (PF (hb n) F0 (b2 g))) (dd3 (hb n) g) := by
    refine le_cg _ _ _ _ (fun m => ?_) (fun m => rfl) (le_add _ _ _ _ (cm_le th th_nn _ _ H) (le_ref (cm (ratR.neg ratR.one) (PF (hb n) F0 (b2 g)))))
    unfold cm ta
    lib_ring
  have nx := nb_cm (ta a) ha.1 _ z1
  have y := LossLim.sq_mono _ _ nx.bd (bd_d3 _ (hb_big n) g hg) (le_of _ _ nx.nn) x
  have q : Le (dd3 (fb n) g) (cm (ratR.add ratR.one ratR.one) (PF (fb n) F0 (b2 g))) := by
    refine le_cg _ _ _ _ (fun m => rfl) (fun m => ?_) (le_add _ _ _ _ (cm_le th th_nn _ _ (pq_le g hg (sd n, sd n, sd n) (n + n + 1))) (le_ref (cm (ratR.neg ratR.one) (PF (fb n) F0 (b2 g)))))
    show ratR.add (ratR.mul th (PF (fb n) F0 (b2 g) m)) (ratR.mul (ratR.neg ratR.one) (PF (fb n) F0 (b2 g) m)) = ratR.mul (ratR.add ratR.one ratR.one) (PF (fb n) F0 (b2 g) m)
    unfold th
    lib_ring
  have r0 : ratO.le ratR.zero (ratR.mul (ratR.add ratR.one ratR.one) ρ) := ratO.mul_nonneg _ _ LimLe.two_pos.1 hρ
  have w := le_tran _ _ _ (le_tran _ _ _ y E) (cm_le _ r0 _ _ q)
  have v := le_tran _ _ _ w (le_tran _ _ _ (le_eq _ _ (cm_cm _ _ _)) (cm_mono _ _ hc _ z2))
  refine cm_cancel (ratR.mul (ta a) (ta a)) ⟨SphPos.sq0 _, GainLoss.pos_ne _ _ ha ha⟩ _ _ ?_
  exact le_cg _ _ _ _ (fun m => sq_cm _ _ m) (fun m => (cm_cm _ _ _ m).symm) v

/-- 3 a − 1 ≥ 1 for a = 999/1000 -/
theorem ta_pos : Pos ratR ratO (ta (l 9990)) := by
  have h : ratO.le ratR.one (ta (l 9990)) := le_dec .o (.add (.mul (.add (.add .o .o) .o) (.l 9990)) (.neg .o)) (by decide +kernel)
  exact ⟨nn_ge _ h, fun e => one_pos.2 (ratO.le_antisymm _ _ (e ▸ h) one_nn)⟩

theorem one_three (g : Q) (hg : ratO.le ratR.zero g) (n : Nat) (E : Ev3 g (l 10100) n) (H : HQ g (l 9990) n) : One g n :=
  three_split g hg n (l 10100) (l 9990) (l 10170) (le_dec .z (.l 10100) (by decide +kernel)) ta_pos
    (le_dec (.mul (.mul (.add .o .o) (.l 10100)) (.add .o .o))
      (.mul (.mul (.add (.mul (.add (.add .o .o) .o) (.l 9990)) (.neg .o)) (.add (.mul (.add (.add .o .o) .o) (.l 9990)) (.neg .o))) (.l 10170)) (by decide +kernel)) E H

/-- **the sector without electric flux loses at most 1/100 on all large boxes, at every coupling (open)** -/
def Ev3Cell : Prop := ∀ g : Q, ratO.le ratR.zero g → ∃ k0, ∀ k n, k0 ≤ k → sd n = 2 ^ k → Ev3 g (l 10100) n

theorem cells3 (κ : Q) (p : Nat) (hκ : Pos ratR ratO κ) (G : QGain hq κ p (l 9990)) (E : Ev3Cell) : OneCell := by
  refine TwistGrow.one_of hq (fun k _ => hq_big k) κ p (l 9990) hκ G (fun g hg => ?_)
  obtain ⟨k0, h⟩ := E g hg
  refine ⟨k0, fun k hk f => ?_⟩
  obtain ⟨n, e, b⟩ := hq_eq k
  have f' : HQ g (l 9990) n := by
    have f1 := f
    unfold Ql at f1
    rw [b] at f1
    exact f1
  exact ⟨k + 2, n, e, one_three g hg n (h (k + 2) n (Nat.le_trans hk (Nat.le_add_right k 2)) e) f'⟩

end LossThree

#print axioms LossThree.three_split
#print axioms LossThree.ta_pos
#print axioms LossThree.one_three
#print axioms LossThree.cells3

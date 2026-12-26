/-
  ym/LossSplit — T45, CL1-b3, step 4b, route 3, step 3-5b1g: the loss without flux, split into the ratio of one twist and the sector without electric flux.
  With the direction 0 as time, Z0 = A + B and Zq = A − B, where A and B collect the states without and with electric flux in the
  direction 3; so Z0 + Zq = 2 A.  The boxes are h = (T/2, L, L, L) and s = (T, L, L, L) with T = L.
    Ev ρ         the sector A alone: (Z0 + Zq)(h)² ≤ 2 ρ (Z0 + Zq)(s), that is A(h)² ≤ ρ A(s)
    HQ a         the ratio of one twist on the box h: Zq(h) ≥ a Z0(h)
    loss_split   **Ev ρ and HQ a give Z0(h)² ≤ c Z0(s) for every c with 4 ρ ≤ (1 + a)² c**
    one_split    with ρ = 101/100 and a = 999/1000 this is the condition One of ym/ClosedOne
    hq, cells    **the gain of the ratio of one twist on the boxes h, and Ev on all large boxes (EvCell), give OneCell**
  So QLink of ym/TwistGrow is replaced by EvCell, which no longer mentions B: it bounds the excited states of the sector without
  electric flux in the direction 3.  It is not weaker than a gap in that sector at the scale L, at every coupling.
  Status: EvCell and the gain are not proved here.  Lean 4 core only, no axioms.
-/
import ym.TwistGrow
import ym.CrossRat

namespace LossSplit

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.RatORing LimLe GSeq BoxDbl SideLim FluxSwap ClosedStep ClosedCyc ClosedOne StartSmall
open TwistBox (St)
open YMChain (Pos)
open TwistGrow (Ql QGain)

def hb (n : Nat) : St := (hd n, sd n, sd n, sd n)
def fb (n : Nat) : St := (sd n, sd n, sd n, sd n)

theorem hb_big (n : Nat) : Big (hb n) := ⟨hd_big n, sd_big n, sd_big n, sd_big n⟩
theorem fb_big (n : Nat) : Big (fb n) := ⟨sd_big n, sd_big n, sd_big n, sd_big n⟩

/-- twice the part without electric flux in the direction 3 -/
def ee (s : St) (g : Q) : Sq := fun m => ratR.add (PF s F0 (b2 g) m) (PF s Fq (b2 g) m)

theorem nb_ee (s : St) (hs : Big s) (g : Q) (hg : ratO.le ratR.zero g) : Nb (ee s g) := by
  have a := pf_nb s hs F0 (b2 g) (b2_nn g hg)
  have b := pf_nb s hs Fq (b2 g) (b2_nn g hg)
  exact ⟨bd_add _ _ a.bd b.bd, fun m => LimLe.add_nn _ _ (a.nn m) (b.nn m)⟩

def Ev (g ρ : Q) (n : Nat) : Prop := Le (sq (ee (hb n) g)) (cm (ratR.mul (ratR.add ratR.one ratR.one) ρ) (ee (fb n) g))
def HQ (g a : Q) (n : Nat) : Prop := Le (cm a (PF (hb n) F0 (b2 g))) (PF (hb n) Fq (b2 g))

/-- **the loss from the two parts** -/
theorem loss_split (g : Q) (hg : ratO.le ratR.zero g) (n : Nat) (ρ a c : Q) (hρ : ratO.le ratR.zero ρ) (ha : ratO.le ratR.zero a)
    (hc : ratO.le (ratR.mul (ratR.mul (ratR.add ratR.one ratR.one) ρ) (ratR.add ratR.one ratR.one)) (ratR.mul (ratR.mul (ratR.add ratR.one a) (ratR.add ratR.one a)) c))
    (E : Ev g ρ n) (H : HQ g a n) : Le (sq (PF (hb n) F0 (b2 g))) (cm c (PF (fb n) F0 (b2 g))) := by
  have z1 := pf_nb _ (hb_big n) F0 (b2 g) (b2_nn g hg)
  have z2 := pf_nb _ (fb_big n) F0 (b2 g) (b2_nn g hg)
  have p1 : Pos ratR ratO (ratR.add ratR.one a) := pos_add _ _ one_pos ha
  have x : Le (cm (ratR.add ratR.one a) (PF (hb n) F0 (b2 g))) (ee (hb n) g) := by
    refine le_cg _ _ _ _ (fun m => ?_) (fun m => rfl) (le_add _ _ _ _ (le_ref (PF (hb n) F0 (b2 g))) H)
    unfold cm
    lib_ring
  have y := sq_le _ _ (nb_cm _ p1.1 _ z1) (nb_ee _ (hb_big n) g hg) x
  have q : Le (ee (fb n) g) (cm (ratR.add ratR.one ratR.one) (PF (fb n) F0 (b2 g))) := by
    refine le_cg _ _ _ _ (fun m => rfl) (fun m => ?_) (le_add _ _ _ _ (le_ref (PF (fb n) F0 (b2 g))) (pq_le g hg (sd n, sd n, sd n) (n + n + 1)))
    show ratR.add (PF (fb n) F0 (b2 g) m) (PF (fb n) F0 (b2 g) m) = ratR.mul (ratR.add ratR.one ratR.one) (PF (fb n) F0 (b2 g) m)
    lib_ring
  have r0 : ratO.le ratR.zero (ratR.mul (ratR.add ratR.one ratR.one) ρ) := ratO.mul_nonneg _ _ LimLe.two_pos.1 hρ
  have w := le_tran _ _ _ (le_tran _ _ _ y E) (cm_le _ r0 _ _ q)
  have v := le_tran _ _ _ w (le_tran _ _ _ (le_eq _ _ (cm_cm _ _ _)) (cm_mono _ _ hc _ z2))
  refine cm_cancel (ratR.mul (ratR.add ratR.one a) (ratR.add ratR.one a)) ⟨SphPos.sq0 _, GainLoss.pos_ne _ _ p1 p1⟩ _ _ ?_
  exact le_cg _ _ _ _ (fun m => sq_cm _ _ m) (fun m => (cm_cm _ _ _ m).symm) v

theorem one_split (g : Q) (hg : ratO.le ratR.zero g) (n : Nat) (E : Ev g (l 10100) n) (H : HQ g (l 9990) n) : One g n :=
  loss_split g hg n (l 10100) (l 9990) (l 10170) (le_dec .z (.l 10100) (by decide +kernel)) (le_dec .z (.l 9990) (by decide +kernel))
    (le_dec (.mul (.mul (.add .o .o) (.l 10100)) (.add .o .o)) (.mul (.mul (.add .o (.l 9990)) (.add .o (.l 9990))) (.l 10170)) (by decide +kernel)) E H

/-! ## the boxes with sides a power of two -/

def hq (k : Nat) : St := (2 ^ (k + 1), 2 ^ (k + 2), 2 ^ (k + 2), 2 ^ (k + 2))

theorem hq_eq (k : Nat) : ∃ n, sd n = 2 ^ (k + 2) ∧ hq k = hb n := by
  obtain ⟨n, e⟩ := CrossRat.even_q (k + 1) (Nat.succ_le_succ (Nat.zero_le k))
  have e2 : 2 ^ (k + 2) = sd n := by
    show 2 ^ (k + 1) * 2 = sd n
    rw [e]
    show (n + n + 1 + 1) * 2 = (n + n + 1) + (n + n + 1) + 1 + 1
    lib_nat
  refine ⟨n, e2.symm, ?_⟩
  unfold hq hb
  rw [e2, e]

theorem hq_big (k : Nat) : Big (hq k) := by
  obtain ⟨n, _, e⟩ := hq_eq k
  rw [e]
  exact hb_big n

/-- **the sector without electric flux loses at most 1/100 on all large boxes, at every coupling (open)** -/
def EvCell : Prop := ∀ g : Q, ratO.le ratR.zero g → ∃ k0, ∀ k n, k0 ≤ k → sd n = 2 ^ k → Ev g (l 10100) n

/-- **the gain of the ratio of one twist and the cell of the even sector** -/
theorem cells (κ : Q) (p : Nat) (hκ : Pos ratR ratO κ) (G : QGain hq κ p (l 9990)) (E : EvCell) : OneCell := by
  refine TwistGrow.one_of hq (fun k _ => hq_big k) κ p (l 9990) hκ G (fun g hg => ?_)
  obtain ⟨k0, h⟩ := E g hg
  refine ⟨k0, fun k hk f => ?_⟩
  obtain ⟨n, e, b⟩ := hq_eq k
  have f' : HQ g (l 9990) n := by
    have f1 := f
    unfold Ql at f1
    rw [b] at f1
    exact f1
  exact ⟨k + 2, n, e, one_split g hg n (h (k + 2) n (Nat.le_trans hk (Nat.le_add_right k 2)) e) f'⟩

end LossSplit

#print axioms LossSplit.loss_split
#print axioms LossSplit.one_split
#print axioms LossSplit.hq_eq
#print axioms LossSplit.cells

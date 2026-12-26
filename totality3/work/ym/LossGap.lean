/-
  ym/LossGap — T45, CL1-b3, step 4b, route 3, step 3-5b1g: the gain of the ratio of one twist as a comparison of two losses.
  When one side of a box is doubled, s to s', the loss of a partition function is u = Z(s)² / Z(s').  For Q = Zq/Z0 this gives the
  identity Q(s') = Q(s)² u0 / uq, u0 the loss without flux and uq the loss with the flux.
    Lo, Up       the loss is at least v, at most w, written without division, in the limit of the order of truncation
    side_gain    **Q(s) ≥ c, u0 ≥ v, uq ≤ w and w c' ≤ c² v give Q(s') ≥ c'**, for any two boxes with sides at least 2
    StL          one such step from c to c' with some bounds v and w
    FourGap      along a sequence of boxes that doubles one side at a time: if the ratio is at least c, then from some lower bound c0
                 of the same ratio four steps lead to c + κ c^p.  The bound c0 is chosen freely, because a step squares the error
                 of the bound: asked from every bound c the condition would be false for small c
    gain_of      **FourGap gives the gain QGain of ym/TwistGrow for every fourth box**
  Meaning: at a small ratio c a step gains only if the loss without flux is more than 1/c times the loss with the flux.  Single
  steps may lose; only the four steps together have to gain.
  Status: FourGap is not proved here.  Lean 4 core only, no axioms.
-/
import ym.TwistGrow

namespace LossGap

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.RatORing LimLe GSeq BoxDbl SideLim FluxSwap ClosedStep ClosedCyc ClosedOne StartSmall
open TwistBox (St)
open YMChain (Pos)
open LinkIntegral (pwR)
open TwistGrow (Ql QGain)

/-- the loss of the partition function with the flux F from s to s' is at least v -/
def Lo (s s' : St) (F : List (Nat × Nat)) (g v : Q) : Prop := Le (cm v (PF s' F (b2 g))) (sq (PF s F (b2 g)))
/-- it is at most w -/
def Up (s s' : St) (F : List (Nat × Nat)) (g w : Q) : Prop := Le (sq (PF s F (b2 g))) (cm w (PF s' F (b2 g)))

/-- **one step from the two losses** -/
theorem side_gain (s s' : St) (hs : Big s) (hs' : Big s') (g : Q) (hg : ratO.le ratR.zero g) (c c' v w : Q) (hc : ratO.le ratR.zero c) (hw : Pos ratR ratO w)
    (h : ratO.le (ratR.mul w c') (ratR.mul (ratR.mul c c) v)) (q : Le (cm c (PF s F0 (b2 g))) (PF s Fq (b2 g))) (l : Lo s s' F0 g v) (u : Up s s' Fq g w) :
    Le (cm c' (PF s' F0 (b2 g))) (PF s' Fq (b2 g)) := by
  have z := pf_nb s hs F0 (b2 g) (b2_nn g hg)
  have y := pf_nb s hs Fq (b2 g) (b2_nn g hg)
  have z' := pf_nb s' hs' F0 (b2 g) (b2_nn g hg)
  have a := sq_le _ _ (nb_cm c hc _ z) y q
  have b := cm_le (ratR.mul c c) (SphPos.sq0 c) _ _ l
  have b1 := le_cg _ _ _ _ (fun m => cm_cm _ _ _ m) (fun m => (sq_cm c _ m).symm) b
  have d := le_tran _ _ _ (cm_mono _ _ h _ z') (le_tran _ _ _ b1 (le_tran _ _ _ a u))
  exact cm_cancel w hw _ _ (le_cg _ _ _ _ (fun m => (cm_cm _ _ _ m).symm) (fun _ => rfl) d)

/-- a step from c to c' -/
def StL (s s' : St) (g c c' : Q) : Prop := ∃ v w, Pos ratR ratO w ∧ ratO.le (ratR.mul w c') (ratR.mul (ratR.mul c c) v) ∧ Lo s s' F0 g v ∧ Up s s' Fq g w

theorem st_use (s s' : St) (hs : Big s) (hs' : Big s') (g : Q) (hg : ratO.le ratR.zero g) (c c' : Q) (hc : ratO.le ratR.zero c) (h : StL s s' g c c')
    (q : Le (cm c (PF s F0 (b2 g))) (PF s Fq (b2 g))) : Le (cm c' (PF s' F0 (b2 g))) (PF s' Fq (b2 g)) := by
  obtain ⟨v, w, hw, e, l, u⟩ := h
  exact side_gain s s' hs hs' g hg c c' v w hc hw e q l u

section
variable (B : Nat → St) (hB : ∀ k, 1 ≤ k → Big (B k))

/-- **four doublings of one side raise the ratio from c to c + κ c^p (open for the boxes used here)** -/
def FourGap (κ : Q) (p : Nat) (r : Q) : Prop := ∀ g : Q, ratO.le ratR.zero g → ∃ k0, ∀ k, k0 ≤ k → ∀ c : Q, ratO.le ratR.zero c → ratO.le c r →
  Ql B g (4 * k) c → ∃ c0 c1 c2 c3, ratO.le ratR.zero c0 ∧ Ql B g (4 * k) c0 ∧ ratO.le ratR.zero c1 ∧ ratO.le ratR.zero c2 ∧ ratO.le ratR.zero c3 ∧
    StL (B (4 * k)) (B (4 * k + 1)) g c0 c1 ∧ StL (B (4 * k + 1)) (B (4 * k + 2)) g c1 c2 ∧ StL (B (4 * k + 2)) (B (4 * k + 3)) g c2 c3 ∧
    StL (B (4 * k + 3)) (B (4 * k + 4)) g c3 (ratR.add c (ratR.mul κ (pwR ratR c p)))

include hB in
/-- **the gain of the ratio of one twist** -/
theorem gain_of (κ : Q) (p : Nat) (r : Q) (h : FourGap B κ p r) : QGain (fun k => B (4 * k)) κ p r := fun g hg => by
  obtain ⟨k0, f⟩ := h g hg
  refine ⟨k0 + 1, fun k hk c hc cr q => ?_⟩
  obtain ⟨c0, c1, c2, c3, n0, q0, n1, n2, n3, s1, s2, s3, s4⟩ := f k (Nat.le_trans (Nat.le_succ k0) hk) c hc cr q
  have h1 : 1 ≤ k := Nat.le_trans (Nat.succ_le_succ (Nat.zero_le k0)) hk
  have h4 : 1 ≤ 4 * k := Nat.le_trans h1 (Nat.le_trans (Nat.le_add_left k (3 * k)) (Nat.le_of_eq (by lib_nat)))
  have b := fun j => hB (4 * k + j) (Nat.le_trans h4 (Nat.le_add_right _ j))
  have q1 := st_use _ _ (b 0) (b 1) g hg c0 c1 n0 s1 q0
  have q2 := st_use _ _ (b 1) (b 2) g hg c1 c2 n1 s2 q1
  have q3 := st_use _ _ (b 2) (b 3) g hg c2 c3 n2 s3 q2
  exact st_use _ _ (b 3) (b 4) g hg c3 _ n3 s4 q3

end

end LossGap

#print axioms LossGap.side_gain
#print axioms LossGap.st_use
#print axioms LossGap.gain_of

/-
  ns/Grow3Of.lean — T37 goal G795cnB2-S4 (the one-step growth EnstGrow3 from two cells): if every good state of
  enstrophy at most c' nu^2 has 2T <= nu P (StretchHalf c', proved for 540 c' <= 1 in ns/TriadSqP), and the midpoint
  of an approximate CN step from a state of enstrophy at most c nu^2 has enstrophy at most c' nu^2 (MidSmall c c',
  the open branch-exclusion cell), then one step grows h nu E by at most h^4 (EnstGrow3 c of ns/B2Small3), by
  ns/EnstStep3.step3 at the midpoint.
    good_mid     the midpoint of two good states is good
    MidSmall     the open cell
    grow3_of     StretchHalf c' and MidSmall c c' give EnstGrow3 c
  Lean 4 core plus ns/B2Small3, ns/MidGood. Proofs by hand.
-/
import ns.B2Small3
import ns.MidGood
import ns.EnstStep3

namespace Grow3Of
open LibRat LibRing GalerkinQ GalerkinCN FlatV Open.NS

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

/-- **The midpoint of two good states is good.** -/
theorem good_mid (R : Nat) (a b : K3 → V) (ga : GoodState R a) (gb : GoodState R b) : GoodState R (mid a b) :=
  ⟨fun k h => by
    show vsc halfQ (vadd (a k) (b k)) = vz
    rw [ga.1 k h, gb.1 k h]
    show (⟨csc halfQ (cadd cz cz), csc halfQ (cadd cz cz), csc halfQ (cadd cz cz)⟩ : V) = ⟨cz, cz, cz⟩
    rw [MidGood.cz_mid],
   fun k => MidGood.mid_real R a b ga gb k, fun k _ => MidGood.mid_div R a b ga gb k⟩

/-- The open cell: the midpoint of an approximate CN step from a small state is small. -/
def MidSmall (c c' : Q) : Prop :=
  ∀ ν : Q, 0 < ν.num → ∃ N1 : Nat, ∀ (Nn R : Nat), N1 ≤ Nn → 0 < Nn → ∀ a b : K3 → V,
    GoodState R a → GoodState R b →
    CNStepE R ν (invQ (qI (Int.ofNat Nn))) (pow4 (invQ (qI (Int.ofNat Nn)))) a b →
    leQ (enstrophy R a) (mulQ c (mulQ ν ν)) → leQ (enstrophy R (mid a b)) (mulQ c' (mulQ ν ν))

/-- **StretchHalf c' and MidSmall c c' give EnstGrow3 c.** -/
theorem grow3_of (c c' : Q) (hs : EnstStep3.StretchHalf c') (hm : MidSmall c c') : B2Small3.EnstGrow3 c := by
  intro ν hν
  obtain ⟨N1, hN1⟩ := hm ν hν
  refine ⟨N1, fun Nn R hle hN a b ga gb hst hE => ?_⟩
  have hmid := hN1 Nn R hle hN a b ga gb hst hE
  have hT := hs R ν (mid a b) hν (good_mid R a b ga gb) hmid
  have hr0 := QLe.nn_sub_of_le hst.2
  rw [FlatV.qsum_lsum] at hr0
  have st := EnstStep3.step3 R ν (invQ (qI (Int.ofNat Nn))) (pow4 (invQ (qI (Int.ofNat Nn))))
    (CNRunE.nn_of_pos ν hν) (Enst2DUnif.nn_h Nn) a b hT hr0
  apply QLe.le_of_nn_sub
  unfold enstrophy
  rw [FlatV.qsum_lsum, FlatV.qsum_lsum]
  show ratPos.nn (A (A (M (M (invQ (qI (Int.ofNat Nn))) ν) (lsumK (fun k => M (k2 k) (vnorm2 (a k))) (box R)))
      (pow4 (invQ (qI (Int.ofNat Nn)))))
    (N (M (M (invQ (qI (Int.ofNat Nn))) ν) (lsumK (fun k => M (k2 k) (vnorm2 (b k))) (box R)))))
  exact st

end Grow3Of

#print axioms Grow3Of.good_mid
#print axioms Grow3Of.MidSmall
#print axioms Grow3Of.grow3_of

/-
  bsd/Tor108717.lean — T39 (goal G289f-4h-5g, first piece): the torsion data StepN.TorData, the relations
  PtClsN2.TorRel and the hypotheses Rank3FinalN.Hyp for E_n, n = 108717, ps = [2, 3, 7, 31, 167] (as bsd/TorGen,
  bsd/TorGen2 for n = 42486), all by rfl.
    td108717, tr108717, h0n_108717, hn0_108717, hm0_108717, H108717
  Lean 4 core plus bsd/TorGen, bsd/Rank3FinalN, bsd/QModelZ.
-/
import bsd.TorGen
import bsd.Rank3FinalN
import bsd.QModelZ

namespace Tor108717
open DetChain LibRing LibRat LibInt QModel QCls B5S SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN QModelZ TorGen

def n108717 : Q := nz 108717
def tK : List Bool := [false, true, true, true, true]
def fK : List Bool := [true, true, true, true, true]
def P108717 : List Nat := [2, 3, 7, 31, 167]

theorem negQ_n : negQ n108717 = normQ (-108717) 1 one_pos' := negQ_nz 108717

theorem e0n : sub ratR zeroQ n108717 = castQ (clsL true P108717 tK * (1 * 1)) := cvalI 0 108717 _ rfl
theorem e0m : sub ratR zeroQ (negQ n108717) = castQ (clsL false P108717 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 0 (-108717) _ rfl
theorem en0 : sub ratR n108717 zeroQ = castQ (clsL false P108717 tK * (1 * 1)) := cvalI 108717 0 _ rfl
theorem enm : sub ratR n108717 (negQ n108717) = castQ (clsL false P108717 fK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 108717 (-108717) _ rfl
theorem em0 : sub ratR (negQ n108717) zeroQ = castQ (clsL true P108717 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-108717) 0 _ rfl
theorem emn : sub ratR (negQ n108717) n108717 = castQ (clsL true P108717 fK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-108717) 108717 _ rfl

/-- **The torsion data of E_108717.** -/
def td108717 : TorData n108717 P108717 where
  k0n := true
  b0n := tK
  m0n := 1
  k0m := false
  b0m := tK
  m0m := 1
  kn0 := false
  bn0 := tK
  mn0 := 1
  knm := false
  bnm := fK
  mnm := 1
  km0 := true
  bm0 := tK
  mm0 := 1
  kmn := true
  bmn := fK
  mmn := 1
  l0n := rfl
  l0m := rfl
  ln0 := rfl
  lnm := rfl
  lm0 := rfl
  lmn := rfl
  h0n := TransStep2.one_ne
  h0m := TransStep2.one_ne
  hn0 := TransStep2.one_ne
  hnm := TransStep2.one_ne
  hm0 := TransStep2.one_ne
  hmn := TransStep2.one_ne
  e0n := e0n
  e0m := e0m
  en0 := en0
  enm := enm
  em0 := em0
  emn := emn

theorem chk_108717 : chkL P108717 = true := rfl
theorem pos_108717 : posL P108717 = true := rfl

theorem tK_ne' (b : List Bool) (h : tK = b) (h' : b = zL P108717) : False :=
  Bool.noConfusion (congrArg (fun l => l.tail.headD false) (h.trans h'))

theorem h0n_108717 : ∀ T : Q, sub ratR zeroQ n108717 ≠ ratR.mul T T :=
  nonsq_of P108717 chk_108717 pos_108717 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ e0n

theorem hn0_108717 : ∀ T : Q, sub ratR n108717 zeroQ ≠ ratR.mul T T :=
  nonsq_of P108717 chk_108717 pos_108717 false tK rfl 1 TransStep2.one_ne (fun _ h => tK_ne' tK rfl h) _ en0

theorem hm0_108717 : ∀ T : Q, sub ratR (negQ n108717) zeroQ ≠ ratR.mul T T :=
  nonsq_of P108717 chk_108717 pos_108717 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ em0

theorem tr108717 : TorRel n108717 P108717 td108717 where
  r01a := rfl
  r01b := rfl
  r02a := rfl
  r02b := rfl
  r12a := rfl
  r12b := rfl

theorem n_ne : n108717 ≠ zeroQ :=
  normQ_ne_zero one_pos' (fun h => Nat.noConfusion (Int.ofNat.inj h))

theorem H108717 : Hyp n108717 P108717 td108717 :=
  ⟨chk_108717, pos_108717, tr108717, n_ne, h0n_108717, hn0_108717, hm0_108717⟩

end Tor108717

#print axioms Tor108717.negQ_n
#print axioms Tor108717.e0n
#print axioms Tor108717.e0m
#print axioms Tor108717.en0
#print axioms Tor108717.enm
#print axioms Tor108717.em0
#print axioms Tor108717.emn
#print axioms Tor108717.chk_108717
#print axioms Tor108717.pos_108717
#print axioms Tor108717.tK_ne'
#print axioms Tor108717.h0n_108717
#print axioms Tor108717.hn0_108717
#print axioms Tor108717.hm0_108717
#print axioms Tor108717.tr108717
#print axioms Tor108717.n_ne
#print axioms Tor108717.H108717

/-
  bsd/Tor115702.lean — T39 (goal G289f-4h-5g, first piece): the torsion data StepN.TorData, the relations
  PtClsN2.TorRel and the hypotheses Rank3FinalN.Hyp for E_n, n = 115702, ps = [2, 17, 41, 83] (as bsd/TorGen,
  bsd/TorGen2 for n = 42486), all by rfl.
    td115702, tr115702, h0n_115702, hn0_115702, hm0_115702, H115702
  Lean 4 core plus bsd/TorGen, bsd/Rank3FinalN, bsd/QModelZ.
-/
import bsd.TorGen
import bsd.Rank3FinalN
import bsd.QModelZ

namespace Tor115702
open DetChain LibRing LibRat LibInt QModel QCls B5S SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN QModelZ TorGen

def n115702 : Q := nz 115702
def tK : List Bool := [true, true, true, true]
def fK : List Bool := [false, true, true, true]
def P115702 : List Nat := [2, 17, 41, 83]

theorem negQ_n : negQ n115702 = normQ (-115702) 1 one_pos' := negQ_nz 115702

theorem e0n : sub ratR zeroQ n115702 = castQ (clsL true P115702 tK * (1 * 1)) := cvalI 0 115702 _ rfl
theorem e0m : sub ratR zeroQ (negQ n115702) = castQ (clsL false P115702 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 0 (-115702) _ rfl
theorem en0 : sub ratR n115702 zeroQ = castQ (clsL false P115702 tK * (1 * 1)) := cvalI 115702 0 _ rfl
theorem enm : sub ratR n115702 (negQ n115702) = castQ (clsL false P115702 fK * (2 * 2)) := by
  rw [negQ_n]; exact cvalI 115702 (-115702) _ rfl
theorem em0 : sub ratR (negQ n115702) zeroQ = castQ (clsL true P115702 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-115702) 0 _ rfl
theorem emn : sub ratR (negQ n115702) n115702 = castQ (clsL true P115702 fK * (2 * 2)) := by
  rw [negQ_n]; exact cvalI (-115702) 115702 _ rfl

/-- **The torsion data of E_115702.** -/
def td115702 : TorData n115702 P115702 where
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
  mnm := 2
  km0 := true
  bm0 := tK
  mm0 := 1
  kmn := true
  bmn := fK
  mmn := 2
  l0n := rfl
  l0m := rfl
  ln0 := rfl
  lnm := rfl
  lm0 := rfl
  lmn := rfl
  h0n := TransStep2.one_ne
  h0m := TransStep2.one_ne
  hn0 := TransStep2.one_ne
  hnm := two_ne'
  hm0 := TransStep2.one_ne
  hmn := two_ne'
  e0n := e0n
  e0m := e0m
  en0 := en0
  enm := enm
  em0 := em0
  emn := emn

theorem chk_115702 : chkL P115702 = true := rfl
theorem pos_115702 : posL P115702 = true := rfl

theorem tK_ne' (b : List Bool) (h : tK = b) (h' : b = zL P115702) : False :=
  Bool.noConfusion (congrArg (fun l => l.headD false) (h.trans h'))

theorem h0n_115702 : ∀ T : Q, sub ratR zeroQ n115702 ≠ ratR.mul T T :=
  nonsq_of P115702 chk_115702 pos_115702 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ e0n

theorem hn0_115702 : ∀ T : Q, sub ratR n115702 zeroQ ≠ ratR.mul T T :=
  nonsq_of P115702 chk_115702 pos_115702 false tK rfl 1 TransStep2.one_ne (fun _ h => tK_ne' tK rfl h) _ en0

theorem hm0_115702 : ∀ T : Q, sub ratR (negQ n115702) zeroQ ≠ ratR.mul T T :=
  nonsq_of P115702 chk_115702 pos_115702 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ em0

theorem tr115702 : TorRel n115702 P115702 td115702 where
  r01a := rfl
  r01b := rfl
  r02a := rfl
  r02b := rfl
  r12a := rfl
  r12b := rfl

theorem n_ne : n115702 ≠ zeroQ :=
  normQ_ne_zero one_pos' (fun h => Nat.noConfusion (Int.ofNat.inj h))

theorem H115702 : Hyp n115702 P115702 td115702 :=
  ⟨chk_115702, pos_115702, tr115702, n_ne, h0n_115702, hn0_115702, hm0_115702⟩

end Tor115702

#print axioms Tor115702.negQ_n
#print axioms Tor115702.e0n
#print axioms Tor115702.e0m
#print axioms Tor115702.en0
#print axioms Tor115702.enm
#print axioms Tor115702.em0
#print axioms Tor115702.emn
#print axioms Tor115702.chk_115702
#print axioms Tor115702.pos_115702
#print axioms Tor115702.tK_ne'
#print axioms Tor115702.h0n_115702
#print axioms Tor115702.hn0_115702
#print axioms Tor115702.hm0_115702
#print axioms Tor115702.tr115702
#print axioms Tor115702.n_ne
#print axioms Tor115702.H115702

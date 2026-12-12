/-
  bsd/Tor115102.lean — T39 (goal G289f-4h-5g, first piece): the torsion data StepN.TorData, the relations
  PtClsN2.TorRel and the hypotheses Rank3FinalN.Hyp for E_n, n = 115102, ps = [2, 13, 19, 233] (as bsd/TorGen,
  bsd/TorGen2 for n = 42486), all by rfl.
    td115102, tr115102, h0n_115102, hn0_115102, hm0_115102, H115102
  Lean 4 core plus bsd/TorGen, bsd/Rank3FinalN, bsd/QModelZ.
-/
import bsd.TorGen
import bsd.Rank3FinalN
import bsd.QModelZ

namespace Tor115102
open DetChain LibRing LibRat LibInt QModel QCls B5S SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN QModelZ TorGen

def n115102 : Q := nz 115102
def tK : List Bool := [true, true, true, true]
def fK : List Bool := [false, true, true, true]
def P115102 : List Nat := [2, 13, 19, 233]

theorem negQ_n : negQ n115102 = normQ (-115102) 1 one_pos' := negQ_nz 115102

theorem e0n : sub ratR zeroQ n115102 = castQ (clsL true P115102 tK * (1 * 1)) := cvalI 0 115102 _ rfl
theorem e0m : sub ratR zeroQ (negQ n115102) = castQ (clsL false P115102 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 0 (-115102) _ rfl
theorem en0 : sub ratR n115102 zeroQ = castQ (clsL false P115102 tK * (1 * 1)) := cvalI 115102 0 _ rfl
theorem enm : sub ratR n115102 (negQ n115102) = castQ (clsL false P115102 fK * (2 * 2)) := by
  rw [negQ_n]; exact cvalI 115102 (-115102) _ rfl
theorem em0 : sub ratR (negQ n115102) zeroQ = castQ (clsL true P115102 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-115102) 0 _ rfl
theorem emn : sub ratR (negQ n115102) n115102 = castQ (clsL true P115102 fK * (2 * 2)) := by
  rw [negQ_n]; exact cvalI (-115102) 115102 _ rfl

/-- **The torsion data of E_115102.** -/
def td115102 : TorData n115102 P115102 where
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

theorem chk_115102 : chkL P115102 = true := rfl
theorem pos_115102 : posL P115102 = true := rfl

theorem tK_ne' (b : List Bool) (h : tK = b) (h' : b = zL P115102) : False :=
  Bool.noConfusion (congrArg (fun l => l.headD false) (h.trans h'))

theorem h0n_115102 : ∀ T : Q, sub ratR zeroQ n115102 ≠ ratR.mul T T :=
  nonsq_of P115102 chk_115102 pos_115102 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ e0n

theorem hn0_115102 : ∀ T : Q, sub ratR n115102 zeroQ ≠ ratR.mul T T :=
  nonsq_of P115102 chk_115102 pos_115102 false tK rfl 1 TransStep2.one_ne (fun _ h => tK_ne' tK rfl h) _ en0

theorem hm0_115102 : ∀ T : Q, sub ratR (negQ n115102) zeroQ ≠ ratR.mul T T :=
  nonsq_of P115102 chk_115102 pos_115102 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ em0

theorem tr115102 : TorRel n115102 P115102 td115102 where
  r01a := rfl
  r01b := rfl
  r02a := rfl
  r02b := rfl
  r12a := rfl
  r12b := rfl

theorem n_ne : n115102 ≠ zeroQ :=
  normQ_ne_zero one_pos' (fun h => Nat.noConfusion (Int.ofNat.inj h))

theorem H115102 : Hyp n115102 P115102 td115102 :=
  ⟨chk_115102, pos_115102, tr115102, n_ne, h0n_115102, hn0_115102, hm0_115102⟩

end Tor115102

#print axioms Tor115102.negQ_n
#print axioms Tor115102.e0n
#print axioms Tor115102.e0m
#print axioms Tor115102.en0
#print axioms Tor115102.enm
#print axioms Tor115102.em0
#print axioms Tor115102.emn
#print axioms Tor115102.chk_115102
#print axioms Tor115102.pos_115102
#print axioms Tor115102.tK_ne'
#print axioms Tor115102.h0n_115102
#print axioms Tor115102.hn0_115102
#print axioms Tor115102.hm0_115102
#print axioms Tor115102.tr115102
#print axioms Tor115102.n_ne
#print axioms Tor115102.H115102

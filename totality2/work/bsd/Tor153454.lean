/-
  bsd/Tor153454.lean — T39 (goal G289f-4h-5g, first piece): the torsion data StepN.TorData, the relations
  PtClsN2.TorRel and the hypotheses Rank3FinalN.Hyp for E_n, n = 153454, ps = [2, 7, 97, 113] (as bsd/TorGen,
  bsd/TorGen2 for n = 42486), all by rfl.
    td153454, tr153454, h0n_153454, hn0_153454, hm0_153454, H153454
  Lean 4 core plus bsd/TorGen, bsd/Rank3FinalN, bsd/QModelZ.
-/
import bsd.TorGen
import bsd.Rank3FinalN
import bsd.QModelZ

namespace Tor153454
open DetChain LibRing LibRat LibInt QModel QCls B5S SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN QModelZ TorGen

def n153454 : Q := nz 153454
def tK : List Bool := [true, true, true, true]
def fK : List Bool := [false, true, true, true]
def P153454 : List Nat := [2, 7, 97, 113]

theorem negQ_n : negQ n153454 = normQ (-153454) 1 one_pos' := negQ_nz 153454

theorem e0n : sub ratR zeroQ n153454 = castQ (clsL true P153454 tK * (1 * 1)) := cvalI 0 153454 _ rfl
theorem e0m : sub ratR zeroQ (negQ n153454) = castQ (clsL false P153454 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 0 (-153454) _ rfl
theorem en0 : sub ratR n153454 zeroQ = castQ (clsL false P153454 tK * (1 * 1)) := cvalI 153454 0 _ rfl
theorem enm : sub ratR n153454 (negQ n153454) = castQ (clsL false P153454 fK * (2 * 2)) := by
  rw [negQ_n]; exact cvalI 153454 (-153454) _ rfl
theorem em0 : sub ratR (negQ n153454) zeroQ = castQ (clsL true P153454 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-153454) 0 _ rfl
theorem emn : sub ratR (negQ n153454) n153454 = castQ (clsL true P153454 fK * (2 * 2)) := by
  rw [negQ_n]; exact cvalI (-153454) 153454 _ rfl

/-- **The torsion data of E_153454.** -/
def td153454 : TorData n153454 P153454 where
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

theorem chk_153454 : chkL P153454 = true := rfl
theorem pos_153454 : posL P153454 = true := rfl

theorem tK_ne' (b : List Bool) (h : tK = b) (h' : b = zL P153454) : False :=
  Bool.noConfusion (congrArg (fun l => l.headD false) (h.trans h'))

theorem h0n_153454 : ∀ T : Q, sub ratR zeroQ n153454 ≠ ratR.mul T T :=
  nonsq_of P153454 chk_153454 pos_153454 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ e0n

theorem hn0_153454 : ∀ T : Q, sub ratR n153454 zeroQ ≠ ratR.mul T T :=
  nonsq_of P153454 chk_153454 pos_153454 false tK rfl 1 TransStep2.one_ne (fun _ h => tK_ne' tK rfl h) _ en0

theorem hm0_153454 : ∀ T : Q, sub ratR (negQ n153454) zeroQ ≠ ratR.mul T T :=
  nonsq_of P153454 chk_153454 pos_153454 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ em0

theorem tr153454 : TorRel n153454 P153454 td153454 where
  r01a := rfl
  r01b := rfl
  r02a := rfl
  r02b := rfl
  r12a := rfl
  r12b := rfl

theorem n_ne : n153454 ≠ zeroQ :=
  normQ_ne_zero one_pos' (fun h => Nat.noConfusion (Int.ofNat.inj h))

theorem H153454 : Hyp n153454 P153454 td153454 :=
  ⟨chk_153454, pos_153454, tr153454, n_ne, h0n_153454, hn0_153454, hm0_153454⟩

end Tor153454

#print axioms Tor153454.negQ_n
#print axioms Tor153454.e0n
#print axioms Tor153454.e0m
#print axioms Tor153454.en0
#print axioms Tor153454.enm
#print axioms Tor153454.em0
#print axioms Tor153454.emn
#print axioms Tor153454.chk_153454
#print axioms Tor153454.pos_153454
#print axioms Tor153454.tK_ne'
#print axioms Tor153454.h0n_153454
#print axioms Tor153454.hn0_153454
#print axioms Tor153454.hm0_153454
#print axioms Tor153454.tr153454
#print axioms Tor153454.n_ne
#print axioms Tor153454.H153454

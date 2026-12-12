/-
  bsd/Tor153439.lean — T39 (goal G289f-4h-5g, first piece): the torsion data StepN.TorData, the relations
  PtClsN2.TorRel and the hypotheses Rank3FinalN.Hyp for E_n, n = 153439, ps = [2, 11, 13, 29, 37] (as bsd/TorGen,
  bsd/TorGen2 for n = 42486), all by rfl.
    td153439, tr153439, h0n_153439, hn0_153439, hm0_153439, H153439
  Lean 4 core plus bsd/TorGen, bsd/Rank3FinalN, bsd/QModelZ.
-/
import bsd.TorGen
import bsd.Rank3FinalN
import bsd.QModelZ

namespace Tor153439
open DetChain LibRing LibRat LibInt QModel QCls B5S SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN QModelZ TorGen

def n153439 : Q := nz 153439
def tK : List Bool := [false, true, true, true, true]
def fK : List Bool := [true, true, true, true, true]
def P153439 : List Nat := [2, 11, 13, 29, 37]

theorem negQ_n : negQ n153439 = normQ (-153439) 1 one_pos' := negQ_nz 153439

theorem e0n : sub ratR zeroQ n153439 = castQ (clsL true P153439 tK * (1 * 1)) := cvalI 0 153439 _ rfl
theorem e0m : sub ratR zeroQ (negQ n153439) = castQ (clsL false P153439 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 0 (-153439) _ rfl
theorem en0 : sub ratR n153439 zeroQ = castQ (clsL false P153439 tK * (1 * 1)) := cvalI 153439 0 _ rfl
theorem enm : sub ratR n153439 (negQ n153439) = castQ (clsL false P153439 fK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 153439 (-153439) _ rfl
theorem em0 : sub ratR (negQ n153439) zeroQ = castQ (clsL true P153439 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-153439) 0 _ rfl
theorem emn : sub ratR (negQ n153439) n153439 = castQ (clsL true P153439 fK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-153439) 153439 _ rfl

/-- **The torsion data of E_153439.** -/
def td153439 : TorData n153439 P153439 where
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

theorem chk_153439 : chkL P153439 = true := rfl
theorem pos_153439 : posL P153439 = true := rfl

theorem tK_ne' (b : List Bool) (h : tK = b) (h' : b = zL P153439) : False :=
  Bool.noConfusion (congrArg (fun l => l.tail.headD false) (h.trans h'))

theorem h0n_153439 : ∀ T : Q, sub ratR zeroQ n153439 ≠ ratR.mul T T :=
  nonsq_of P153439 chk_153439 pos_153439 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ e0n

theorem hn0_153439 : ∀ T : Q, sub ratR n153439 zeroQ ≠ ratR.mul T T :=
  nonsq_of P153439 chk_153439 pos_153439 false tK rfl 1 TransStep2.one_ne (fun _ h => tK_ne' tK rfl h) _ en0

theorem hm0_153439 : ∀ T : Q, sub ratR (negQ n153439) zeroQ ≠ ratR.mul T T :=
  nonsq_of P153439 chk_153439 pos_153439 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ em0

theorem tr153439 : TorRel n153439 P153439 td153439 where
  r01a := rfl
  r01b := rfl
  r02a := rfl
  r02b := rfl
  r12a := rfl
  r12b := rfl

theorem n_ne : n153439 ≠ zeroQ :=
  normQ_ne_zero one_pos' (fun h => Nat.noConfusion (Int.ofNat.inj h))

theorem H153439 : Hyp n153439 P153439 td153439 :=
  ⟨chk_153439, pos_153439, tr153439, n_ne, h0n_153439, hn0_153439, hm0_153439⟩

end Tor153439

#print axioms Tor153439.negQ_n
#print axioms Tor153439.e0n
#print axioms Tor153439.e0m
#print axioms Tor153439.en0
#print axioms Tor153439.enm
#print axioms Tor153439.em0
#print axioms Tor153439.emn
#print axioms Tor153439.chk_153439
#print axioms Tor153439.pos_153439
#print axioms Tor153439.tK_ne'
#print axioms Tor153439.h0n_153439
#print axioms Tor153439.hn0_153439
#print axioms Tor153439.hm0_153439
#print axioms Tor153439.tr153439
#print axioms Tor153439.n_ne
#print axioms Tor153439.H153439

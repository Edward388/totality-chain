/-
  bsd/Tor119255.lean — T39 (goal G289f-4h-5g, first piece): the torsion data StepN.TorData, the relations
  PtClsN2.TorRel and the hypotheses Rank3FinalN.Hyp for E_n, n = 119255, ps = [2, 5, 17, 23, 61] (as bsd/TorGen,
  bsd/TorGen2 for n = 42486), all by rfl.
    td119255, tr119255, h0n_119255, hn0_119255, hm0_119255, H119255
  Lean 4 core plus bsd/TorGen, bsd/Rank3FinalN, bsd/QModelZ.
-/
import bsd.TorGen
import bsd.Rank3FinalN
import bsd.QModelZ

namespace Tor119255
open DetChain LibRing LibRat LibInt QModel QCls B5S SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN QModelZ TorGen

def n119255 : Q := nz 119255
def tK : List Bool := [false, true, true, true, true]
def fK : List Bool := [true, true, true, true, true]
def P119255 : List Nat := [2, 5, 17, 23, 61]

theorem negQ_n : negQ n119255 = normQ (-119255) 1 one_pos' := negQ_nz 119255

theorem e0n : sub ratR zeroQ n119255 = castQ (clsL true P119255 tK * (1 * 1)) := cvalI 0 119255 _ rfl
theorem e0m : sub ratR zeroQ (negQ n119255) = castQ (clsL false P119255 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 0 (-119255) _ rfl
theorem en0 : sub ratR n119255 zeroQ = castQ (clsL false P119255 tK * (1 * 1)) := cvalI 119255 0 _ rfl
theorem enm : sub ratR n119255 (negQ n119255) = castQ (clsL false P119255 fK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 119255 (-119255) _ rfl
theorem em0 : sub ratR (negQ n119255) zeroQ = castQ (clsL true P119255 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-119255) 0 _ rfl
theorem emn : sub ratR (negQ n119255) n119255 = castQ (clsL true P119255 fK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-119255) 119255 _ rfl

/-- **The torsion data of E_119255.** -/
def td119255 : TorData n119255 P119255 where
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

theorem chk_119255 : chkL P119255 = true := rfl
theorem pos_119255 : posL P119255 = true := rfl

theorem tK_ne' (b : List Bool) (h : tK = b) (h' : b = zL P119255) : False :=
  Bool.noConfusion (congrArg (fun l => l.tail.headD false) (h.trans h'))

theorem h0n_119255 : ∀ T : Q, sub ratR zeroQ n119255 ≠ ratR.mul T T :=
  nonsq_of P119255 chk_119255 pos_119255 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ e0n

theorem hn0_119255 : ∀ T : Q, sub ratR n119255 zeroQ ≠ ratR.mul T T :=
  nonsq_of P119255 chk_119255 pos_119255 false tK rfl 1 TransStep2.one_ne (fun _ h => tK_ne' tK rfl h) _ en0

theorem hm0_119255 : ∀ T : Q, sub ratR (negQ n119255) zeroQ ≠ ratR.mul T T :=
  nonsq_of P119255 chk_119255 pos_119255 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ em0

theorem tr119255 : TorRel n119255 P119255 td119255 where
  r01a := rfl
  r01b := rfl
  r02a := rfl
  r02b := rfl
  r12a := rfl
  r12b := rfl

theorem n_ne : n119255 ≠ zeroQ :=
  normQ_ne_zero one_pos' (fun h => Nat.noConfusion (Int.ofNat.inj h))

theorem H119255 : Hyp n119255 P119255 td119255 :=
  ⟨chk_119255, pos_119255, tr119255, n_ne, h0n_119255, hn0_119255, hm0_119255⟩

end Tor119255

#print axioms Tor119255.negQ_n
#print axioms Tor119255.e0n
#print axioms Tor119255.e0m
#print axioms Tor119255.en0
#print axioms Tor119255.enm
#print axioms Tor119255.em0
#print axioms Tor119255.emn
#print axioms Tor119255.chk_119255
#print axioms Tor119255.pos_119255
#print axioms Tor119255.tK_ne'
#print axioms Tor119255.h0n_119255
#print axioms Tor119255.hn0_119255
#print axioms Tor119255.hm0_119255
#print axioms Tor119255.tr119255
#print axioms Tor119255.n_ne
#print axioms Tor119255.H119255

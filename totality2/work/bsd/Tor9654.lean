/-
  bsd/Tor9654.lean — T39 (goal G289f-4h-5g, first piece): the torsion data StepN.TorData, the relations
  PtClsN2.TorRel and the hypotheses Rank3FinalN.Hyp for E_n, n = 9654, ps = [2, 3, 1609] (as bsd/TorGen,
  bsd/TorGen2 for n = 42486), all by rfl.
    td9654, tr9654, h0n_9654, hn0_9654, hm0_9654, H9654
  Lean 4 core plus bsd/TorGen, bsd/Rank3FinalN, bsd/QModelZ.
-/
import bsd.TorGen
import bsd.Rank3FinalN
import bsd.QModelZ

namespace Tor9654
open DetChain LibRing LibRat LibInt QModel QCls B5S SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN QModelZ TorGen

def n9654 : Q := nz 9654
def tK : List Bool := [true, true, true]
def fK : List Bool := [false, true, true]
def P9654 : List Nat := [2, 3, 1609]

theorem negQ_n : negQ n9654 = normQ (-9654) 1 one_pos' := negQ_nz 9654

theorem e0n : sub ratR zeroQ n9654 = castQ (clsL true P9654 tK * (1 * 1)) := cvalI 0 9654 _ rfl
theorem e0m : sub ratR zeroQ (negQ n9654) = castQ (clsL false P9654 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 0 (-9654) _ rfl
theorem en0 : sub ratR n9654 zeroQ = castQ (clsL false P9654 tK * (1 * 1)) := cvalI 9654 0 _ rfl
theorem enm : sub ratR n9654 (negQ n9654) = castQ (clsL false P9654 fK * (2 * 2)) := by
  rw [negQ_n]; exact cvalI 9654 (-9654) _ rfl
theorem em0 : sub ratR (negQ n9654) zeroQ = castQ (clsL true P9654 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-9654) 0 _ rfl
theorem emn : sub ratR (negQ n9654) n9654 = castQ (clsL true P9654 fK * (2 * 2)) := by
  rw [negQ_n]; exact cvalI (-9654) 9654 _ rfl

/-- **The torsion data of E_9654.** -/
def td9654 : TorData n9654 P9654 where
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

theorem chk_9654 : chkL P9654 = true := rfl
theorem pos_9654 : posL P9654 = true := rfl

theorem tK_ne' (b : List Bool) (h : tK = b) (h' : b = zL P9654) : False :=
  Bool.noConfusion (congrArg (fun l => l.headD false) (h.trans h'))

theorem h0n_9654 : ∀ T : Q, sub ratR zeroQ n9654 ≠ ratR.mul T T :=
  nonsq_of P9654 chk_9654 pos_9654 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ e0n

theorem hn0_9654 : ∀ T : Q, sub ratR n9654 zeroQ ≠ ratR.mul T T :=
  nonsq_of P9654 chk_9654 pos_9654 false tK rfl 1 TransStep2.one_ne (fun _ h => tK_ne' tK rfl h) _ en0

theorem hm0_9654 : ∀ T : Q, sub ratR (negQ n9654) zeroQ ≠ ratR.mul T T :=
  nonsq_of P9654 chk_9654 pos_9654 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ em0

theorem tr9654 : TorRel n9654 P9654 td9654 where
  r01a := rfl
  r01b := rfl
  r02a := rfl
  r02b := rfl
  r12a := rfl
  r12b := rfl

theorem n_ne : n9654 ≠ zeroQ :=
  normQ_ne_zero one_pos' (fun h => Nat.noConfusion (Int.ofNat.inj h))

theorem H9654 : Hyp n9654 P9654 td9654 :=
  ⟨chk_9654, pos_9654, tr9654, n_ne, h0n_9654, hn0_9654, hm0_9654⟩

end Tor9654

#print axioms Tor9654.negQ_n
#print axioms Tor9654.e0n
#print axioms Tor9654.e0m
#print axioms Tor9654.en0
#print axioms Tor9654.enm
#print axioms Tor9654.em0
#print axioms Tor9654.emn
#print axioms Tor9654.chk_9654
#print axioms Tor9654.pos_9654
#print axioms Tor9654.tK_ne'
#print axioms Tor9654.h0n_9654
#print axioms Tor9654.hn0_9654
#print axioms Tor9654.hm0_9654
#print axioms Tor9654.tr9654
#print axioms Tor9654.n_ne
#print axioms Tor9654.H9654

/-
  bsd/Tor9015.lean — T39 (goal G289f-4h-5g, first piece): the torsion data StepN.TorData, the relations
  PtClsN2.TorRel and the hypotheses Rank3FinalN.Hyp for E_n, n = 9015, ps = [2, 3, 5, 601] (as bsd/TorGen,
  bsd/TorGen2 for n = 42486), all by rfl.
    td9015, tr9015, h0n_9015, hn0_9015, hm0_9015, H9015
  Lean 4 core plus bsd/TorGen, bsd/Rank3FinalN, bsd/QModelZ.
-/
import bsd.TorGen
import bsd.Rank3FinalN
import bsd.QModelZ

namespace Tor9015
open DetChain LibRing LibRat LibInt QModel QCls B5S SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN QModelZ TorGen

def n9015 : Q := nz 9015
def tK : List Bool := [false, true, true, true]
def fK : List Bool := [true, true, true, true]
def P9015 : List Nat := [2, 3, 5, 601]

theorem negQ_n : negQ n9015 = normQ (-9015) 1 one_pos' := negQ_nz 9015

theorem e0n : sub ratR zeroQ n9015 = castQ (clsL true P9015 tK * (1 * 1)) := cvalI 0 9015 _ rfl
theorem e0m : sub ratR zeroQ (negQ n9015) = castQ (clsL false P9015 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 0 (-9015) _ rfl
theorem en0 : sub ratR n9015 zeroQ = castQ (clsL false P9015 tK * (1 * 1)) := cvalI 9015 0 _ rfl
theorem enm : sub ratR n9015 (negQ n9015) = castQ (clsL false P9015 fK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 9015 (-9015) _ rfl
theorem em0 : sub ratR (negQ n9015) zeroQ = castQ (clsL true P9015 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-9015) 0 _ rfl
theorem emn : sub ratR (negQ n9015) n9015 = castQ (clsL true P9015 fK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-9015) 9015 _ rfl

/-- **The torsion data of E_9015.** -/
def td9015 : TorData n9015 P9015 where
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

theorem chk_9015 : chkL P9015 = true := rfl
theorem pos_9015 : posL P9015 = true := rfl

theorem tK_ne' (b : List Bool) (h : tK = b) (h' : b = zL P9015) : False :=
  Bool.noConfusion (congrArg (fun l => l.tail.headD false) (h.trans h'))

theorem h0n_9015 : ∀ T : Q, sub ratR zeroQ n9015 ≠ ratR.mul T T :=
  nonsq_of P9015 chk_9015 pos_9015 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ e0n

theorem hn0_9015 : ∀ T : Q, sub ratR n9015 zeroQ ≠ ratR.mul T T :=
  nonsq_of P9015 chk_9015 pos_9015 false tK rfl 1 TransStep2.one_ne (fun _ h => tK_ne' tK rfl h) _ en0

theorem hm0_9015 : ∀ T : Q, sub ratR (negQ n9015) zeroQ ≠ ratR.mul T T :=
  nonsq_of P9015 chk_9015 pos_9015 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ em0

theorem tr9015 : TorRel n9015 P9015 td9015 where
  r01a := rfl
  r01b := rfl
  r02a := rfl
  r02b := rfl
  r12a := rfl
  r12b := rfl

theorem n_ne : n9015 ≠ zeroQ :=
  normQ_ne_zero one_pos' (fun h => Nat.noConfusion (Int.ofNat.inj h))

theorem H9015 : Hyp n9015 P9015 td9015 :=
  ⟨chk_9015, pos_9015, tr9015, n_ne, h0n_9015, hn0_9015, hm0_9015⟩

end Tor9015

#print axioms Tor9015.negQ_n
#print axioms Tor9015.e0n
#print axioms Tor9015.e0m
#print axioms Tor9015.en0
#print axioms Tor9015.enm
#print axioms Tor9015.em0
#print axioms Tor9015.emn
#print axioms Tor9015.chk_9015
#print axioms Tor9015.pos_9015
#print axioms Tor9015.tK_ne'
#print axioms Tor9015.h0n_9015
#print axioms Tor9015.hn0_9015
#print axioms Tor9015.hm0_9015
#print axioms Tor9015.tr9015
#print axioms Tor9015.n_ne
#print axioms Tor9015.H9015

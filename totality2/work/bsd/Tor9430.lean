/-
  bsd/Tor9430.lean — T39 (goal G289f-4h-5g, first piece): the torsion data StepN.TorData, the relations
  PtClsN2.TorRel and the hypotheses Rank3FinalN.Hyp for E_n, n = 9430, ps = [2, 5, 23, 41] (as bsd/TorGen,
  bsd/TorGen2 for n = 42486), all by rfl.
    td9430, tr9430, h0n_9430, hn0_9430, hm0_9430, H9430
  Lean 4 core plus bsd/TorGen, bsd/Rank3FinalN, bsd/QModelZ.
-/
import bsd.TorGen
import bsd.Rank3FinalN
import bsd.QModelZ

namespace Tor9430
open DetChain LibRing LibRat LibInt QModel QCls B5S SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN QModelZ TorGen

def n9430 : Q := nz 9430
def tK : List Bool := [true, true, true, true]
def fK : List Bool := [false, true, true, true]
def P9430 : List Nat := [2, 5, 23, 41]

theorem negQ_n : negQ n9430 = normQ (-9430) 1 one_pos' := negQ_nz 9430

theorem e0n : sub ratR zeroQ n9430 = castQ (clsL true P9430 tK * (1 * 1)) := cvalI 0 9430 _ rfl
theorem e0m : sub ratR zeroQ (negQ n9430) = castQ (clsL false P9430 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 0 (-9430) _ rfl
theorem en0 : sub ratR n9430 zeroQ = castQ (clsL false P9430 tK * (1 * 1)) := cvalI 9430 0 _ rfl
theorem enm : sub ratR n9430 (negQ n9430) = castQ (clsL false P9430 fK * (2 * 2)) := by
  rw [negQ_n]; exact cvalI 9430 (-9430) _ rfl
theorem em0 : sub ratR (negQ n9430) zeroQ = castQ (clsL true P9430 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-9430) 0 _ rfl
theorem emn : sub ratR (negQ n9430) n9430 = castQ (clsL true P9430 fK * (2 * 2)) := by
  rw [negQ_n]; exact cvalI (-9430) 9430 _ rfl

/-- **The torsion data of E_9430.** -/
def td9430 : TorData n9430 P9430 where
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

theorem chk_9430 : chkL P9430 = true := rfl
theorem pos_9430 : posL P9430 = true := rfl

theorem tK_ne' (b : List Bool) (h : tK = b) (h' : b = zL P9430) : False :=
  Bool.noConfusion (congrArg (fun l => l.headD false) (h.trans h'))

theorem h0n_9430 : ∀ T : Q, sub ratR zeroQ n9430 ≠ ratR.mul T T :=
  nonsq_of P9430 chk_9430 pos_9430 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ e0n

theorem hn0_9430 : ∀ T : Q, sub ratR n9430 zeroQ ≠ ratR.mul T T :=
  nonsq_of P9430 chk_9430 pos_9430 false tK rfl 1 TransStep2.one_ne (fun _ h => tK_ne' tK rfl h) _ en0

theorem hm0_9430 : ∀ T : Q, sub ratR (negQ n9430) zeroQ ≠ ratR.mul T T :=
  nonsq_of P9430 chk_9430 pos_9430 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ em0

theorem tr9430 : TorRel n9430 P9430 td9430 where
  r01a := rfl
  r01b := rfl
  r02a := rfl
  r02b := rfl
  r12a := rfl
  r12b := rfl

theorem n_ne : n9430 ≠ zeroQ :=
  normQ_ne_zero one_pos' (fun h => Nat.noConfusion (Int.ofNat.inj h))

theorem H9430 : Hyp n9430 P9430 td9430 :=
  ⟨chk_9430, pos_9430, tr9430, n_ne, h0n_9430, hn0_9430, hm0_9430⟩

end Tor9430

#print axioms Tor9430.negQ_n
#print axioms Tor9430.e0n
#print axioms Tor9430.e0m
#print axioms Tor9430.en0
#print axioms Tor9430.enm
#print axioms Tor9430.em0
#print axioms Tor9430.emn
#print axioms Tor9430.chk_9430
#print axioms Tor9430.pos_9430
#print axioms Tor9430.tK_ne'
#print axioms Tor9430.h0n_9430
#print axioms Tor9430.hn0_9430
#print axioms Tor9430.hm0_9430
#print axioms Tor9430.tr9430
#print axioms Tor9430.n_ne
#print axioms Tor9430.H9430

/-
  bsd/Tor47957.lean — T39 (goal G289f-4h-5g, first piece): the torsion data StepN.TorData, the relations
  PtClsN2.TorRel and the hypotheses Rank3FinalN.Hyp for E_n, n = 47957, ps = [2, 7, 13, 17, 31] (as bsd/TorGen,
  bsd/TorGen2 for n = 42486), all by rfl.
    td47957, tr47957, h0n_47957, hn0_47957, hm0_47957, H47957
  Lean 4 core plus bsd/TorGen, bsd/Rank3FinalN, bsd/QModelZ.
-/
import bsd.TorGen
import bsd.Rank3FinalN
import bsd.QModelZ

namespace Tor47957
open DetChain LibRing LibRat LibInt QModel QCls B5S SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN QModelZ TorGen

def n47957 : Q := nz 47957
def tK : List Bool := [false, true, true, true, true]
def fK : List Bool := [true, true, true, true, true]
def P47957 : List Nat := [2, 7, 13, 17, 31]

theorem negQ_n : negQ n47957 = normQ (-47957) 1 one_pos' := negQ_nz 47957

theorem e0n : sub ratR zeroQ n47957 = castQ (clsL true P47957 tK * (1 * 1)) := cvalI 0 47957 _ rfl
theorem e0m : sub ratR zeroQ (negQ n47957) = castQ (clsL false P47957 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 0 (-47957) _ rfl
theorem en0 : sub ratR n47957 zeroQ = castQ (clsL false P47957 tK * (1 * 1)) := cvalI 47957 0 _ rfl
theorem enm : sub ratR n47957 (negQ n47957) = castQ (clsL false P47957 fK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 47957 (-47957) _ rfl
theorem em0 : sub ratR (negQ n47957) zeroQ = castQ (clsL true P47957 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-47957) 0 _ rfl
theorem emn : sub ratR (negQ n47957) n47957 = castQ (clsL true P47957 fK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-47957) 47957 _ rfl

/-- **The torsion data of E_47957.** -/
def td47957 : TorData n47957 P47957 where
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

theorem chk_47957 : chkL P47957 = true := rfl
theorem pos_47957 : posL P47957 = true := rfl

theorem tK_ne' (b : List Bool) (h : tK = b) (h' : b = zL P47957) : False :=
  Bool.noConfusion (congrArg (fun l => l.tail.headD false) (h.trans h'))

theorem h0n_47957 : ∀ T : Q, sub ratR zeroQ n47957 ≠ ratR.mul T T :=
  nonsq_of P47957 chk_47957 pos_47957 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ e0n

theorem hn0_47957 : ∀ T : Q, sub ratR n47957 zeroQ ≠ ratR.mul T T :=
  nonsq_of P47957 chk_47957 pos_47957 false tK rfl 1 TransStep2.one_ne (fun _ h => tK_ne' tK rfl h) _ en0

theorem hm0_47957 : ∀ T : Q, sub ratR (negQ n47957) zeroQ ≠ ratR.mul T T :=
  nonsq_of P47957 chk_47957 pos_47957 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ em0

theorem tr47957 : TorRel n47957 P47957 td47957 where
  r01a := rfl
  r01b := rfl
  r02a := rfl
  r02b := rfl
  r12a := rfl
  r12b := rfl

theorem n_ne : n47957 ≠ zeroQ :=
  normQ_ne_zero one_pos' (fun h => Nat.noConfusion (Int.ofNat.inj h))

theorem H47957 : Hyp n47957 P47957 td47957 :=
  ⟨chk_47957, pos_47957, tr47957, n_ne, h0n_47957, hn0_47957, hm0_47957⟩

end Tor47957

#print axioms Tor47957.negQ_n
#print axioms Tor47957.e0n
#print axioms Tor47957.e0m
#print axioms Tor47957.en0
#print axioms Tor47957.enm
#print axioms Tor47957.em0
#print axioms Tor47957.emn
#print axioms Tor47957.chk_47957
#print axioms Tor47957.pos_47957
#print axioms Tor47957.tK_ne'
#print axioms Tor47957.h0n_47957
#print axioms Tor47957.hn0_47957
#print axioms Tor47957.hm0_47957
#print axioms Tor47957.tr47957
#print axioms Tor47957.n_ne
#print axioms Tor47957.H47957

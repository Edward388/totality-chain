/-
  bsd/Tor129935.lean — T39 (goal G289f-4h-5g, first piece): the torsion data StepN.TorData, the relations
  PtClsN2.TorRel and the hypotheses Rank3FinalN.Hyp for E_n, n = 129935, ps = [2, 5, 13, 1999] (as bsd/TorGen,
  bsd/TorGen2 for n = 42486), all by rfl.
    td129935, tr129935, h0n_129935, hn0_129935, hm0_129935, H129935
  Lean 4 core plus bsd/TorGen, bsd/Rank3FinalN, bsd/QModelZ.
-/
import bsd.TorGen
import bsd.Rank3FinalN
import bsd.QModelZ

namespace Tor129935
open DetChain LibRing LibRat LibInt QModel QCls B5S SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN QModelZ TorGen

def n129935 : Q := nz 129935
def tK : List Bool := [false, true, true, true]
def fK : List Bool := [true, true, true, true]
def P129935 : List Nat := [2, 5, 13, 1999]

theorem negQ_n : negQ n129935 = normQ (-129935) 1 one_pos' := negQ_nz 129935

theorem e0n : sub ratR zeroQ n129935 = castQ (clsL true P129935 tK * (1 * 1)) := cvalI 0 129935 _ rfl
theorem e0m : sub ratR zeroQ (negQ n129935) = castQ (clsL false P129935 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 0 (-129935) _ rfl
theorem en0 : sub ratR n129935 zeroQ = castQ (clsL false P129935 tK * (1 * 1)) := cvalI 129935 0 _ rfl
theorem enm : sub ratR n129935 (negQ n129935) = castQ (clsL false P129935 fK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 129935 (-129935) _ rfl
theorem em0 : sub ratR (negQ n129935) zeroQ = castQ (clsL true P129935 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-129935) 0 _ rfl
theorem emn : sub ratR (negQ n129935) n129935 = castQ (clsL true P129935 fK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-129935) 129935 _ rfl

/-- **The torsion data of E_129935.** -/
def td129935 : TorData n129935 P129935 where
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

theorem chk_129935 : chkL P129935 = true := rfl
theorem pos_129935 : posL P129935 = true := rfl

theorem tK_ne' (b : List Bool) (h : tK = b) (h' : b = zL P129935) : False :=
  Bool.noConfusion (congrArg (fun l => l.tail.headD false) (h.trans h'))

theorem h0n_129935 : ∀ T : Q, sub ratR zeroQ n129935 ≠ ratR.mul T T :=
  nonsq_of P129935 chk_129935 pos_129935 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ e0n

theorem hn0_129935 : ∀ T : Q, sub ratR n129935 zeroQ ≠ ratR.mul T T :=
  nonsq_of P129935 chk_129935 pos_129935 false tK rfl 1 TransStep2.one_ne (fun _ h => tK_ne' tK rfl h) _ en0

theorem hm0_129935 : ∀ T : Q, sub ratR (negQ n129935) zeroQ ≠ ratR.mul T T :=
  nonsq_of P129935 chk_129935 pos_129935 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ em0

theorem tr129935 : TorRel n129935 P129935 td129935 where
  r01a := rfl
  r01b := rfl
  r02a := rfl
  r02b := rfl
  r12a := rfl
  r12b := rfl

theorem n_ne : n129935 ≠ zeroQ :=
  normQ_ne_zero one_pos' (fun h => Nat.noConfusion (Int.ofNat.inj h))

theorem H129935 : Hyp n129935 P129935 td129935 :=
  ⟨chk_129935, pos_129935, tr129935, n_ne, h0n_129935, hn0_129935, hm0_129935⟩

end Tor129935

#print axioms Tor129935.negQ_n
#print axioms Tor129935.e0n
#print axioms Tor129935.e0m
#print axioms Tor129935.en0
#print axioms Tor129935.enm
#print axioms Tor129935.em0
#print axioms Tor129935.emn
#print axioms Tor129935.chk_129935
#print axioms Tor129935.pos_129935
#print axioms Tor129935.tK_ne'
#print axioms Tor129935.h0n_129935
#print axioms Tor129935.hn0_129935
#print axioms Tor129935.hm0_129935
#print axioms Tor129935.tr129935
#print axioms Tor129935.n_ne
#print axioms Tor129935.H129935

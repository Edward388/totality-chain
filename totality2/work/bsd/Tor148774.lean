/-
  bsd/Tor148774.lean — T39 (goal G289f-4h-5g, first piece): the torsion data StepN.TorData, the relations
  PtClsN2.TorRel and the hypotheses Rank3FinalN.Hyp for E_n, n = 148774, ps = [2, 73, 1019] (as bsd/TorGen,
  bsd/TorGen2 for n = 42486), all by rfl.
    td148774, tr148774, h0n_148774, hn0_148774, hm0_148774, H148774
  Lean 4 core plus bsd/TorGen, bsd/Rank3FinalN, bsd/QModelZ.
-/
import bsd.TorGen
import bsd.Rank3FinalN
import bsd.QModelZ

namespace Tor148774
open DetChain LibRing LibRat LibInt QModel QCls B5S SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN QModelZ TorGen

def n148774 : Q := nz 148774
def tK : List Bool := [true, true, true]
def fK : List Bool := [false, true, true]
def P148774 : List Nat := [2, 73, 1019]

theorem negQ_n : negQ n148774 = normQ (-148774) 1 one_pos' := negQ_nz 148774

theorem e0n : sub ratR zeroQ n148774 = castQ (clsL true P148774 tK * (1 * 1)) := cvalI 0 148774 _ rfl
theorem e0m : sub ratR zeroQ (negQ n148774) = castQ (clsL false P148774 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 0 (-148774) _ rfl
theorem en0 : sub ratR n148774 zeroQ = castQ (clsL false P148774 tK * (1 * 1)) := cvalI 148774 0 _ rfl
theorem enm : sub ratR n148774 (negQ n148774) = castQ (clsL false P148774 fK * (2 * 2)) := by
  rw [negQ_n]; exact cvalI 148774 (-148774) _ rfl
theorem em0 : sub ratR (negQ n148774) zeroQ = castQ (clsL true P148774 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-148774) 0 _ rfl
theorem emn : sub ratR (negQ n148774) n148774 = castQ (clsL true P148774 fK * (2 * 2)) := by
  rw [negQ_n]; exact cvalI (-148774) 148774 _ rfl

/-- **The torsion data of E_148774.** -/
def td148774 : TorData n148774 P148774 where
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

theorem chk_148774 : chkL P148774 = true := rfl
theorem pos_148774 : posL P148774 = true := rfl

theorem tK_ne' (b : List Bool) (h : tK = b) (h' : b = zL P148774) : False :=
  Bool.noConfusion (congrArg (fun l => l.headD false) (h.trans h'))

theorem h0n_148774 : ∀ T : Q, sub ratR zeroQ n148774 ≠ ratR.mul T T :=
  nonsq_of P148774 chk_148774 pos_148774 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ e0n

theorem hn0_148774 : ∀ T : Q, sub ratR n148774 zeroQ ≠ ratR.mul T T :=
  nonsq_of P148774 chk_148774 pos_148774 false tK rfl 1 TransStep2.one_ne (fun _ h => tK_ne' tK rfl h) _ en0

theorem hm0_148774 : ∀ T : Q, sub ratR (negQ n148774) zeroQ ≠ ratR.mul T T :=
  nonsq_of P148774 chk_148774 pos_148774 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ em0

theorem tr148774 : TorRel n148774 P148774 td148774 where
  r01a := rfl
  r01b := rfl
  r02a := rfl
  r02b := rfl
  r12a := rfl
  r12b := rfl

theorem n_ne : n148774 ≠ zeroQ :=
  normQ_ne_zero one_pos' (fun h => Nat.noConfusion (Int.ofNat.inj h))

theorem H148774 : Hyp n148774 P148774 td148774 :=
  ⟨chk_148774, pos_148774, tr148774, n_ne, h0n_148774, hn0_148774, hm0_148774⟩

end Tor148774

#print axioms Tor148774.negQ_n
#print axioms Tor148774.e0n
#print axioms Tor148774.e0m
#print axioms Tor148774.en0
#print axioms Tor148774.enm
#print axioms Tor148774.em0
#print axioms Tor148774.emn
#print axioms Tor148774.chk_148774
#print axioms Tor148774.pos_148774
#print axioms Tor148774.tK_ne'
#print axioms Tor148774.h0n_148774
#print axioms Tor148774.hn0_148774
#print axioms Tor148774.hm0_148774
#print axioms Tor148774.tr148774
#print axioms Tor148774.n_ne
#print axioms Tor148774.H148774

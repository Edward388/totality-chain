/-
  bsd/Tor148215.lean — T39 (goal G289f-4h-5g, first piece): the torsion data StepN.TorData, the relations
  PtClsN2.TorRel and the hypotheses Rank3FinalN.Hyp for E_n, n = 148215, ps = [2, 3, 5, 41, 241] (as bsd/TorGen,
  bsd/TorGen2 for n = 42486), all by rfl.
    td148215, tr148215, h0n_148215, hn0_148215, hm0_148215, H148215
  Lean 4 core plus bsd/TorGen, bsd/Rank3FinalN, bsd/QModelZ.
-/
import bsd.TorGen
import bsd.Rank3FinalN
import bsd.QModelZ

namespace Tor148215
open DetChain LibRing LibRat LibInt QModel QCls B5S SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN QModelZ TorGen

def n148215 : Q := nz 148215
def tK : List Bool := [false, true, true, true, true]
def fK : List Bool := [true, true, true, true, true]
def P148215 : List Nat := [2, 3, 5, 41, 241]

theorem negQ_n : negQ n148215 = normQ (-148215) 1 one_pos' := negQ_nz 148215

theorem e0n : sub ratR zeroQ n148215 = castQ (clsL true P148215 tK * (1 * 1)) := cvalI 0 148215 _ rfl
theorem e0m : sub ratR zeroQ (negQ n148215) = castQ (clsL false P148215 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 0 (-148215) _ rfl
theorem en0 : sub ratR n148215 zeroQ = castQ (clsL false P148215 tK * (1 * 1)) := cvalI 148215 0 _ rfl
theorem enm : sub ratR n148215 (negQ n148215) = castQ (clsL false P148215 fK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 148215 (-148215) _ rfl
theorem em0 : sub ratR (negQ n148215) zeroQ = castQ (clsL true P148215 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-148215) 0 _ rfl
theorem emn : sub ratR (negQ n148215) n148215 = castQ (clsL true P148215 fK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-148215) 148215 _ rfl

/-- **The torsion data of E_148215.** -/
def td148215 : TorData n148215 P148215 where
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

theorem chk_148215 : chkL P148215 = true := rfl
theorem pos_148215 : posL P148215 = true := rfl

theorem tK_ne' (b : List Bool) (h : tK = b) (h' : b = zL P148215) : False :=
  Bool.noConfusion (congrArg (fun l => l.tail.headD false) (h.trans h'))

theorem h0n_148215 : ∀ T : Q, sub ratR zeroQ n148215 ≠ ratR.mul T T :=
  nonsq_of P148215 chk_148215 pos_148215 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ e0n

theorem hn0_148215 : ∀ T : Q, sub ratR n148215 zeroQ ≠ ratR.mul T T :=
  nonsq_of P148215 chk_148215 pos_148215 false tK rfl 1 TransStep2.one_ne (fun _ h => tK_ne' tK rfl h) _ en0

theorem hm0_148215 : ∀ T : Q, sub ratR (negQ n148215) zeroQ ≠ ratR.mul T T :=
  nonsq_of P148215 chk_148215 pos_148215 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ em0

theorem tr148215 : TorRel n148215 P148215 td148215 where
  r01a := rfl
  r01b := rfl
  r02a := rfl
  r02b := rfl
  r12a := rfl
  r12b := rfl

theorem n_ne : n148215 ≠ zeroQ :=
  normQ_ne_zero one_pos' (fun h => Nat.noConfusion (Int.ofNat.inj h))

theorem H148215 : Hyp n148215 P148215 td148215 :=
  ⟨chk_148215, pos_148215, tr148215, n_ne, h0n_148215, hn0_148215, hm0_148215⟩

end Tor148215

#print axioms Tor148215.negQ_n
#print axioms Tor148215.e0n
#print axioms Tor148215.e0m
#print axioms Tor148215.en0
#print axioms Tor148215.enm
#print axioms Tor148215.em0
#print axioms Tor148215.emn
#print axioms Tor148215.chk_148215
#print axioms Tor148215.pos_148215
#print axioms Tor148215.tK_ne'
#print axioms Tor148215.h0n_148215
#print axioms Tor148215.hn0_148215
#print axioms Tor148215.hm0_148215
#print axioms Tor148215.tr148215
#print axioms Tor148215.n_ne
#print axioms Tor148215.H148215

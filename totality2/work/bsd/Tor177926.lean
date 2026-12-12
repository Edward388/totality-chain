/-
  bsd/Tor177926.lean — T39 (goal G289f-4h-5g, first piece): the torsion data StepN.TorData, the relations
  PtClsN2.TorRel and the hypotheses Rank3FinalN.Hyp for E_n, n = 177926, ps = [2, 7, 71, 179] (as bsd/TorGen,
  bsd/TorGen2 for n = 42486), all by rfl.
    td177926, tr177926, h0n_177926, hn0_177926, hm0_177926, H177926
  Lean 4 core plus bsd/TorGen, bsd/Rank3FinalN, bsd/QModelZ.
-/
import bsd.TorGen
import bsd.Rank3FinalN
import bsd.QModelZ

namespace Tor177926
open DetChain LibRing LibRat LibInt QModel QCls B5S SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN QModelZ TorGen

def n177926 : Q := nz 177926
def tK : List Bool := [true, true, true, true]
def fK : List Bool := [false, true, true, true]
def P177926 : List Nat := [2, 7, 71, 179]

theorem negQ_n : negQ n177926 = normQ (-177926) 1 one_pos' := negQ_nz 177926

theorem e0n : sub ratR zeroQ n177926 = castQ (clsL true P177926 tK * (1 * 1)) := cvalI 0 177926 _ rfl
theorem e0m : sub ratR zeroQ (negQ n177926) = castQ (clsL false P177926 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 0 (-177926) _ rfl
theorem en0 : sub ratR n177926 zeroQ = castQ (clsL false P177926 tK * (1 * 1)) := cvalI 177926 0 _ rfl
theorem enm : sub ratR n177926 (negQ n177926) = castQ (clsL false P177926 fK * (2 * 2)) := by
  rw [negQ_n]; exact cvalI 177926 (-177926) _ rfl
theorem em0 : sub ratR (negQ n177926) zeroQ = castQ (clsL true P177926 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-177926) 0 _ rfl
theorem emn : sub ratR (negQ n177926) n177926 = castQ (clsL true P177926 fK * (2 * 2)) := by
  rw [negQ_n]; exact cvalI (-177926) 177926 _ rfl

/-- **The torsion data of E_177926.** -/
def td177926 : TorData n177926 P177926 where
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

theorem chk_177926 : chkL P177926 = true := rfl
theorem pos_177926 : posL P177926 = true := rfl

theorem tK_ne' (b : List Bool) (h : tK = b) (h' : b = zL P177926) : False :=
  Bool.noConfusion (congrArg (fun l => l.headD false) (h.trans h'))

theorem h0n_177926 : ∀ T : Q, sub ratR zeroQ n177926 ≠ ratR.mul T T :=
  nonsq_of P177926 chk_177926 pos_177926 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ e0n

theorem hn0_177926 : ∀ T : Q, sub ratR n177926 zeroQ ≠ ratR.mul T T :=
  nonsq_of P177926 chk_177926 pos_177926 false tK rfl 1 TransStep2.one_ne (fun _ h => tK_ne' tK rfl h) _ en0

theorem hm0_177926 : ∀ T : Q, sub ratR (negQ n177926) zeroQ ≠ ratR.mul T T :=
  nonsq_of P177926 chk_177926 pos_177926 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ em0

theorem tr177926 : TorRel n177926 P177926 td177926 where
  r01a := rfl
  r01b := rfl
  r02a := rfl
  r02b := rfl
  r12a := rfl
  r12b := rfl

theorem n_ne : n177926 ≠ zeroQ :=
  normQ_ne_zero one_pos' (fun h => Nat.noConfusion (Int.ofNat.inj h))

theorem H177926 : Hyp n177926 P177926 td177926 :=
  ⟨chk_177926, pos_177926, tr177926, n_ne, h0n_177926, hn0_177926, hm0_177926⟩

end Tor177926

#print axioms Tor177926.negQ_n
#print axioms Tor177926.e0n
#print axioms Tor177926.e0m
#print axioms Tor177926.en0
#print axioms Tor177926.enm
#print axioms Tor177926.em0
#print axioms Tor177926.emn
#print axioms Tor177926.chk_177926
#print axioms Tor177926.pos_177926
#print axioms Tor177926.tK_ne'
#print axioms Tor177926.h0n_177926
#print axioms Tor177926.hn0_177926
#print axioms Tor177926.hm0_177926
#print axioms Tor177926.tr177926
#print axioms Tor177926.n_ne
#print axioms Tor177926.H177926

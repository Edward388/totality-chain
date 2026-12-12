/-
  bsd/Tor20774.lean — T39 (goal G289f-4h-5g, first piece): the torsion data StepN.TorData, the relations
  PtClsN2.TorRel and the hypotheses Rank3FinalN.Hyp for E_n, n = 20774, ps = [2, 13, 17, 47] (as bsd/TorGen,
  bsd/TorGen2 for n = 42486), all by rfl.
    td20774, tr20774, h0n_20774, hn0_20774, hm0_20774, H20774
  Lean 4 core plus bsd/TorGen, bsd/Rank3FinalN, bsd/QModelZ.
-/
import bsd.TorGen
import bsd.Rank3FinalN
import bsd.QModelZ

namespace Tor20774
open DetChain LibRing LibRat LibInt QModel QCls B5S SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN QModelZ TorGen

def n20774 : Q := nz 20774
def tK : List Bool := [true, true, true, true]
def fK : List Bool := [false, true, true, true]
def P20774 : List Nat := [2, 13, 17, 47]

theorem negQ_n : negQ n20774 = normQ (-20774) 1 one_pos' := negQ_nz 20774

theorem e0n : sub ratR zeroQ n20774 = castQ (clsL true P20774 tK * (1 * 1)) := cvalI 0 20774 _ rfl
theorem e0m : sub ratR zeroQ (negQ n20774) = castQ (clsL false P20774 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 0 (-20774) _ rfl
theorem en0 : sub ratR n20774 zeroQ = castQ (clsL false P20774 tK * (1 * 1)) := cvalI 20774 0 _ rfl
theorem enm : sub ratR n20774 (negQ n20774) = castQ (clsL false P20774 fK * (2 * 2)) := by
  rw [negQ_n]; exact cvalI 20774 (-20774) _ rfl
theorem em0 : sub ratR (negQ n20774) zeroQ = castQ (clsL true P20774 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-20774) 0 _ rfl
theorem emn : sub ratR (negQ n20774) n20774 = castQ (clsL true P20774 fK * (2 * 2)) := by
  rw [negQ_n]; exact cvalI (-20774) 20774 _ rfl

/-- **The torsion data of E_20774.** -/
def td20774 : TorData n20774 P20774 where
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

theorem chk_20774 : chkL P20774 = true := rfl
theorem pos_20774 : posL P20774 = true := rfl

theorem tK_ne' (b : List Bool) (h : tK = b) (h' : b = zL P20774) : False :=
  Bool.noConfusion (congrArg (fun l => l.headD false) (h.trans h'))

theorem h0n_20774 : ∀ T : Q, sub ratR zeroQ n20774 ≠ ratR.mul T T :=
  nonsq_of P20774 chk_20774 pos_20774 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ e0n

theorem hn0_20774 : ∀ T : Q, sub ratR n20774 zeroQ ≠ ratR.mul T T :=
  nonsq_of P20774 chk_20774 pos_20774 false tK rfl 1 TransStep2.one_ne (fun _ h => tK_ne' tK rfl h) _ en0

theorem hm0_20774 : ∀ T : Q, sub ratR (negQ n20774) zeroQ ≠ ratR.mul T T :=
  nonsq_of P20774 chk_20774 pos_20774 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ em0

theorem tr20774 : TorRel n20774 P20774 td20774 where
  r01a := rfl
  r01b := rfl
  r02a := rfl
  r02b := rfl
  r12a := rfl
  r12b := rfl

theorem n_ne : n20774 ≠ zeroQ :=
  normQ_ne_zero one_pos' (fun h => Nat.noConfusion (Int.ofNat.inj h))

theorem H20774 : Hyp n20774 P20774 td20774 :=
  ⟨chk_20774, pos_20774, tr20774, n_ne, h0n_20774, hn0_20774, hm0_20774⟩

end Tor20774

#print axioms Tor20774.negQ_n
#print axioms Tor20774.e0n
#print axioms Tor20774.e0m
#print axioms Tor20774.en0
#print axioms Tor20774.enm
#print axioms Tor20774.em0
#print axioms Tor20774.emn
#print axioms Tor20774.chk_20774
#print axioms Tor20774.pos_20774
#print axioms Tor20774.tK_ne'
#print axioms Tor20774.h0n_20774
#print axioms Tor20774.hn0_20774
#print axioms Tor20774.hm0_20774
#print axioms Tor20774.tr20774
#print axioms Tor20774.n_ne
#print axioms Tor20774.H20774

/-
  bsd/Tor2774.lean — T39 (goal G289f-4h-5g, first piece): the torsion data StepN.TorData, the relations
  PtClsN2.TorRel and the hypotheses Rank3FinalN.Hyp for E_n, n = 2774, ps = [2, 19, 73] (as bsd/TorGen,
  bsd/TorGen2 for n = 42486), all by rfl.
    td2774, tr2774, h0n_2774, hn0_2774, hm0_2774, H2774
  Lean 4 core plus bsd/TorGen, bsd/Rank3FinalN, bsd/QModelZ.
-/
import bsd.TorGen
import bsd.Rank3FinalN
import bsd.QModelZ

namespace Tor2774
open DetChain LibRing LibRat LibInt QModel QCls B5S SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN QModelZ TorGen

def n2774 : Q := nz 2774
def tK : List Bool := [true, true, true]
def fK : List Bool := [false, true, true]
def P2774 : List Nat := [2, 19, 73]

theorem negQ_n : negQ n2774 = normQ (-2774) 1 one_pos' := negQ_nz 2774

theorem e0n : sub ratR zeroQ n2774 = castQ (clsL true P2774 tK * (1 * 1)) := cvalI 0 2774 _ rfl
theorem e0m : sub ratR zeroQ (negQ n2774) = castQ (clsL false P2774 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 0 (-2774) _ rfl
theorem en0 : sub ratR n2774 zeroQ = castQ (clsL false P2774 tK * (1 * 1)) := cvalI 2774 0 _ rfl
theorem enm : sub ratR n2774 (negQ n2774) = castQ (clsL false P2774 fK * (2 * 2)) := by
  rw [negQ_n]; exact cvalI 2774 (-2774) _ rfl
theorem em0 : sub ratR (negQ n2774) zeroQ = castQ (clsL true P2774 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-2774) 0 _ rfl
theorem emn : sub ratR (negQ n2774) n2774 = castQ (clsL true P2774 fK * (2 * 2)) := by
  rw [negQ_n]; exact cvalI (-2774) 2774 _ rfl

/-- **The torsion data of E_2774.** -/
def td2774 : TorData n2774 P2774 where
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

theorem chk_2774 : chkL P2774 = true := rfl
theorem pos_2774 : posL P2774 = true := rfl

theorem tK_ne' (b : List Bool) (h : tK = b) (h' : b = zL P2774) : False :=
  Bool.noConfusion (congrArg (fun l => l.headD false) (h.trans h'))

theorem h0n_2774 : ∀ T : Q, sub ratR zeroQ n2774 ≠ ratR.mul T T :=
  nonsq_of P2774 chk_2774 pos_2774 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ e0n

theorem hn0_2774 : ∀ T : Q, sub ratR n2774 zeroQ ≠ ratR.mul T T :=
  nonsq_of P2774 chk_2774 pos_2774 false tK rfl 1 TransStep2.one_ne (fun _ h => tK_ne' tK rfl h) _ en0

theorem hm0_2774 : ∀ T : Q, sub ratR (negQ n2774) zeroQ ≠ ratR.mul T T :=
  nonsq_of P2774 chk_2774 pos_2774 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ em0

theorem tr2774 : TorRel n2774 P2774 td2774 where
  r01a := rfl
  r01b := rfl
  r02a := rfl
  r02b := rfl
  r12a := rfl
  r12b := rfl

theorem n_ne : n2774 ≠ zeroQ :=
  normQ_ne_zero one_pos' (fun h => Nat.noConfusion (Int.ofNat.inj h))

theorem H2774 : Hyp n2774 P2774 td2774 :=
  ⟨chk_2774, pos_2774, tr2774, n_ne, h0n_2774, hn0_2774, hm0_2774⟩

end Tor2774

#print axioms Tor2774.negQ_n
#print axioms Tor2774.e0n
#print axioms Tor2774.e0m
#print axioms Tor2774.en0
#print axioms Tor2774.enm
#print axioms Tor2774.em0
#print axioms Tor2774.emn
#print axioms Tor2774.chk_2774
#print axioms Tor2774.pos_2774
#print axioms Tor2774.tK_ne'
#print axioms Tor2774.h0n_2774
#print axioms Tor2774.hn0_2774
#print axioms Tor2774.hm0_2774
#print axioms Tor2774.tr2774
#print axioms Tor2774.n_ne
#print axioms Tor2774.H2774

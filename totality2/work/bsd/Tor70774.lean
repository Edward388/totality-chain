/-
  bsd/Tor70774.lean — T39 (goal G289f-4h-5g, first piece): the torsion data StepN.TorData, the relations
  PtClsN2.TorRel and the hypotheses Rank3FinalN.Hyp for E_n, n = 70774, ps = [2, 11, 3217] (as bsd/TorGen,
  bsd/TorGen2 for n = 42486), all by rfl.
    td70774, tr70774, h0n_70774, hn0_70774, hm0_70774, H70774
  Lean 4 core plus bsd/TorGen, bsd/Rank3FinalN, bsd/QModelZ.
-/
import bsd.TorGen
import bsd.Rank3FinalN
import bsd.QModelZ

namespace Tor70774
open DetChain LibRing LibRat LibInt QModel QCls B5S SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN QModelZ TorGen

def n70774 : Q := nz 70774
def tK : List Bool := [true, true, true]
def fK : List Bool := [false, true, true]
def P70774 : List Nat := [2, 11, 3217]

theorem negQ_n : negQ n70774 = normQ (-70774) 1 one_pos' := negQ_nz 70774

theorem e0n : sub ratR zeroQ n70774 = castQ (clsL true P70774 tK * (1 * 1)) := cvalI 0 70774 _ rfl
theorem e0m : sub ratR zeroQ (negQ n70774) = castQ (clsL false P70774 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 0 (-70774) _ rfl
theorem en0 : sub ratR n70774 zeroQ = castQ (clsL false P70774 tK * (1 * 1)) := cvalI 70774 0 _ rfl
theorem enm : sub ratR n70774 (negQ n70774) = castQ (clsL false P70774 fK * (2 * 2)) := by
  rw [negQ_n]; exact cvalI 70774 (-70774) _ rfl
theorem em0 : sub ratR (negQ n70774) zeroQ = castQ (clsL true P70774 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-70774) 0 _ rfl
theorem emn : sub ratR (negQ n70774) n70774 = castQ (clsL true P70774 fK * (2 * 2)) := by
  rw [negQ_n]; exact cvalI (-70774) 70774 _ rfl

/-- **The torsion data of E_70774.** -/
def td70774 : TorData n70774 P70774 where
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

theorem chk_70774 : chkL P70774 = true := rfl
theorem pos_70774 : posL P70774 = true := rfl

theorem tK_ne' (b : List Bool) (h : tK = b) (h' : b = zL P70774) : False :=
  Bool.noConfusion (congrArg (fun l => l.headD false) (h.trans h'))

theorem h0n_70774 : ∀ T : Q, sub ratR zeroQ n70774 ≠ ratR.mul T T :=
  nonsq_of P70774 chk_70774 pos_70774 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ e0n

theorem hn0_70774 : ∀ T : Q, sub ratR n70774 zeroQ ≠ ratR.mul T T :=
  nonsq_of P70774 chk_70774 pos_70774 false tK rfl 1 TransStep2.one_ne (fun _ h => tK_ne' tK rfl h) _ en0

theorem hm0_70774 : ∀ T : Q, sub ratR (negQ n70774) zeroQ ≠ ratR.mul T T :=
  nonsq_of P70774 chk_70774 pos_70774 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ em0

theorem tr70774 : TorRel n70774 P70774 td70774 where
  r01a := rfl
  r01b := rfl
  r02a := rfl
  r02b := rfl
  r12a := rfl
  r12b := rfl

theorem n_ne : n70774 ≠ zeroQ :=
  normQ_ne_zero one_pos' (fun h => Nat.noConfusion (Int.ofNat.inj h))

theorem H70774 : Hyp n70774 P70774 td70774 :=
  ⟨chk_70774, pos_70774, tr70774, n_ne, h0n_70774, hn0_70774, hm0_70774⟩

end Tor70774

#print axioms Tor70774.negQ_n
#print axioms Tor70774.e0n
#print axioms Tor70774.e0m
#print axioms Tor70774.en0
#print axioms Tor70774.enm
#print axioms Tor70774.em0
#print axioms Tor70774.emn
#print axioms Tor70774.chk_70774
#print axioms Tor70774.pos_70774
#print axioms Tor70774.tK_ne'
#print axioms Tor70774.h0n_70774
#print axioms Tor70774.hn0_70774
#print axioms Tor70774.hm0_70774
#print axioms Tor70774.tr70774
#print axioms Tor70774.n_ne
#print axioms Tor70774.H70774

/-
  bsd/Tor124670.lean — T39 (goal G289f-4h-5g, first piece): the torsion data StepN.TorData, the relations
  PtClsN2.TorRel and the hypotheses Rank3FinalN.Hyp for E_n, n = 124670, ps = [2, 5, 7, 13, 137] (as bsd/TorGen,
  bsd/TorGen2 for n = 42486), all by rfl.
    td124670, tr124670, h0n_124670, hn0_124670, hm0_124670, H124670
  Lean 4 core plus bsd/TorGen, bsd/Rank3FinalN, bsd/QModelZ.
-/
import bsd.TorGen
import bsd.Rank3FinalN
import bsd.QModelZ

namespace Tor124670
open DetChain LibRing LibRat LibInt QModel QCls B5S SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN QModelZ TorGen

def n124670 : Q := nz 124670
def tK : List Bool := [true, true, true, true, true]
def fK : List Bool := [false, true, true, true, true]
def P124670 : List Nat := [2, 5, 7, 13, 137]

theorem negQ_n : negQ n124670 = normQ (-124670) 1 one_pos' := negQ_nz 124670

theorem e0n : sub ratR zeroQ n124670 = castQ (clsL true P124670 tK * (1 * 1)) := cvalI 0 124670 _ rfl
theorem e0m : sub ratR zeroQ (negQ n124670) = castQ (clsL false P124670 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 0 (-124670) _ rfl
theorem en0 : sub ratR n124670 zeroQ = castQ (clsL false P124670 tK * (1 * 1)) := cvalI 124670 0 _ rfl
theorem enm : sub ratR n124670 (negQ n124670) = castQ (clsL false P124670 fK * (2 * 2)) := by
  rw [negQ_n]; exact cvalI 124670 (-124670) _ rfl
theorem em0 : sub ratR (negQ n124670) zeroQ = castQ (clsL true P124670 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-124670) 0 _ rfl
theorem emn : sub ratR (negQ n124670) n124670 = castQ (clsL true P124670 fK * (2 * 2)) := by
  rw [negQ_n]; exact cvalI (-124670) 124670 _ rfl

/-- **The torsion data of E_124670.** -/
def td124670 : TorData n124670 P124670 where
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

theorem chk_124670 : chkL P124670 = true := rfl
theorem pos_124670 : posL P124670 = true := rfl

theorem tK_ne' (b : List Bool) (h : tK = b) (h' : b = zL P124670) : False :=
  Bool.noConfusion (congrArg (fun l => l.headD false) (h.trans h'))

theorem h0n_124670 : ∀ T : Q, sub ratR zeroQ n124670 ≠ ratR.mul T T :=
  nonsq_of P124670 chk_124670 pos_124670 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ e0n

theorem hn0_124670 : ∀ T : Q, sub ratR n124670 zeroQ ≠ ratR.mul T T :=
  nonsq_of P124670 chk_124670 pos_124670 false tK rfl 1 TransStep2.one_ne (fun _ h => tK_ne' tK rfl h) _ en0

theorem hm0_124670 : ∀ T : Q, sub ratR (negQ n124670) zeroQ ≠ ratR.mul T T :=
  nonsq_of P124670 chk_124670 pos_124670 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ em0

theorem tr124670 : TorRel n124670 P124670 td124670 where
  r01a := rfl
  r01b := rfl
  r02a := rfl
  r02b := rfl
  r12a := rfl
  r12b := rfl

theorem n_ne : n124670 ≠ zeroQ :=
  normQ_ne_zero one_pos' (fun h => Nat.noConfusion (Int.ofNat.inj h))

theorem H124670 : Hyp n124670 P124670 td124670 :=
  ⟨chk_124670, pos_124670, tr124670, n_ne, h0n_124670, hn0_124670, hm0_124670⟩

end Tor124670

#print axioms Tor124670.negQ_n
#print axioms Tor124670.e0n
#print axioms Tor124670.e0m
#print axioms Tor124670.en0
#print axioms Tor124670.enm
#print axioms Tor124670.em0
#print axioms Tor124670.emn
#print axioms Tor124670.chk_124670
#print axioms Tor124670.pos_124670
#print axioms Tor124670.tK_ne'
#print axioms Tor124670.h0n_124670
#print axioms Tor124670.hn0_124670
#print axioms Tor124670.hm0_124670
#print axioms Tor124670.tr124670
#print axioms Tor124670.n_ne
#print axioms Tor124670.H124670

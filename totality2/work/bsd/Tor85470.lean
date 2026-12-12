/-
  bsd/Tor85470.lean — T39 (goal G289f-4h-5g, first piece): the torsion data StepN.TorData, the relations
  PtClsN2.TorRel and the hypotheses Rank3FinalN.Hyp for E_n, n = 85470, ps = [2, 3, 5, 7, 11, 37] (as bsd/TorGen,
  bsd/TorGen2 for n = 42486), all by rfl.
    td85470, tr85470, h0n_85470, hn0_85470, hm0_85470, H85470
  Lean 4 core plus bsd/TorGen, bsd/Rank3FinalN, bsd/QModelZ.
-/
import bsd.TorGen
import bsd.Rank3FinalN
import bsd.QModelZ

namespace Tor85470
open DetChain LibRing LibRat LibInt QModel QCls B5S SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN QModelZ TorGen

def n85470 : Q := nz 85470
def tK : List Bool := [true, true, true, true, true, true]
def fK : List Bool := [false, true, true, true, true, true]
def P85470 : List Nat := [2, 3, 5, 7, 11, 37]

theorem negQ_n : negQ n85470 = normQ (-85470) 1 one_pos' := negQ_nz 85470

theorem e0n : sub ratR zeroQ n85470 = castQ (clsL true P85470 tK * (1 * 1)) := cvalI 0 85470 _ rfl
theorem e0m : sub ratR zeroQ (negQ n85470) = castQ (clsL false P85470 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 0 (-85470) _ rfl
theorem en0 : sub ratR n85470 zeroQ = castQ (clsL false P85470 tK * (1 * 1)) := cvalI 85470 0 _ rfl
theorem enm : sub ratR n85470 (negQ n85470) = castQ (clsL false P85470 fK * (2 * 2)) := by
  rw [negQ_n]; exact cvalI 85470 (-85470) _ rfl
theorem em0 : sub ratR (negQ n85470) zeroQ = castQ (clsL true P85470 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-85470) 0 _ rfl
theorem emn : sub ratR (negQ n85470) n85470 = castQ (clsL true P85470 fK * (2 * 2)) := by
  rw [negQ_n]; exact cvalI (-85470) 85470 _ rfl

/-- **The torsion data of E_85470.** -/
def td85470 : TorData n85470 P85470 where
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

theorem chk_85470 : chkL P85470 = true := rfl
theorem pos_85470 : posL P85470 = true := rfl

theorem tK_ne' (b : List Bool) (h : tK = b) (h' : b = zL P85470) : False :=
  Bool.noConfusion (congrArg (fun l => l.headD false) (h.trans h'))

theorem h0n_85470 : ∀ T : Q, sub ratR zeroQ n85470 ≠ ratR.mul T T :=
  nonsq_of P85470 chk_85470 pos_85470 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ e0n

theorem hn0_85470 : ∀ T : Q, sub ratR n85470 zeroQ ≠ ratR.mul T T :=
  nonsq_of P85470 chk_85470 pos_85470 false tK rfl 1 TransStep2.one_ne (fun _ h => tK_ne' tK rfl h) _ en0

theorem hm0_85470 : ∀ T : Q, sub ratR (negQ n85470) zeroQ ≠ ratR.mul T T :=
  nonsq_of P85470 chk_85470 pos_85470 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ em0

theorem tr85470 : TorRel n85470 P85470 td85470 where
  r01a := rfl
  r01b := rfl
  r02a := rfl
  r02b := rfl
  r12a := rfl
  r12b := rfl

theorem n_ne : n85470 ≠ zeroQ :=
  normQ_ne_zero one_pos' (fun h => Nat.noConfusion (Int.ofNat.inj h))

theorem H85470 : Hyp n85470 P85470 td85470 :=
  ⟨chk_85470, pos_85470, tr85470, n_ne, h0n_85470, hn0_85470, hm0_85470⟩

end Tor85470

#print axioms Tor85470.negQ_n
#print axioms Tor85470.e0n
#print axioms Tor85470.e0m
#print axioms Tor85470.en0
#print axioms Tor85470.enm
#print axioms Tor85470.em0
#print axioms Tor85470.emn
#print axioms Tor85470.chk_85470
#print axioms Tor85470.pos_85470
#print axioms Tor85470.tK_ne'
#print axioms Tor85470.h0n_85470
#print axioms Tor85470.hn0_85470
#print axioms Tor85470.hm0_85470
#print axioms Tor85470.tr85470
#print axioms Tor85470.n_ne
#print axioms Tor85470.H85470

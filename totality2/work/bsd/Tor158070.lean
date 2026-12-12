/-
  bsd/Tor158070.lean — T39 (goal G289f-4h-5g, first piece): the torsion data StepN.TorData, the relations
  PtClsN2.TorRel and the hypotheses Rank3FinalN.Hyp for E_n, n = 158070, ps = [2, 3, 5, 11, 479] (as bsd/TorGen,
  bsd/TorGen2 for n = 42486), all by rfl.
    td158070, tr158070, h0n_158070, hn0_158070, hm0_158070, H158070
  Lean 4 core plus bsd/TorGen, bsd/Rank3FinalN, bsd/QModelZ.
-/
import bsd.TorGen
import bsd.Rank3FinalN
import bsd.QModelZ

namespace Tor158070
open DetChain LibRing LibRat LibInt QModel QCls B5S SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN QModelZ TorGen

def n158070 : Q := nz 158070
def tK : List Bool := [true, true, true, true, true]
def fK : List Bool := [false, true, true, true, true]
def P158070 : List Nat := [2, 3, 5, 11, 479]

theorem negQ_n : negQ n158070 = normQ (-158070) 1 one_pos' := negQ_nz 158070

theorem e0n : sub ratR zeroQ n158070 = castQ (clsL true P158070 tK * (1 * 1)) := cvalI 0 158070 _ rfl
theorem e0m : sub ratR zeroQ (negQ n158070) = castQ (clsL false P158070 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 0 (-158070) _ rfl
theorem en0 : sub ratR n158070 zeroQ = castQ (clsL false P158070 tK * (1 * 1)) := cvalI 158070 0 _ rfl
theorem enm : sub ratR n158070 (negQ n158070) = castQ (clsL false P158070 fK * (2 * 2)) := by
  rw [negQ_n]; exact cvalI 158070 (-158070) _ rfl
theorem em0 : sub ratR (negQ n158070) zeroQ = castQ (clsL true P158070 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-158070) 0 _ rfl
theorem emn : sub ratR (negQ n158070) n158070 = castQ (clsL true P158070 fK * (2 * 2)) := by
  rw [negQ_n]; exact cvalI (-158070) 158070 _ rfl

/-- **The torsion data of E_158070.** -/
def td158070 : TorData n158070 P158070 where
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

theorem chk_158070 : chkL P158070 = true := rfl
theorem pos_158070 : posL P158070 = true := rfl

theorem tK_ne' (b : List Bool) (h : tK = b) (h' : b = zL P158070) : False :=
  Bool.noConfusion (congrArg (fun l => l.headD false) (h.trans h'))

theorem h0n_158070 : ∀ T : Q, sub ratR zeroQ n158070 ≠ ratR.mul T T :=
  nonsq_of P158070 chk_158070 pos_158070 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ e0n

theorem hn0_158070 : ∀ T : Q, sub ratR n158070 zeroQ ≠ ratR.mul T T :=
  nonsq_of P158070 chk_158070 pos_158070 false tK rfl 1 TransStep2.one_ne (fun _ h => tK_ne' tK rfl h) _ en0

theorem hm0_158070 : ∀ T : Q, sub ratR (negQ n158070) zeroQ ≠ ratR.mul T T :=
  nonsq_of P158070 chk_158070 pos_158070 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ em0

theorem tr158070 : TorRel n158070 P158070 td158070 where
  r01a := rfl
  r01b := rfl
  r02a := rfl
  r02b := rfl
  r12a := rfl
  r12b := rfl

theorem n_ne : n158070 ≠ zeroQ :=
  normQ_ne_zero one_pos' (fun h => Nat.noConfusion (Int.ofNat.inj h))

theorem H158070 : Hyp n158070 P158070 td158070 :=
  ⟨chk_158070, pos_158070, tr158070, n_ne, h0n_158070, hn0_158070, hm0_158070⟩

end Tor158070

#print axioms Tor158070.negQ_n
#print axioms Tor158070.e0n
#print axioms Tor158070.e0m
#print axioms Tor158070.en0
#print axioms Tor158070.enm
#print axioms Tor158070.em0
#print axioms Tor158070.emn
#print axioms Tor158070.chk_158070
#print axioms Tor158070.pos_158070
#print axioms Tor158070.tK_ne'
#print axioms Tor158070.h0n_158070
#print axioms Tor158070.hn0_158070
#print axioms Tor158070.hm0_158070
#print axioms Tor158070.tr158070
#print axioms Tor158070.n_ne
#print axioms Tor158070.H158070

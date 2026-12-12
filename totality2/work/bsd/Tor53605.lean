/-
  bsd/Tor53605.lean — T39 (goal G289f-4h-5g, first piece): the torsion data StepN.TorData, the relations
  PtClsN2.TorRel and the hypotheses Rank3FinalN.Hyp for E_n, n = 53605, ps = [2, 5, 71, 151] (as bsd/TorGen,
  bsd/TorGen2 for n = 42486), all by rfl.
    td53605, tr53605, h0n_53605, hn0_53605, hm0_53605, H53605
  Lean 4 core plus bsd/TorGen, bsd/Rank3FinalN, bsd/QModelZ.
-/
import bsd.TorGen
import bsd.Rank3FinalN
import bsd.QModelZ

namespace Tor53605
open DetChain LibRing LibRat LibInt QModel QCls B5S SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN QModelZ TorGen

def n53605 : Q := nz 53605
def tK : List Bool := [false, true, true, true]
def fK : List Bool := [true, true, true, true]
def P53605 : List Nat := [2, 5, 71, 151]

theorem negQ_n : negQ n53605 = normQ (-53605) 1 one_pos' := negQ_nz 53605

theorem e0n : sub ratR zeroQ n53605 = castQ (clsL true P53605 tK * (1 * 1)) := cvalI 0 53605 _ rfl
theorem e0m : sub ratR zeroQ (negQ n53605) = castQ (clsL false P53605 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 0 (-53605) _ rfl
theorem en0 : sub ratR n53605 zeroQ = castQ (clsL false P53605 tK * (1 * 1)) := cvalI 53605 0 _ rfl
theorem enm : sub ratR n53605 (negQ n53605) = castQ (clsL false P53605 fK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 53605 (-53605) _ rfl
theorem em0 : sub ratR (negQ n53605) zeroQ = castQ (clsL true P53605 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-53605) 0 _ rfl
theorem emn : sub ratR (negQ n53605) n53605 = castQ (clsL true P53605 fK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-53605) 53605 _ rfl

/-- **The torsion data of E_53605.** -/
def td53605 : TorData n53605 P53605 where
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

theorem chk_53605 : chkL P53605 = true := rfl
theorem pos_53605 : posL P53605 = true := rfl

theorem tK_ne' (b : List Bool) (h : tK = b) (h' : b = zL P53605) : False :=
  Bool.noConfusion (congrArg (fun l => l.tail.headD false) (h.trans h'))

theorem h0n_53605 : ∀ T : Q, sub ratR zeroQ n53605 ≠ ratR.mul T T :=
  nonsq_of P53605 chk_53605 pos_53605 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ e0n

theorem hn0_53605 : ∀ T : Q, sub ratR n53605 zeroQ ≠ ratR.mul T T :=
  nonsq_of P53605 chk_53605 pos_53605 false tK rfl 1 TransStep2.one_ne (fun _ h => tK_ne' tK rfl h) _ en0

theorem hm0_53605 : ∀ T : Q, sub ratR (negQ n53605) zeroQ ≠ ratR.mul T T :=
  nonsq_of P53605 chk_53605 pos_53605 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ em0

theorem tr53605 : TorRel n53605 P53605 td53605 where
  r01a := rfl
  r01b := rfl
  r02a := rfl
  r02b := rfl
  r12a := rfl
  r12b := rfl

theorem n_ne : n53605 ≠ zeroQ :=
  normQ_ne_zero one_pos' (fun h => Nat.noConfusion (Int.ofNat.inj h))

theorem H53605 : Hyp n53605 P53605 td53605 :=
  ⟨chk_53605, pos_53605, tr53605, n_ne, h0n_53605, hn0_53605, hm0_53605⟩

end Tor53605

#print axioms Tor53605.negQ_n
#print axioms Tor53605.e0n
#print axioms Tor53605.e0m
#print axioms Tor53605.en0
#print axioms Tor53605.enm
#print axioms Tor53605.em0
#print axioms Tor53605.emn
#print axioms Tor53605.chk_53605
#print axioms Tor53605.pos_53605
#print axioms Tor53605.tK_ne'
#print axioms Tor53605.h0n_53605
#print axioms Tor53605.hn0_53605
#print axioms Tor53605.hm0_53605
#print axioms Tor53605.tr53605
#print axioms Tor53605.n_ne
#print axioms Tor53605.H53605

/-
  bsd/Tor11005.lean — T39 (goal G289f-4h-5g, first piece): the torsion data StepN.TorData, the relations
  PtClsN2.TorRel and the hypotheses Rank3FinalN.Hyp for E_n, n = 11005, ps = [2, 5, 31, 71] (as bsd/TorGen,
  bsd/TorGen2 for n = 42486), all by rfl.
    td11005, tr11005, h0n_11005, hn0_11005, hm0_11005, H11005
  Lean 4 core plus bsd/TorGen, bsd/Rank3FinalN, bsd/QModelZ.
-/
import bsd.TorGen
import bsd.Rank3FinalN
import bsd.QModelZ

namespace Tor11005
open DetChain LibRing LibRat LibInt QModel QCls B5S SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN QModelZ TorGen

def n11005 : Q := nz 11005
def tK : List Bool := [false, true, true, true]
def fK : List Bool := [true, true, true, true]
def P11005 : List Nat := [2, 5, 31, 71]

theorem negQ_n : negQ n11005 = normQ (-11005) 1 one_pos' := negQ_nz 11005

theorem e0n : sub ratR zeroQ n11005 = castQ (clsL true P11005 tK * (1 * 1)) := cvalI 0 11005 _ rfl
theorem e0m : sub ratR zeroQ (negQ n11005) = castQ (clsL false P11005 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 0 (-11005) _ rfl
theorem en0 : sub ratR n11005 zeroQ = castQ (clsL false P11005 tK * (1 * 1)) := cvalI 11005 0 _ rfl
theorem enm : sub ratR n11005 (negQ n11005) = castQ (clsL false P11005 fK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 11005 (-11005) _ rfl
theorem em0 : sub ratR (negQ n11005) zeroQ = castQ (clsL true P11005 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-11005) 0 _ rfl
theorem emn : sub ratR (negQ n11005) n11005 = castQ (clsL true P11005 fK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-11005) 11005 _ rfl

/-- **The torsion data of E_11005.** -/
def td11005 : TorData n11005 P11005 where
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

theorem chk_11005 : chkL P11005 = true := rfl
theorem pos_11005 : posL P11005 = true := rfl

theorem tK_ne' (b : List Bool) (h : tK = b) (h' : b = zL P11005) : False :=
  Bool.noConfusion (congrArg (fun l => l.tail.headD false) (h.trans h'))

theorem h0n_11005 : ∀ T : Q, sub ratR zeroQ n11005 ≠ ratR.mul T T :=
  nonsq_of P11005 chk_11005 pos_11005 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ e0n

theorem hn0_11005 : ∀ T : Q, sub ratR n11005 zeroQ ≠ ratR.mul T T :=
  nonsq_of P11005 chk_11005 pos_11005 false tK rfl 1 TransStep2.one_ne (fun _ h => tK_ne' tK rfl h) _ en0

theorem hm0_11005 : ∀ T : Q, sub ratR (negQ n11005) zeroQ ≠ ratR.mul T T :=
  nonsq_of P11005 chk_11005 pos_11005 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ em0

theorem tr11005 : TorRel n11005 P11005 td11005 where
  r01a := rfl
  r01b := rfl
  r02a := rfl
  r02b := rfl
  r12a := rfl
  r12b := rfl

theorem n_ne : n11005 ≠ zeroQ :=
  normQ_ne_zero one_pos' (fun h => Nat.noConfusion (Int.ofNat.inj h))

theorem H11005 : Hyp n11005 P11005 td11005 :=
  ⟨chk_11005, pos_11005, tr11005, n_ne, h0n_11005, hn0_11005, hm0_11005⟩

end Tor11005

#print axioms Tor11005.negQ_n
#print axioms Tor11005.e0n
#print axioms Tor11005.e0m
#print axioms Tor11005.en0
#print axioms Tor11005.enm
#print axioms Tor11005.em0
#print axioms Tor11005.emn
#print axioms Tor11005.chk_11005
#print axioms Tor11005.pos_11005
#print axioms Tor11005.tK_ne'
#print axioms Tor11005.h0n_11005
#print axioms Tor11005.hn0_11005
#print axioms Tor11005.hm0_11005
#print axioms Tor11005.tr11005
#print axioms Tor11005.n_ne
#print axioms Tor11005.H11005

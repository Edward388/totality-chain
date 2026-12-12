/-
  bsd/Tor11029.lean — T39 (goal G289f-4h-5g, first piece): the torsion data StepN.TorData, the relations
  PtClsN2.TorRel and the hypotheses Rank3FinalN.Hyp for E_n, n = 11029, ps = [2, 41, 269] (as bsd/TorGen,
  bsd/TorGen2 for n = 42486), all by rfl.
    td11029, tr11029, h0n_11029, hn0_11029, hm0_11029, H11029
  Lean 4 core plus bsd/TorGen, bsd/Rank3FinalN, bsd/QModelZ.
-/
import bsd.TorGen
import bsd.Rank3FinalN
import bsd.QModelZ

namespace Tor11029
open DetChain LibRing LibRat LibInt QModel QCls B5S SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN QModelZ TorGen

def n11029 : Q := nz 11029
def tK : List Bool := [false, true, true]
def fK : List Bool := [true, true, true]
def P11029 : List Nat := [2, 41, 269]

theorem negQ_n : negQ n11029 = normQ (-11029) 1 one_pos' := negQ_nz 11029

theorem e0n : sub ratR zeroQ n11029 = castQ (clsL true P11029 tK * (1 * 1)) := cvalI 0 11029 _ rfl
theorem e0m : sub ratR zeroQ (negQ n11029) = castQ (clsL false P11029 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 0 (-11029) _ rfl
theorem en0 : sub ratR n11029 zeroQ = castQ (clsL false P11029 tK * (1 * 1)) := cvalI 11029 0 _ rfl
theorem enm : sub ratR n11029 (negQ n11029) = castQ (clsL false P11029 fK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 11029 (-11029) _ rfl
theorem em0 : sub ratR (negQ n11029) zeroQ = castQ (clsL true P11029 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-11029) 0 _ rfl
theorem emn : sub ratR (negQ n11029) n11029 = castQ (clsL true P11029 fK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-11029) 11029 _ rfl

/-- **The torsion data of E_11029.** -/
def td11029 : TorData n11029 P11029 where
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

theorem chk_11029 : chkL P11029 = true := rfl
theorem pos_11029 : posL P11029 = true := rfl

theorem tK_ne' (b : List Bool) (h : tK = b) (h' : b = zL P11029) : False :=
  Bool.noConfusion (congrArg (fun l => l.tail.headD false) (h.trans h'))

theorem h0n_11029 : ∀ T : Q, sub ratR zeroQ n11029 ≠ ratR.mul T T :=
  nonsq_of P11029 chk_11029 pos_11029 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ e0n

theorem hn0_11029 : ∀ T : Q, sub ratR n11029 zeroQ ≠ ratR.mul T T :=
  nonsq_of P11029 chk_11029 pos_11029 false tK rfl 1 TransStep2.one_ne (fun _ h => tK_ne' tK rfl h) _ en0

theorem hm0_11029 : ∀ T : Q, sub ratR (negQ n11029) zeroQ ≠ ratR.mul T T :=
  nonsq_of P11029 chk_11029 pos_11029 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ em0

theorem tr11029 : TorRel n11029 P11029 td11029 where
  r01a := rfl
  r01b := rfl
  r02a := rfl
  r02b := rfl
  r12a := rfl
  r12b := rfl

theorem n_ne : n11029 ≠ zeroQ :=
  normQ_ne_zero one_pos' (fun h => Nat.noConfusion (Int.ofNat.inj h))

theorem H11029 : Hyp n11029 P11029 td11029 :=
  ⟨chk_11029, pos_11029, tr11029, n_ne, h0n_11029, hn0_11029, hm0_11029⟩

end Tor11029

#print axioms Tor11029.negQ_n
#print axioms Tor11029.e0n
#print axioms Tor11029.e0m
#print axioms Tor11029.en0
#print axioms Tor11029.enm
#print axioms Tor11029.em0
#print axioms Tor11029.emn
#print axioms Tor11029.chk_11029
#print axioms Tor11029.pos_11029
#print axioms Tor11029.tK_ne'
#print axioms Tor11029.h0n_11029
#print axioms Tor11029.hn0_11029
#print axioms Tor11029.hm0_11029
#print axioms Tor11029.tr11029
#print axioms Tor11029.n_ne
#print axioms Tor11029.H11029

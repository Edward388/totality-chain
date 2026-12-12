/-
  bsd/Tor67606.lean — T39 (goal G289f-4h-5g, first piece): the torsion data StepN.TorData, the relations
  PtClsN2.TorRel and the hypotheses Rank3FinalN.Hyp for E_n, n = 67606, ps = [2, 7, 11, 439] (as bsd/TorGen,
  bsd/TorGen2 for n = 42486), all by rfl.
    td67606, tr67606, h0n_67606, hn0_67606, hm0_67606, H67606
  Lean 4 core plus bsd/TorGen, bsd/Rank3FinalN, bsd/QModelZ.
-/
import bsd.TorGen
import bsd.Rank3FinalN
import bsd.QModelZ

namespace Tor67606
open DetChain LibRing LibRat LibInt QModel QCls B5S SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN QModelZ TorGen

def n67606 : Q := nz 67606
def tK : List Bool := [true, true, true, true]
def fK : List Bool := [false, true, true, true]
def P67606 : List Nat := [2, 7, 11, 439]

theorem negQ_n : negQ n67606 = normQ (-67606) 1 one_pos' := negQ_nz 67606

theorem e0n : sub ratR zeroQ n67606 = castQ (clsL true P67606 tK * (1 * 1)) := cvalI 0 67606 _ rfl
theorem e0m : sub ratR zeroQ (negQ n67606) = castQ (clsL false P67606 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 0 (-67606) _ rfl
theorem en0 : sub ratR n67606 zeroQ = castQ (clsL false P67606 tK * (1 * 1)) := cvalI 67606 0 _ rfl
theorem enm : sub ratR n67606 (negQ n67606) = castQ (clsL false P67606 fK * (2 * 2)) := by
  rw [negQ_n]; exact cvalI 67606 (-67606) _ rfl
theorem em0 : sub ratR (negQ n67606) zeroQ = castQ (clsL true P67606 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-67606) 0 _ rfl
theorem emn : sub ratR (negQ n67606) n67606 = castQ (clsL true P67606 fK * (2 * 2)) := by
  rw [negQ_n]; exact cvalI (-67606) 67606 _ rfl

/-- **The torsion data of E_67606.** -/
def td67606 : TorData n67606 P67606 where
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

theorem chk_67606 : chkL P67606 = true := rfl
theorem pos_67606 : posL P67606 = true := rfl

theorem tK_ne' (b : List Bool) (h : tK = b) (h' : b = zL P67606) : False :=
  Bool.noConfusion (congrArg (fun l => l.headD false) (h.trans h'))

theorem h0n_67606 : ∀ T : Q, sub ratR zeroQ n67606 ≠ ratR.mul T T :=
  nonsq_of P67606 chk_67606 pos_67606 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ e0n

theorem hn0_67606 : ∀ T : Q, sub ratR n67606 zeroQ ≠ ratR.mul T T :=
  nonsq_of P67606 chk_67606 pos_67606 false tK rfl 1 TransStep2.one_ne (fun _ h => tK_ne' tK rfl h) _ en0

theorem hm0_67606 : ∀ T : Q, sub ratR (negQ n67606) zeroQ ≠ ratR.mul T T :=
  nonsq_of P67606 chk_67606 pos_67606 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ em0

theorem tr67606 : TorRel n67606 P67606 td67606 where
  r01a := rfl
  r01b := rfl
  r02a := rfl
  r02b := rfl
  r12a := rfl
  r12b := rfl

theorem n_ne : n67606 ≠ zeroQ :=
  normQ_ne_zero one_pos' (fun h => Nat.noConfusion (Int.ofNat.inj h))

theorem H67606 : Hyp n67606 P67606 td67606 :=
  ⟨chk_67606, pos_67606, tr67606, n_ne, h0n_67606, hn0_67606, hm0_67606⟩

end Tor67606

#print axioms Tor67606.negQ_n
#print axioms Tor67606.e0n
#print axioms Tor67606.e0m
#print axioms Tor67606.en0
#print axioms Tor67606.enm
#print axioms Tor67606.em0
#print axioms Tor67606.emn
#print axioms Tor67606.chk_67606
#print axioms Tor67606.pos_67606
#print axioms Tor67606.tK_ne'
#print axioms Tor67606.h0n_67606
#print axioms Tor67606.hn0_67606
#print axioms Tor67606.hm0_67606
#print axioms Tor67606.tr67606
#print axioms Tor67606.n_ne
#print axioms Tor67606.H67606

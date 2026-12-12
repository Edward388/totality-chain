/-
  bsd/Tor58695.lean — T39 (goal G289f-4h-5g, first piece): the torsion data StepN.TorData, the relations
  PtClsN2.TorRel and the hypotheses Rank3FinalN.Hyp for E_n, n = 58695, ps = [2, 3, 5, 7, 13, 43] (as bsd/TorGen,
  bsd/TorGen2 for n = 42486), all by rfl.
    td58695, tr58695, h0n_58695, hn0_58695, hm0_58695, H58695
  Lean 4 core plus bsd/TorGen, bsd/Rank3FinalN, bsd/QModelZ.
-/
import bsd.TorGen
import bsd.Rank3FinalN
import bsd.QModelZ

namespace Tor58695
open DetChain LibRing LibRat LibInt QModel QCls B5S SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN QModelZ TorGen

def n58695 : Q := nz 58695
def tK : List Bool := [false, true, true, true, true, true]
def fK : List Bool := [true, true, true, true, true, true]
def P58695 : List Nat := [2, 3, 5, 7, 13, 43]

theorem negQ_n : negQ n58695 = normQ (-58695) 1 one_pos' := negQ_nz 58695

theorem e0n : sub ratR zeroQ n58695 = castQ (clsL true P58695 tK * (1 * 1)) := cvalI 0 58695 _ rfl
theorem e0m : sub ratR zeroQ (negQ n58695) = castQ (clsL false P58695 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 0 (-58695) _ rfl
theorem en0 : sub ratR n58695 zeroQ = castQ (clsL false P58695 tK * (1 * 1)) := cvalI 58695 0 _ rfl
theorem enm : sub ratR n58695 (negQ n58695) = castQ (clsL false P58695 fK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 58695 (-58695) _ rfl
theorem em0 : sub ratR (negQ n58695) zeroQ = castQ (clsL true P58695 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-58695) 0 _ rfl
theorem emn : sub ratR (negQ n58695) n58695 = castQ (clsL true P58695 fK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-58695) 58695 _ rfl

/-- **The torsion data of E_58695.** -/
def td58695 : TorData n58695 P58695 where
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

theorem chk_58695 : chkL P58695 = true := rfl
theorem pos_58695 : posL P58695 = true := rfl

theorem tK_ne' (b : List Bool) (h : tK = b) (h' : b = zL P58695) : False :=
  Bool.noConfusion (congrArg (fun l => l.tail.headD false) (h.trans h'))

theorem h0n_58695 : ∀ T : Q, sub ratR zeroQ n58695 ≠ ratR.mul T T :=
  nonsq_of P58695 chk_58695 pos_58695 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ e0n

theorem hn0_58695 : ∀ T : Q, sub ratR n58695 zeroQ ≠ ratR.mul T T :=
  nonsq_of P58695 chk_58695 pos_58695 false tK rfl 1 TransStep2.one_ne (fun _ h => tK_ne' tK rfl h) _ en0

theorem hm0_58695 : ∀ T : Q, sub ratR (negQ n58695) zeroQ ≠ ratR.mul T T :=
  nonsq_of P58695 chk_58695 pos_58695 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ em0

theorem tr58695 : TorRel n58695 P58695 td58695 where
  r01a := rfl
  r01b := rfl
  r02a := rfl
  r02b := rfl
  r12a := rfl
  r12b := rfl

theorem n_ne : n58695 ≠ zeroQ :=
  normQ_ne_zero one_pos' (fun h => Nat.noConfusion (Int.ofNat.inj h))

theorem H58695 : Hyp n58695 P58695 td58695 :=
  ⟨chk_58695, pos_58695, tr58695, n_ne, h0n_58695, hn0_58695, hm0_58695⟩

end Tor58695

#print axioms Tor58695.negQ_n
#print axioms Tor58695.e0n
#print axioms Tor58695.e0m
#print axioms Tor58695.en0
#print axioms Tor58695.enm
#print axioms Tor58695.em0
#print axioms Tor58695.emn
#print axioms Tor58695.chk_58695
#print axioms Tor58695.pos_58695
#print axioms Tor58695.tK_ne'
#print axioms Tor58695.h0n_58695
#print axioms Tor58695.hn0_58695
#print axioms Tor58695.hm0_58695
#print axioms Tor58695.tr58695
#print axioms Tor58695.n_ne
#print axioms Tor58695.H58695

/-
  bsd/Tor2605.lean — T39 (goal G289f-4h-5g, first piece): the torsion data StepN.TorData, the relations
  PtClsN2.TorRel and the hypotheses Rank3FinalN.Hyp for E_n, n = 2605, ps = [2, 5, 521] (as bsd/TorGen,
  bsd/TorGen2 for n = 42486), all by rfl.
    td2605, tr2605, h0n_2605, hn0_2605, hm0_2605, H2605
  Lean 4 core plus bsd/TorGen, bsd/Rank3FinalN, bsd/QModelZ.
-/
import bsd.TorGen
import bsd.Rank3FinalN
import bsd.QModelZ

namespace Tor2605
open DetChain LibRing LibRat LibInt QModel QCls B5S SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN QModelZ TorGen

def n2605 : Q := nz 2605
def tK : List Bool := [false, true, true]
def fK : List Bool := [true, true, true]
def P2605 : List Nat := [2, 5, 521]

theorem negQ_n : negQ n2605 = normQ (-2605) 1 one_pos' := negQ_nz 2605

theorem e0n : sub ratR zeroQ n2605 = castQ (clsL true P2605 tK * (1 * 1)) := cvalI 0 2605 _ rfl
theorem e0m : sub ratR zeroQ (negQ n2605) = castQ (clsL false P2605 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 0 (-2605) _ rfl
theorem en0 : sub ratR n2605 zeroQ = castQ (clsL false P2605 tK * (1 * 1)) := cvalI 2605 0 _ rfl
theorem enm : sub ratR n2605 (negQ n2605) = castQ (clsL false P2605 fK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 2605 (-2605) _ rfl
theorem em0 : sub ratR (negQ n2605) zeroQ = castQ (clsL true P2605 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-2605) 0 _ rfl
theorem emn : sub ratR (negQ n2605) n2605 = castQ (clsL true P2605 fK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-2605) 2605 _ rfl

/-- **The torsion data of E_2605.** -/
def td2605 : TorData n2605 P2605 where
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

theorem chk_2605 : chkL P2605 = true := rfl
theorem pos_2605 : posL P2605 = true := rfl

theorem tK_ne' (b : List Bool) (h : tK = b) (h' : b = zL P2605) : False :=
  Bool.noConfusion (congrArg (fun l => l.tail.headD false) (h.trans h'))

theorem h0n_2605 : ∀ T : Q, sub ratR zeroQ n2605 ≠ ratR.mul T T :=
  nonsq_of P2605 chk_2605 pos_2605 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ e0n

theorem hn0_2605 : ∀ T : Q, sub ratR n2605 zeroQ ≠ ratR.mul T T :=
  nonsq_of P2605 chk_2605 pos_2605 false tK rfl 1 TransStep2.one_ne (fun _ h => tK_ne' tK rfl h) _ en0

theorem hm0_2605 : ∀ T : Q, sub ratR (negQ n2605) zeroQ ≠ ratR.mul T T :=
  nonsq_of P2605 chk_2605 pos_2605 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ em0

theorem tr2605 : TorRel n2605 P2605 td2605 where
  r01a := rfl
  r01b := rfl
  r02a := rfl
  r02b := rfl
  r12a := rfl
  r12b := rfl

theorem n_ne : n2605 ≠ zeroQ :=
  normQ_ne_zero one_pos' (fun h => Nat.noConfusion (Int.ofNat.inj h))

theorem H2605 : Hyp n2605 P2605 td2605 :=
  ⟨chk_2605, pos_2605, tr2605, n_ne, h0n_2605, hn0_2605, hm0_2605⟩

end Tor2605

#print axioms Tor2605.negQ_n
#print axioms Tor2605.e0n
#print axioms Tor2605.e0m
#print axioms Tor2605.en0
#print axioms Tor2605.enm
#print axioms Tor2605.em0
#print axioms Tor2605.emn
#print axioms Tor2605.chk_2605
#print axioms Tor2605.pos_2605
#print axioms Tor2605.tK_ne'
#print axioms Tor2605.h0n_2605
#print axioms Tor2605.hn0_2605
#print axioms Tor2605.hm0_2605
#print axioms Tor2605.tr2605
#print axioms Tor2605.n_ne
#print axioms Tor2605.H2605

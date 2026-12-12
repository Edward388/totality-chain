/-
  bsd/Tor27613.lean — T39 (goal G289f-4h-5g, first piece): the torsion data StepN.TorData, the relations
  PtClsN2.TorRel and the hypotheses Rank3FinalN.Hyp for E_n, n = 27613, ps = [2, 53, 521] (as bsd/TorGen,
  bsd/TorGen2 for n = 42486), all by rfl.
    td27613, tr27613, h0n_27613, hn0_27613, hm0_27613, H27613
  Lean 4 core plus bsd/TorGen, bsd/Rank3FinalN, bsd/QModelZ.
-/
import bsd.TorGen
import bsd.Rank3FinalN
import bsd.QModelZ

namespace Tor27613
open DetChain LibRing LibRat LibInt QModel QCls B5S SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN QModelZ TorGen

def n27613 : Q := nz 27613
def tK : List Bool := [false, true, true]
def fK : List Bool := [true, true, true]
def P27613 : List Nat := [2, 53, 521]

theorem negQ_n : negQ n27613 = normQ (-27613) 1 one_pos' := negQ_nz 27613

theorem e0n : sub ratR zeroQ n27613 = castQ (clsL true P27613 tK * (1 * 1)) := cvalI 0 27613 _ rfl
theorem e0m : sub ratR zeroQ (negQ n27613) = castQ (clsL false P27613 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 0 (-27613) _ rfl
theorem en0 : sub ratR n27613 zeroQ = castQ (clsL false P27613 tK * (1 * 1)) := cvalI 27613 0 _ rfl
theorem enm : sub ratR n27613 (negQ n27613) = castQ (clsL false P27613 fK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 27613 (-27613) _ rfl
theorem em0 : sub ratR (negQ n27613) zeroQ = castQ (clsL true P27613 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-27613) 0 _ rfl
theorem emn : sub ratR (negQ n27613) n27613 = castQ (clsL true P27613 fK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-27613) 27613 _ rfl

/-- **The torsion data of E_27613.** -/
def td27613 : TorData n27613 P27613 where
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

theorem chk_27613 : chkL P27613 = true := rfl
theorem pos_27613 : posL P27613 = true := rfl

theorem tK_ne' (b : List Bool) (h : tK = b) (h' : b = zL P27613) : False :=
  Bool.noConfusion (congrArg (fun l => l.tail.headD false) (h.trans h'))

theorem h0n_27613 : ∀ T : Q, sub ratR zeroQ n27613 ≠ ratR.mul T T :=
  nonsq_of P27613 chk_27613 pos_27613 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ e0n

theorem hn0_27613 : ∀ T : Q, sub ratR n27613 zeroQ ≠ ratR.mul T T :=
  nonsq_of P27613 chk_27613 pos_27613 false tK rfl 1 TransStep2.one_ne (fun _ h => tK_ne' tK rfl h) _ en0

theorem hm0_27613 : ∀ T : Q, sub ratR (negQ n27613) zeroQ ≠ ratR.mul T T :=
  nonsq_of P27613 chk_27613 pos_27613 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ em0

theorem tr27613 : TorRel n27613 P27613 td27613 where
  r01a := rfl
  r01b := rfl
  r02a := rfl
  r02b := rfl
  r12a := rfl
  r12b := rfl

theorem n_ne : n27613 ≠ zeroQ :=
  normQ_ne_zero one_pos' (fun h => Nat.noConfusion (Int.ofNat.inj h))

theorem H27613 : Hyp n27613 P27613 td27613 :=
  ⟨chk_27613, pos_27613, tr27613, n_ne, h0n_27613, hn0_27613, hm0_27613⟩

end Tor27613

#print axioms Tor27613.negQ_n
#print axioms Tor27613.e0n
#print axioms Tor27613.e0m
#print axioms Tor27613.en0
#print axioms Tor27613.enm
#print axioms Tor27613.em0
#print axioms Tor27613.emn
#print axioms Tor27613.chk_27613
#print axioms Tor27613.pos_27613
#print axioms Tor27613.tK_ne'
#print axioms Tor27613.h0n_27613
#print axioms Tor27613.hn0_27613
#print axioms Tor27613.hm0_27613
#print axioms Tor27613.tr27613
#print axioms Tor27613.n_ne
#print axioms Tor27613.H27613

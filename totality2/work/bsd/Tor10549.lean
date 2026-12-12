/-
  bsd/Tor10549.lean — T39 (goal G289f-4h-5g, first piece): the torsion data StepN.TorData, the relations
  PtClsN2.TorRel and the hypotheses Rank3FinalN.Hyp for E_n, n = 10549, ps = [2, 7, 11, 137] (as bsd/TorGen,
  bsd/TorGen2 for n = 42486), all by rfl.
    td10549, tr10549, h0n_10549, hn0_10549, hm0_10549, H10549
  Lean 4 core plus bsd/TorGen, bsd/Rank3FinalN, bsd/QModelZ.
-/
import bsd.TorGen
import bsd.Rank3FinalN
import bsd.QModelZ

namespace Tor10549
open DetChain LibRing LibRat LibInt QModel QCls B5S SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN QModelZ TorGen

def n10549 : Q := nz 10549
def tK : List Bool := [false, true, true, true]
def fK : List Bool := [true, true, true, true]
def P10549 : List Nat := [2, 7, 11, 137]

theorem negQ_n : negQ n10549 = normQ (-10549) 1 one_pos' := negQ_nz 10549

theorem e0n : sub ratR zeroQ n10549 = castQ (clsL true P10549 tK * (1 * 1)) := cvalI 0 10549 _ rfl
theorem e0m : sub ratR zeroQ (negQ n10549) = castQ (clsL false P10549 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 0 (-10549) _ rfl
theorem en0 : sub ratR n10549 zeroQ = castQ (clsL false P10549 tK * (1 * 1)) := cvalI 10549 0 _ rfl
theorem enm : sub ratR n10549 (negQ n10549) = castQ (clsL false P10549 fK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 10549 (-10549) _ rfl
theorem em0 : sub ratR (negQ n10549) zeroQ = castQ (clsL true P10549 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-10549) 0 _ rfl
theorem emn : sub ratR (negQ n10549) n10549 = castQ (clsL true P10549 fK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-10549) 10549 _ rfl

/-- **The torsion data of E_10549.** -/
def td10549 : TorData n10549 P10549 where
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

theorem chk_10549 : chkL P10549 = true := rfl
theorem pos_10549 : posL P10549 = true := rfl

theorem tK_ne' (b : List Bool) (h : tK = b) (h' : b = zL P10549) : False :=
  Bool.noConfusion (congrArg (fun l => l.tail.headD false) (h.trans h'))

theorem h0n_10549 : ∀ T : Q, sub ratR zeroQ n10549 ≠ ratR.mul T T :=
  nonsq_of P10549 chk_10549 pos_10549 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ e0n

theorem hn0_10549 : ∀ T : Q, sub ratR n10549 zeroQ ≠ ratR.mul T T :=
  nonsq_of P10549 chk_10549 pos_10549 false tK rfl 1 TransStep2.one_ne (fun _ h => tK_ne' tK rfl h) _ en0

theorem hm0_10549 : ∀ T : Q, sub ratR (negQ n10549) zeroQ ≠ ratR.mul T T :=
  nonsq_of P10549 chk_10549 pos_10549 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ em0

theorem tr10549 : TorRel n10549 P10549 td10549 where
  r01a := rfl
  r01b := rfl
  r02a := rfl
  r02b := rfl
  r12a := rfl
  r12b := rfl

theorem n_ne : n10549 ≠ zeroQ :=
  normQ_ne_zero one_pos' (fun h => Nat.noConfusion (Int.ofNat.inj h))

theorem H10549 : Hyp n10549 P10549 td10549 :=
  ⟨chk_10549, pos_10549, tr10549, n_ne, h0n_10549, hn0_10549, hm0_10549⟩

end Tor10549

#print axioms Tor10549.negQ_n
#print axioms Tor10549.e0n
#print axioms Tor10549.e0m
#print axioms Tor10549.en0
#print axioms Tor10549.enm
#print axioms Tor10549.em0
#print axioms Tor10549.emn
#print axioms Tor10549.chk_10549
#print axioms Tor10549.pos_10549
#print axioms Tor10549.tK_ne'
#print axioms Tor10549.h0n_10549
#print axioms Tor10549.hn0_10549
#print axioms Tor10549.hm0_10549
#print axioms Tor10549.tr10549
#print axioms Tor10549.n_ne
#print axioms Tor10549.H10549

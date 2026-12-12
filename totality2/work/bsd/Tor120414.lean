/-
  bsd/Tor120414.lean — T39 (goal G289f-4h-5g, first piece): the torsion data StepN.TorData, the relations
  PtClsN2.TorRel and the hypotheses Rank3FinalN.Hyp for E_n, n = 120414, ps = [2, 3, 7, 47, 61] (as bsd/TorGen,
  bsd/TorGen2 for n = 42486), all by rfl.
    td120414, tr120414, h0n_120414, hn0_120414, hm0_120414, H120414
  Lean 4 core plus bsd/TorGen, bsd/Rank3FinalN, bsd/QModelZ.
-/
import bsd.TorGen
import bsd.Rank3FinalN
import bsd.QModelZ

namespace Tor120414
open DetChain LibRing LibRat LibInt QModel QCls B5S SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN QModelZ TorGen

def n120414 : Q := nz 120414
def tK : List Bool := [true, true, true, true, true]
def fK : List Bool := [false, true, true, true, true]
def P120414 : List Nat := [2, 3, 7, 47, 61]

theorem negQ_n : negQ n120414 = normQ (-120414) 1 one_pos' := negQ_nz 120414

theorem e0n : sub ratR zeroQ n120414 = castQ (clsL true P120414 tK * (1 * 1)) := cvalI 0 120414 _ rfl
theorem e0m : sub ratR zeroQ (negQ n120414) = castQ (clsL false P120414 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 0 (-120414) _ rfl
theorem en0 : sub ratR n120414 zeroQ = castQ (clsL false P120414 tK * (1 * 1)) := cvalI 120414 0 _ rfl
theorem enm : sub ratR n120414 (negQ n120414) = castQ (clsL false P120414 fK * (2 * 2)) := by
  rw [negQ_n]; exact cvalI 120414 (-120414) _ rfl
theorem em0 : sub ratR (negQ n120414) zeroQ = castQ (clsL true P120414 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-120414) 0 _ rfl
theorem emn : sub ratR (negQ n120414) n120414 = castQ (clsL true P120414 fK * (2 * 2)) := by
  rw [negQ_n]; exact cvalI (-120414) 120414 _ rfl

/-- **The torsion data of E_120414.** -/
def td120414 : TorData n120414 P120414 where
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

theorem chk_120414 : chkL P120414 = true := rfl
theorem pos_120414 : posL P120414 = true := rfl

theorem tK_ne' (b : List Bool) (h : tK = b) (h' : b = zL P120414) : False :=
  Bool.noConfusion (congrArg (fun l => l.headD false) (h.trans h'))

theorem h0n_120414 : ∀ T : Q, sub ratR zeroQ n120414 ≠ ratR.mul T T :=
  nonsq_of P120414 chk_120414 pos_120414 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ e0n

theorem hn0_120414 : ∀ T : Q, sub ratR n120414 zeroQ ≠ ratR.mul T T :=
  nonsq_of P120414 chk_120414 pos_120414 false tK rfl 1 TransStep2.one_ne (fun _ h => tK_ne' tK rfl h) _ en0

theorem hm0_120414 : ∀ T : Q, sub ratR (negQ n120414) zeroQ ≠ ratR.mul T T :=
  nonsq_of P120414 chk_120414 pos_120414 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ em0

theorem tr120414 : TorRel n120414 P120414 td120414 where
  r01a := rfl
  r01b := rfl
  r02a := rfl
  r02b := rfl
  r12a := rfl
  r12b := rfl

theorem n_ne : n120414 ≠ zeroQ :=
  normQ_ne_zero one_pos' (fun h => Nat.noConfusion (Int.ofNat.inj h))

theorem H120414 : Hyp n120414 P120414 td120414 :=
  ⟨chk_120414, pos_120414, tr120414, n_ne, h0n_120414, hn0_120414, hm0_120414⟩

end Tor120414

#print axioms Tor120414.negQ_n
#print axioms Tor120414.e0n
#print axioms Tor120414.e0m
#print axioms Tor120414.en0
#print axioms Tor120414.enm
#print axioms Tor120414.em0
#print axioms Tor120414.emn
#print axioms Tor120414.chk_120414
#print axioms Tor120414.pos_120414
#print axioms Tor120414.tK_ne'
#print axioms Tor120414.h0n_120414
#print axioms Tor120414.hn0_120414
#print axioms Tor120414.hm0_120414
#print axioms Tor120414.tr120414
#print axioms Tor120414.n_ne
#print axioms Tor120414.H120414

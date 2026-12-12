/-
  bsd/Tor120694.lean — T39 (goal G289f-4h-5g, first piece): the torsion data StepN.TorData, the relations
  PtClsN2.TorRel and the hypotheses Rank3FinalN.Hyp for E_n, n = 120694, ps = [2, 7, 37, 233] (as bsd/TorGen,
  bsd/TorGen2 for n = 42486), all by rfl.
    td120694, tr120694, h0n_120694, hn0_120694, hm0_120694, H120694
  Lean 4 core plus bsd/TorGen, bsd/Rank3FinalN, bsd/QModelZ.
-/
import bsd.TorGen
import bsd.Rank3FinalN
import bsd.QModelZ

namespace Tor120694
open DetChain LibRing LibRat LibInt QModel QCls B5S SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN QModelZ TorGen

def n120694 : Q := nz 120694
def tK : List Bool := [true, true, true, true]
def fK : List Bool := [false, true, true, true]
def P120694 : List Nat := [2, 7, 37, 233]

theorem negQ_n : negQ n120694 = normQ (-120694) 1 one_pos' := negQ_nz 120694

theorem e0n : sub ratR zeroQ n120694 = castQ (clsL true P120694 tK * (1 * 1)) := cvalI 0 120694 _ rfl
theorem e0m : sub ratR zeroQ (negQ n120694) = castQ (clsL false P120694 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 0 (-120694) _ rfl
theorem en0 : sub ratR n120694 zeroQ = castQ (clsL false P120694 tK * (1 * 1)) := cvalI 120694 0 _ rfl
theorem enm : sub ratR n120694 (negQ n120694) = castQ (clsL false P120694 fK * (2 * 2)) := by
  rw [negQ_n]; exact cvalI 120694 (-120694) _ rfl
theorem em0 : sub ratR (negQ n120694) zeroQ = castQ (clsL true P120694 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-120694) 0 _ rfl
theorem emn : sub ratR (negQ n120694) n120694 = castQ (clsL true P120694 fK * (2 * 2)) := by
  rw [negQ_n]; exact cvalI (-120694) 120694 _ rfl

/-- **The torsion data of E_120694.** -/
def td120694 : TorData n120694 P120694 where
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

theorem chk_120694 : chkL P120694 = true := rfl
theorem pos_120694 : posL P120694 = true := rfl

theorem tK_ne' (b : List Bool) (h : tK = b) (h' : b = zL P120694) : False :=
  Bool.noConfusion (congrArg (fun l => l.headD false) (h.trans h'))

theorem h0n_120694 : ∀ T : Q, sub ratR zeroQ n120694 ≠ ratR.mul T T :=
  nonsq_of P120694 chk_120694 pos_120694 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ e0n

theorem hn0_120694 : ∀ T : Q, sub ratR n120694 zeroQ ≠ ratR.mul T T :=
  nonsq_of P120694 chk_120694 pos_120694 false tK rfl 1 TransStep2.one_ne (fun _ h => tK_ne' tK rfl h) _ en0

theorem hm0_120694 : ∀ T : Q, sub ratR (negQ n120694) zeroQ ≠ ratR.mul T T :=
  nonsq_of P120694 chk_120694 pos_120694 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ em0

theorem tr120694 : TorRel n120694 P120694 td120694 where
  r01a := rfl
  r01b := rfl
  r02a := rfl
  r02b := rfl
  r12a := rfl
  r12b := rfl

theorem n_ne : n120694 ≠ zeroQ :=
  normQ_ne_zero one_pos' (fun h => Nat.noConfusion (Int.ofNat.inj h))

theorem H120694 : Hyp n120694 P120694 td120694 :=
  ⟨chk_120694, pos_120694, tr120694, n_ne, h0n_120694, hn0_120694, hm0_120694⟩

end Tor120694

#print axioms Tor120694.negQ_n
#print axioms Tor120694.e0n
#print axioms Tor120694.e0m
#print axioms Tor120694.en0
#print axioms Tor120694.enm
#print axioms Tor120694.em0
#print axioms Tor120694.emn
#print axioms Tor120694.chk_120694
#print axioms Tor120694.pos_120694
#print axioms Tor120694.tK_ne'
#print axioms Tor120694.h0n_120694
#print axioms Tor120694.hn0_120694
#print axioms Tor120694.hm0_120694
#print axioms Tor120694.tr120694
#print axioms Tor120694.n_ne
#print axioms Tor120694.H120694

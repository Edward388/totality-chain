/-
  bsd/Tor94655.lean — T39 (goal G289f-4h-5g, first piece): the torsion data StepN.TorData, the relations
  PtClsN2.TorRel and the hypotheses Rank3FinalN.Hyp for E_n, n = 94655, ps = [2, 5, 11, 1721] (as bsd/TorGen,
  bsd/TorGen2 for n = 42486), all by rfl.
    td94655, tr94655, h0n_94655, hn0_94655, hm0_94655, H94655
  Lean 4 core plus bsd/TorGen, bsd/Rank3FinalN, bsd/QModelZ.
-/
import bsd.TorGen
import bsd.Rank3FinalN
import bsd.QModelZ

namespace Tor94655
open DetChain LibRing LibRat LibInt QModel QCls B5S SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN QModelZ TorGen

def n94655 : Q := nz 94655
def tK : List Bool := [false, true, true, true]
def fK : List Bool := [true, true, true, true]
def P94655 : List Nat := [2, 5, 11, 1721]

theorem negQ_n : negQ n94655 = normQ (-94655) 1 one_pos' := negQ_nz 94655

theorem e0n : sub ratR zeroQ n94655 = castQ (clsL true P94655 tK * (1 * 1)) := cvalI 0 94655 _ rfl
theorem e0m : sub ratR zeroQ (negQ n94655) = castQ (clsL false P94655 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 0 (-94655) _ rfl
theorem en0 : sub ratR n94655 zeroQ = castQ (clsL false P94655 tK * (1 * 1)) := cvalI 94655 0 _ rfl
theorem enm : sub ratR n94655 (negQ n94655) = castQ (clsL false P94655 fK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 94655 (-94655) _ rfl
theorem em0 : sub ratR (negQ n94655) zeroQ = castQ (clsL true P94655 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-94655) 0 _ rfl
theorem emn : sub ratR (negQ n94655) n94655 = castQ (clsL true P94655 fK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-94655) 94655 _ rfl

/-- **The torsion data of E_94655.** -/
def td94655 : TorData n94655 P94655 where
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

theorem chk_94655 : chkL P94655 = true := rfl
theorem pos_94655 : posL P94655 = true := rfl

theorem tK_ne' (b : List Bool) (h : tK = b) (h' : b = zL P94655) : False :=
  Bool.noConfusion (congrArg (fun l => l.tail.headD false) (h.trans h'))

theorem h0n_94655 : ∀ T : Q, sub ratR zeroQ n94655 ≠ ratR.mul T T :=
  nonsq_of P94655 chk_94655 pos_94655 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ e0n

theorem hn0_94655 : ∀ T : Q, sub ratR n94655 zeroQ ≠ ratR.mul T T :=
  nonsq_of P94655 chk_94655 pos_94655 false tK rfl 1 TransStep2.one_ne (fun _ h => tK_ne' tK rfl h) _ en0

theorem hm0_94655 : ∀ T : Q, sub ratR (negQ n94655) zeroQ ≠ ratR.mul T T :=
  nonsq_of P94655 chk_94655 pos_94655 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ em0

theorem tr94655 : TorRel n94655 P94655 td94655 where
  r01a := rfl
  r01b := rfl
  r02a := rfl
  r02b := rfl
  r12a := rfl
  r12b := rfl

theorem n_ne : n94655 ≠ zeroQ :=
  normQ_ne_zero one_pos' (fun h => Nat.noConfusion (Int.ofNat.inj h))

theorem H94655 : Hyp n94655 P94655 td94655 :=
  ⟨chk_94655, pos_94655, tr94655, n_ne, h0n_94655, hn0_94655, hm0_94655⟩

end Tor94655

#print axioms Tor94655.negQ_n
#print axioms Tor94655.e0n
#print axioms Tor94655.e0m
#print axioms Tor94655.en0
#print axioms Tor94655.enm
#print axioms Tor94655.em0
#print axioms Tor94655.emn
#print axioms Tor94655.chk_94655
#print axioms Tor94655.pos_94655
#print axioms Tor94655.tK_ne'
#print axioms Tor94655.h0n_94655
#print axioms Tor94655.hn0_94655
#print axioms Tor94655.hm0_94655
#print axioms Tor94655.tr94655
#print axioms Tor94655.n_ne
#print axioms Tor94655.H94655

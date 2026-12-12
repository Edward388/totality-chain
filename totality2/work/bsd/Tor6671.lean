/-
  bsd/Tor6671.lean — T39 (goal G289f-4h-5g, first piece): the torsion data StepN.TorData, the relations
  PtClsN2.TorRel and the hypotheses Rank3FinalN.Hyp for E_n, n = 6671, ps = [2, 7, 953] (as bsd/TorGen,
  bsd/TorGen2 for n = 42486), all by rfl.
    td6671, tr6671, h0n_6671, hn0_6671, hm0_6671, H6671
  Lean 4 core plus bsd/TorGen, bsd/Rank3FinalN, bsd/QModelZ.
-/
import bsd.TorGen
import bsd.Rank3FinalN
import bsd.QModelZ

namespace Tor6671
open DetChain LibRing LibRat LibInt QModel QCls B5S SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN QModelZ TorGen

def n6671 : Q := nz 6671
def tK : List Bool := [false, true, true]
def fK : List Bool := [true, true, true]
def P6671 : List Nat := [2, 7, 953]

theorem negQ_n : negQ n6671 = normQ (-6671) 1 one_pos' := negQ_nz 6671

theorem e0n : sub ratR zeroQ n6671 = castQ (clsL true P6671 tK * (1 * 1)) := cvalI 0 6671 _ rfl
theorem e0m : sub ratR zeroQ (negQ n6671) = castQ (clsL false P6671 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 0 (-6671) _ rfl
theorem en0 : sub ratR n6671 zeroQ = castQ (clsL false P6671 tK * (1 * 1)) := cvalI 6671 0 _ rfl
theorem enm : sub ratR n6671 (negQ n6671) = castQ (clsL false P6671 fK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 6671 (-6671) _ rfl
theorem em0 : sub ratR (negQ n6671) zeroQ = castQ (clsL true P6671 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-6671) 0 _ rfl
theorem emn : sub ratR (negQ n6671) n6671 = castQ (clsL true P6671 fK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-6671) 6671 _ rfl

/-- **The torsion data of E_6671.** -/
def td6671 : TorData n6671 P6671 where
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

theorem chk_6671 : chkL P6671 = true := rfl
theorem pos_6671 : posL P6671 = true := rfl

theorem tK_ne' (b : List Bool) (h : tK = b) (h' : b = zL P6671) : False :=
  Bool.noConfusion (congrArg (fun l => l.tail.headD false) (h.trans h'))

theorem h0n_6671 : ∀ T : Q, sub ratR zeroQ n6671 ≠ ratR.mul T T :=
  nonsq_of P6671 chk_6671 pos_6671 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ e0n

theorem hn0_6671 : ∀ T : Q, sub ratR n6671 zeroQ ≠ ratR.mul T T :=
  nonsq_of P6671 chk_6671 pos_6671 false tK rfl 1 TransStep2.one_ne (fun _ h => tK_ne' tK rfl h) _ en0

theorem hm0_6671 : ∀ T : Q, sub ratR (negQ n6671) zeroQ ≠ ratR.mul T T :=
  nonsq_of P6671 chk_6671 pos_6671 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ em0

theorem tr6671 : TorRel n6671 P6671 td6671 where
  r01a := rfl
  r01b := rfl
  r02a := rfl
  r02b := rfl
  r12a := rfl
  r12b := rfl

theorem n_ne : n6671 ≠ zeroQ :=
  normQ_ne_zero one_pos' (fun h => Nat.noConfusion (Int.ofNat.inj h))

theorem H6671 : Hyp n6671 P6671 td6671 :=
  ⟨chk_6671, pos_6671, tr6671, n_ne, h0n_6671, hn0_6671, hm0_6671⟩

end Tor6671

#print axioms Tor6671.negQ_n
#print axioms Tor6671.e0n
#print axioms Tor6671.e0m
#print axioms Tor6671.en0
#print axioms Tor6671.enm
#print axioms Tor6671.em0
#print axioms Tor6671.emn
#print axioms Tor6671.chk_6671
#print axioms Tor6671.pos_6671
#print axioms Tor6671.tK_ne'
#print axioms Tor6671.h0n_6671
#print axioms Tor6671.hn0_6671
#print axioms Tor6671.hm0_6671
#print axioms Tor6671.tr6671
#print axioms Tor6671.n_ne
#print axioms Tor6671.H6671

/-
  bsd/Tor4669.lean — T39 (goal G289f-4h-5g, first piece): the torsion data StepN.TorData, the relations
  PtClsN2.TorRel and the hypotheses Rank3FinalN.Hyp for E_n, n = 4669, ps = [2, 7, 23, 29] (as bsd/TorGen,
  bsd/TorGen2 for n = 42486), all by rfl.
    td4669, tr4669, h0n_4669, hn0_4669, hm0_4669, H4669
  Lean 4 core plus bsd/TorGen, bsd/Rank3FinalN, bsd/QModelZ.
-/
import bsd.TorGen
import bsd.Rank3FinalN
import bsd.QModelZ

namespace Tor4669
open DetChain LibRing LibRat LibInt QModel QCls B5S SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN QModelZ TorGen

def n4669 : Q := nz 4669
def tK : List Bool := [false, true, true, true]
def fK : List Bool := [true, true, true, true]
def P4669 : List Nat := [2, 7, 23, 29]

theorem negQ_n : negQ n4669 = normQ (-4669) 1 one_pos' := negQ_nz 4669

theorem e0n : sub ratR zeroQ n4669 = castQ (clsL true P4669 tK * (1 * 1)) := cvalI 0 4669 _ rfl
theorem e0m : sub ratR zeroQ (negQ n4669) = castQ (clsL false P4669 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 0 (-4669) _ rfl
theorem en0 : sub ratR n4669 zeroQ = castQ (clsL false P4669 tK * (1 * 1)) := cvalI 4669 0 _ rfl
theorem enm : sub ratR n4669 (negQ n4669) = castQ (clsL false P4669 fK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 4669 (-4669) _ rfl
theorem em0 : sub ratR (negQ n4669) zeroQ = castQ (clsL true P4669 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-4669) 0 _ rfl
theorem emn : sub ratR (negQ n4669) n4669 = castQ (clsL true P4669 fK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-4669) 4669 _ rfl

/-- **The torsion data of E_4669.** -/
def td4669 : TorData n4669 P4669 where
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

theorem chk_4669 : chkL P4669 = true := rfl
theorem pos_4669 : posL P4669 = true := rfl

theorem tK_ne' (b : List Bool) (h : tK = b) (h' : b = zL P4669) : False :=
  Bool.noConfusion (congrArg (fun l => l.tail.headD false) (h.trans h'))

theorem h0n_4669 : ∀ T : Q, sub ratR zeroQ n4669 ≠ ratR.mul T T :=
  nonsq_of P4669 chk_4669 pos_4669 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ e0n

theorem hn0_4669 : ∀ T : Q, sub ratR n4669 zeroQ ≠ ratR.mul T T :=
  nonsq_of P4669 chk_4669 pos_4669 false tK rfl 1 TransStep2.one_ne (fun _ h => tK_ne' tK rfl h) _ en0

theorem hm0_4669 : ∀ T : Q, sub ratR (negQ n4669) zeroQ ≠ ratR.mul T T :=
  nonsq_of P4669 chk_4669 pos_4669 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ em0

theorem tr4669 : TorRel n4669 P4669 td4669 where
  r01a := rfl
  r01b := rfl
  r02a := rfl
  r02b := rfl
  r12a := rfl
  r12b := rfl

theorem n_ne : n4669 ≠ zeroQ :=
  normQ_ne_zero one_pos' (fun h => Nat.noConfusion (Int.ofNat.inj h))

theorem H4669 : Hyp n4669 P4669 td4669 :=
  ⟨chk_4669, pos_4669, tr4669, n_ne, h0n_4669, hn0_4669, hm0_4669⟩

end Tor4669

#print axioms Tor4669.negQ_n
#print axioms Tor4669.e0n
#print axioms Tor4669.e0m
#print axioms Tor4669.en0
#print axioms Tor4669.enm
#print axioms Tor4669.em0
#print axioms Tor4669.emn
#print axioms Tor4669.chk_4669
#print axioms Tor4669.pos_4669
#print axioms Tor4669.tK_ne'
#print axioms Tor4669.h0n_4669
#print axioms Tor4669.hn0_4669
#print axioms Tor4669.hm0_4669
#print axioms Tor4669.tr4669
#print axioms Tor4669.n_ne
#print axioms Tor4669.H4669

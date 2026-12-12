/-
  bsd/Tor28806.lean — T39 (goal G289f-4h-5g, first piece): the torsion data StepN.TorData, the relations
  PtClsN2.TorRel and the hypotheses Rank3FinalN.Hyp for E_n, n = 28806, ps = [2, 3, 4801] (as bsd/TorGen,
  bsd/TorGen2 for n = 42486), all by rfl.
    td28806, tr28806, h0n_28806, hn0_28806, hm0_28806, H28806
  Lean 4 core plus bsd/TorGen, bsd/Rank3FinalN, bsd/QModelZ.
-/
import bsd.TorGen
import bsd.Rank3FinalN
import bsd.QModelZ

namespace Tor28806
open DetChain LibRing LibRat LibInt QModel QCls B5S SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN QModelZ TorGen

def n28806 : Q := nz 28806
def tK : List Bool := [true, true, true]
def fK : List Bool := [false, true, true]
def P28806 : List Nat := [2, 3, 4801]

theorem negQ_n : negQ n28806 = normQ (-28806) 1 one_pos' := negQ_nz 28806

theorem e0n : sub ratR zeroQ n28806 = castQ (clsL true P28806 tK * (1 * 1)) := cvalI 0 28806 _ rfl
theorem e0m : sub ratR zeroQ (negQ n28806) = castQ (clsL false P28806 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 0 (-28806) _ rfl
theorem en0 : sub ratR n28806 zeroQ = castQ (clsL false P28806 tK * (1 * 1)) := cvalI 28806 0 _ rfl
theorem enm : sub ratR n28806 (negQ n28806) = castQ (clsL false P28806 fK * (2 * 2)) := by
  rw [negQ_n]; exact cvalI 28806 (-28806) _ rfl
theorem em0 : sub ratR (negQ n28806) zeroQ = castQ (clsL true P28806 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-28806) 0 _ rfl
theorem emn : sub ratR (negQ n28806) n28806 = castQ (clsL true P28806 fK * (2 * 2)) := by
  rw [negQ_n]; exact cvalI (-28806) 28806 _ rfl

/-- **The torsion data of E_28806.** -/
def td28806 : TorData n28806 P28806 where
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

theorem chk_28806 : chkL P28806 = true := rfl
theorem pos_28806 : posL P28806 = true := rfl

theorem tK_ne' (b : List Bool) (h : tK = b) (h' : b = zL P28806) : False :=
  Bool.noConfusion (congrArg (fun l => l.headD false) (h.trans h'))

theorem h0n_28806 : ∀ T : Q, sub ratR zeroQ n28806 ≠ ratR.mul T T :=
  nonsq_of P28806 chk_28806 pos_28806 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ e0n

theorem hn0_28806 : ∀ T : Q, sub ratR n28806 zeroQ ≠ ratR.mul T T :=
  nonsq_of P28806 chk_28806 pos_28806 false tK rfl 1 TransStep2.one_ne (fun _ h => tK_ne' tK rfl h) _ en0

theorem hm0_28806 : ∀ T : Q, sub ratR (negQ n28806) zeroQ ≠ ratR.mul T T :=
  nonsq_of P28806 chk_28806 pos_28806 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ em0

theorem tr28806 : TorRel n28806 P28806 td28806 where
  r01a := rfl
  r01b := rfl
  r02a := rfl
  r02b := rfl
  r12a := rfl
  r12b := rfl

theorem n_ne : n28806 ≠ zeroQ :=
  normQ_ne_zero one_pos' (fun h => Nat.noConfusion (Int.ofNat.inj h))

theorem H28806 : Hyp n28806 P28806 td28806 :=
  ⟨chk_28806, pos_28806, tr28806, n_ne, h0n_28806, hn0_28806, hm0_28806⟩

end Tor28806

#print axioms Tor28806.negQ_n
#print axioms Tor28806.e0n
#print axioms Tor28806.e0m
#print axioms Tor28806.en0
#print axioms Tor28806.enm
#print axioms Tor28806.em0
#print axioms Tor28806.emn
#print axioms Tor28806.chk_28806
#print axioms Tor28806.pos_28806
#print axioms Tor28806.tK_ne'
#print axioms Tor28806.h0n_28806
#print axioms Tor28806.hn0_28806
#print axioms Tor28806.hm0_28806
#print axioms Tor28806.tr28806
#print axioms Tor28806.n_ne
#print axioms Tor28806.H28806

/-
  bsd/Tor23359.lean — T39 (goal G289f-4h-5g, first piece): the torsion data StepN.TorData, the relations
  PtClsN2.TorRel and the hypotheses Rank3FinalN.Hyp for E_n, n = 23359, ps = [2, 7, 47, 71] (as bsd/TorGen,
  bsd/TorGen2 for n = 42486), all by rfl.
    td23359, tr23359, h0n_23359, hn0_23359, hm0_23359, H23359
  Lean 4 core plus bsd/TorGen, bsd/Rank3FinalN, bsd/QModelZ.
-/
import bsd.TorGen
import bsd.Rank3FinalN
import bsd.QModelZ

namespace Tor23359
open DetChain LibRing LibRat LibInt QModel QCls B5S SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN QModelZ TorGen

def n23359 : Q := nz 23359
def tK : List Bool := [false, true, true, true]
def fK : List Bool := [true, true, true, true]
def P23359 : List Nat := [2, 7, 47, 71]

theorem negQ_n : negQ n23359 = normQ (-23359) 1 one_pos' := negQ_nz 23359

theorem e0n : sub ratR zeroQ n23359 = castQ (clsL true P23359 tK * (1 * 1)) := cvalI 0 23359 _ rfl
theorem e0m : sub ratR zeroQ (negQ n23359) = castQ (clsL false P23359 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 0 (-23359) _ rfl
theorem en0 : sub ratR n23359 zeroQ = castQ (clsL false P23359 tK * (1 * 1)) := cvalI 23359 0 _ rfl
theorem enm : sub ratR n23359 (negQ n23359) = castQ (clsL false P23359 fK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 23359 (-23359) _ rfl
theorem em0 : sub ratR (negQ n23359) zeroQ = castQ (clsL true P23359 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-23359) 0 _ rfl
theorem emn : sub ratR (negQ n23359) n23359 = castQ (clsL true P23359 fK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-23359) 23359 _ rfl

/-- **The torsion data of E_23359.** -/
def td23359 : TorData n23359 P23359 where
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

theorem chk_23359 : chkL P23359 = true := rfl
theorem pos_23359 : posL P23359 = true := rfl

theorem tK_ne' (b : List Bool) (h : tK = b) (h' : b = zL P23359) : False :=
  Bool.noConfusion (congrArg (fun l => l.tail.headD false) (h.trans h'))

theorem h0n_23359 : ∀ T : Q, sub ratR zeroQ n23359 ≠ ratR.mul T T :=
  nonsq_of P23359 chk_23359 pos_23359 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ e0n

theorem hn0_23359 : ∀ T : Q, sub ratR n23359 zeroQ ≠ ratR.mul T T :=
  nonsq_of P23359 chk_23359 pos_23359 false tK rfl 1 TransStep2.one_ne (fun _ h => tK_ne' tK rfl h) _ en0

theorem hm0_23359 : ∀ T : Q, sub ratR (negQ n23359) zeroQ ≠ ratR.mul T T :=
  nonsq_of P23359 chk_23359 pos_23359 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ em0

theorem tr23359 : TorRel n23359 P23359 td23359 where
  r01a := rfl
  r01b := rfl
  r02a := rfl
  r02b := rfl
  r12a := rfl
  r12b := rfl

theorem n_ne : n23359 ≠ zeroQ :=
  normQ_ne_zero one_pos' (fun h => Nat.noConfusion (Int.ofNat.inj h))

theorem H23359 : Hyp n23359 P23359 td23359 :=
  ⟨chk_23359, pos_23359, tr23359, n_ne, h0n_23359, hn0_23359, hm0_23359⟩

end Tor23359

#print axioms Tor23359.negQ_n
#print axioms Tor23359.e0n
#print axioms Tor23359.e0m
#print axioms Tor23359.en0
#print axioms Tor23359.enm
#print axioms Tor23359.em0
#print axioms Tor23359.emn
#print axioms Tor23359.chk_23359
#print axioms Tor23359.pos_23359
#print axioms Tor23359.tK_ne'
#print axioms Tor23359.h0n_23359
#print axioms Tor23359.hn0_23359
#print axioms Tor23359.hm0_23359
#print axioms Tor23359.tr23359
#print axioms Tor23359.n_ne
#print axioms Tor23359.H23359

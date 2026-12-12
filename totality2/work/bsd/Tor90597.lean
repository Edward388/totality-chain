/-
  bsd/Tor90597.lean — T39 (goal G289f-4h-5g, first piece): the torsion data StepN.TorData, the relations
  PtClsN2.TorRel and the hypotheses Rank3FinalN.Hyp for E_n, n = 90597, ps = [2, 3, 13, 23, 101] (as bsd/TorGen,
  bsd/TorGen2 for n = 42486), all by rfl.
    td90597, tr90597, h0n_90597, hn0_90597, hm0_90597, H90597
  Lean 4 core plus bsd/TorGen, bsd/Rank3FinalN, bsd/QModelZ.
-/
import bsd.TorGen
import bsd.Rank3FinalN
import bsd.QModelZ

namespace Tor90597
open DetChain LibRing LibRat LibInt QModel QCls B5S SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN QModelZ TorGen

def n90597 : Q := nz 90597
def tK : List Bool := [false, true, true, true, true]
def fK : List Bool := [true, true, true, true, true]
def P90597 : List Nat := [2, 3, 13, 23, 101]

theorem negQ_n : negQ n90597 = normQ (-90597) 1 one_pos' := negQ_nz 90597

theorem e0n : sub ratR zeroQ n90597 = castQ (clsL true P90597 tK * (1 * 1)) := cvalI 0 90597 _ rfl
theorem e0m : sub ratR zeroQ (negQ n90597) = castQ (clsL false P90597 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 0 (-90597) _ rfl
theorem en0 : sub ratR n90597 zeroQ = castQ (clsL false P90597 tK * (1 * 1)) := cvalI 90597 0 _ rfl
theorem enm : sub ratR n90597 (negQ n90597) = castQ (clsL false P90597 fK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 90597 (-90597) _ rfl
theorem em0 : sub ratR (negQ n90597) zeroQ = castQ (clsL true P90597 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-90597) 0 _ rfl
theorem emn : sub ratR (negQ n90597) n90597 = castQ (clsL true P90597 fK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-90597) 90597 _ rfl

/-- **The torsion data of E_90597.** -/
def td90597 : TorData n90597 P90597 where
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

theorem chk_90597 : chkL P90597 = true := rfl
theorem pos_90597 : posL P90597 = true := rfl

theorem tK_ne' (b : List Bool) (h : tK = b) (h' : b = zL P90597) : False :=
  Bool.noConfusion (congrArg (fun l => l.tail.headD false) (h.trans h'))

theorem h0n_90597 : ∀ T : Q, sub ratR zeroQ n90597 ≠ ratR.mul T T :=
  nonsq_of P90597 chk_90597 pos_90597 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ e0n

theorem hn0_90597 : ∀ T : Q, sub ratR n90597 zeroQ ≠ ratR.mul T T :=
  nonsq_of P90597 chk_90597 pos_90597 false tK rfl 1 TransStep2.one_ne (fun _ h => tK_ne' tK rfl h) _ en0

theorem hm0_90597 : ∀ T : Q, sub ratR (negQ n90597) zeroQ ≠ ratR.mul T T :=
  nonsq_of P90597 chk_90597 pos_90597 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ em0

theorem tr90597 : TorRel n90597 P90597 td90597 where
  r01a := rfl
  r01b := rfl
  r02a := rfl
  r02b := rfl
  r12a := rfl
  r12b := rfl

theorem n_ne : n90597 ≠ zeroQ :=
  normQ_ne_zero one_pos' (fun h => Nat.noConfusion (Int.ofNat.inj h))

theorem H90597 : Hyp n90597 P90597 td90597 :=
  ⟨chk_90597, pos_90597, tr90597, n_ne, h0n_90597, hn0_90597, hm0_90597⟩

end Tor90597

#print axioms Tor90597.negQ_n
#print axioms Tor90597.e0n
#print axioms Tor90597.e0m
#print axioms Tor90597.en0
#print axioms Tor90597.enm
#print axioms Tor90597.em0
#print axioms Tor90597.emn
#print axioms Tor90597.chk_90597
#print axioms Tor90597.pos_90597
#print axioms Tor90597.tK_ne'
#print axioms Tor90597.h0n_90597
#print axioms Tor90597.hn0_90597
#print axioms Tor90597.hm0_90597
#print axioms Tor90597.tr90597
#print axioms Tor90597.n_ne
#print axioms Tor90597.H90597

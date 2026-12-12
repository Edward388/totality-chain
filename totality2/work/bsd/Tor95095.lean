/-
  bsd/Tor95095.lean — T39 (goal G289f-4h-5g, first piece): the torsion data StepN.TorData, the relations
  PtClsN2.TorRel and the hypotheses Rank3FinalN.Hyp for E_n, n = 95095, ps = [2, 5, 7, 11, 13, 19] (as bsd/TorGen,
  bsd/TorGen2 for n = 42486), all by rfl.
    td95095, tr95095, h0n_95095, hn0_95095, hm0_95095, H95095
  Lean 4 core plus bsd/TorGen, bsd/Rank3FinalN, bsd/QModelZ.
-/
import bsd.TorGen
import bsd.Rank3FinalN
import bsd.QModelZ

namespace Tor95095
open DetChain LibRing LibRat LibInt QModel QCls B5S SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN QModelZ TorGen

def n95095 : Q := nz 95095
def tK : List Bool := [false, true, true, true, true, true]
def fK : List Bool := [true, true, true, true, true, true]
def P95095 : List Nat := [2, 5, 7, 11, 13, 19]

theorem negQ_n : negQ n95095 = normQ (-95095) 1 one_pos' := negQ_nz 95095

theorem e0n : sub ratR zeroQ n95095 = castQ (clsL true P95095 tK * (1 * 1)) := cvalI 0 95095 _ rfl
theorem e0m : sub ratR zeroQ (negQ n95095) = castQ (clsL false P95095 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 0 (-95095) _ rfl
theorem en0 : sub ratR n95095 zeroQ = castQ (clsL false P95095 tK * (1 * 1)) := cvalI 95095 0 _ rfl
theorem enm : sub ratR n95095 (negQ n95095) = castQ (clsL false P95095 fK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 95095 (-95095) _ rfl
theorem em0 : sub ratR (negQ n95095) zeroQ = castQ (clsL true P95095 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-95095) 0 _ rfl
theorem emn : sub ratR (negQ n95095) n95095 = castQ (clsL true P95095 fK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-95095) 95095 _ rfl

/-- **The torsion data of E_95095.** -/
def td95095 : TorData n95095 P95095 where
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

theorem chk_95095 : chkL P95095 = true := rfl
theorem pos_95095 : posL P95095 = true := rfl

theorem tK_ne' (b : List Bool) (h : tK = b) (h' : b = zL P95095) : False :=
  Bool.noConfusion (congrArg (fun l => l.tail.headD false) (h.trans h'))

theorem h0n_95095 : ∀ T : Q, sub ratR zeroQ n95095 ≠ ratR.mul T T :=
  nonsq_of P95095 chk_95095 pos_95095 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ e0n

theorem hn0_95095 : ∀ T : Q, sub ratR n95095 zeroQ ≠ ratR.mul T T :=
  nonsq_of P95095 chk_95095 pos_95095 false tK rfl 1 TransStep2.one_ne (fun _ h => tK_ne' tK rfl h) _ en0

theorem hm0_95095 : ∀ T : Q, sub ratR (negQ n95095) zeroQ ≠ ratR.mul T T :=
  nonsq_of P95095 chk_95095 pos_95095 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ em0

theorem tr95095 : TorRel n95095 P95095 td95095 where
  r01a := rfl
  r01b := rfl
  r02a := rfl
  r02b := rfl
  r12a := rfl
  r12b := rfl

theorem n_ne : n95095 ≠ zeroQ :=
  normQ_ne_zero one_pos' (fun h => Nat.noConfusion (Int.ofNat.inj h))

theorem H95095 : Hyp n95095 P95095 td95095 :=
  ⟨chk_95095, pos_95095, tr95095, n_ne, h0n_95095, hn0_95095, hm0_95095⟩

end Tor95095

#print axioms Tor95095.negQ_n
#print axioms Tor95095.e0n
#print axioms Tor95095.e0m
#print axioms Tor95095.en0
#print axioms Tor95095.enm
#print axioms Tor95095.em0
#print axioms Tor95095.emn
#print axioms Tor95095.chk_95095
#print axioms Tor95095.pos_95095
#print axioms Tor95095.tK_ne'
#print axioms Tor95095.h0n_95095
#print axioms Tor95095.hn0_95095
#print axioms Tor95095.hm0_95095
#print axioms Tor95095.tr95095
#print axioms Tor95095.n_ne
#print axioms Tor95095.H95095

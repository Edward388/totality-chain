/-
  bsd/Tor99645.lean — T39 (goal G289f-4h-5g, first piece): the torsion data StepN.TorData, the relations
  PtClsN2.TorRel and the hypotheses Rank3FinalN.Hyp for E_n, n = 99645, ps = [2, 3, 5, 7, 13, 73] (as bsd/TorGen,
  bsd/TorGen2 for n = 42486), all by rfl.
    td99645, tr99645, h0n_99645, hn0_99645, hm0_99645, H99645
  Lean 4 core plus bsd/TorGen, bsd/Rank3FinalN, bsd/QModelZ.
-/
import bsd.TorGen
import bsd.Rank3FinalN
import bsd.QModelZ

namespace Tor99645
open DetChain LibRing LibRat LibInt QModel QCls B5S SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN QModelZ TorGen

def n99645 : Q := nz 99645
def tK : List Bool := [false, true, true, true, true, true]
def fK : List Bool := [true, true, true, true, true, true]
def P99645 : List Nat := [2, 3, 5, 7, 13, 73]

theorem negQ_n : negQ n99645 = normQ (-99645) 1 one_pos' := negQ_nz 99645

theorem e0n : sub ratR zeroQ n99645 = castQ (clsL true P99645 tK * (1 * 1)) := cvalI 0 99645 _ rfl
theorem e0m : sub ratR zeroQ (negQ n99645) = castQ (clsL false P99645 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 0 (-99645) _ rfl
theorem en0 : sub ratR n99645 zeroQ = castQ (clsL false P99645 tK * (1 * 1)) := cvalI 99645 0 _ rfl
theorem enm : sub ratR n99645 (negQ n99645) = castQ (clsL false P99645 fK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 99645 (-99645) _ rfl
theorem em0 : sub ratR (negQ n99645) zeroQ = castQ (clsL true P99645 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-99645) 0 _ rfl
theorem emn : sub ratR (negQ n99645) n99645 = castQ (clsL true P99645 fK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-99645) 99645 _ rfl

/-- **The torsion data of E_99645.** -/
def td99645 : TorData n99645 P99645 where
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

theorem chk_99645 : chkL P99645 = true := rfl
theorem pos_99645 : posL P99645 = true := rfl

theorem tK_ne' (b : List Bool) (h : tK = b) (h' : b = zL P99645) : False :=
  Bool.noConfusion (congrArg (fun l => l.tail.headD false) (h.trans h'))

theorem h0n_99645 : ∀ T : Q, sub ratR zeroQ n99645 ≠ ratR.mul T T :=
  nonsq_of P99645 chk_99645 pos_99645 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ e0n

theorem hn0_99645 : ∀ T : Q, sub ratR n99645 zeroQ ≠ ratR.mul T T :=
  nonsq_of P99645 chk_99645 pos_99645 false tK rfl 1 TransStep2.one_ne (fun _ h => tK_ne' tK rfl h) _ en0

theorem hm0_99645 : ∀ T : Q, sub ratR (negQ n99645) zeroQ ≠ ratR.mul T T :=
  nonsq_of P99645 chk_99645 pos_99645 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ em0

theorem tr99645 : TorRel n99645 P99645 td99645 where
  r01a := rfl
  r01b := rfl
  r02a := rfl
  r02b := rfl
  r12a := rfl
  r12b := rfl

theorem n_ne : n99645 ≠ zeroQ :=
  normQ_ne_zero one_pos' (fun h => Nat.noConfusion (Int.ofNat.inj h))

theorem H99645 : Hyp n99645 P99645 td99645 :=
  ⟨chk_99645, pos_99645, tr99645, n_ne, h0n_99645, hn0_99645, hm0_99645⟩

end Tor99645

#print axioms Tor99645.negQ_n
#print axioms Tor99645.e0n
#print axioms Tor99645.e0m
#print axioms Tor99645.en0
#print axioms Tor99645.enm
#print axioms Tor99645.em0
#print axioms Tor99645.emn
#print axioms Tor99645.chk_99645
#print axioms Tor99645.pos_99645
#print axioms Tor99645.tK_ne'
#print axioms Tor99645.h0n_99645
#print axioms Tor99645.hn0_99645
#print axioms Tor99645.hm0_99645
#print axioms Tor99645.tr99645
#print axioms Tor99645.n_ne
#print axioms Tor99645.H99645

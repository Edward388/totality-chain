/-
  bsd/Tor39630.lean — T39 (goal G289f-4h-5g, first piece): the torsion data StepN.TorData, the relations
  PtClsN2.TorRel and the hypotheses Rank3FinalN.Hyp for E_n, n = 39630, ps = [2, 3, 5, 1321] (as bsd/TorGen,
  bsd/TorGen2 for n = 42486), all by rfl.
    td39630, tr39630, h0n_39630, hn0_39630, hm0_39630, H39630
  Lean 4 core plus bsd/TorGen, bsd/Rank3FinalN, bsd/QModelZ.
-/
import bsd.TorGen
import bsd.Rank3FinalN
import bsd.QModelZ

namespace Tor39630
open DetChain LibRing LibRat LibInt QModel QCls B5S SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN QModelZ TorGen

def n39630 : Q := nz 39630
def tK : List Bool := [true, true, true, true]
def fK : List Bool := [false, true, true, true]
def P39630 : List Nat := [2, 3, 5, 1321]

theorem negQ_n : negQ n39630 = normQ (-39630) 1 one_pos' := negQ_nz 39630

theorem e0n : sub ratR zeroQ n39630 = castQ (clsL true P39630 tK * (1 * 1)) := cvalI 0 39630 _ rfl
theorem e0m : sub ratR zeroQ (negQ n39630) = castQ (clsL false P39630 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 0 (-39630) _ rfl
theorem en0 : sub ratR n39630 zeroQ = castQ (clsL false P39630 tK * (1 * 1)) := cvalI 39630 0 _ rfl
theorem enm : sub ratR n39630 (negQ n39630) = castQ (clsL false P39630 fK * (2 * 2)) := by
  rw [negQ_n]; exact cvalI 39630 (-39630) _ rfl
theorem em0 : sub ratR (negQ n39630) zeroQ = castQ (clsL true P39630 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-39630) 0 _ rfl
theorem emn : sub ratR (negQ n39630) n39630 = castQ (clsL true P39630 fK * (2 * 2)) := by
  rw [negQ_n]; exact cvalI (-39630) 39630 _ rfl

/-- **The torsion data of E_39630.** -/
def td39630 : TorData n39630 P39630 where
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

theorem chk_39630 : chkL P39630 = true := rfl
theorem pos_39630 : posL P39630 = true := rfl

theorem tK_ne' (b : List Bool) (h : tK = b) (h' : b = zL P39630) : False :=
  Bool.noConfusion (congrArg (fun l => l.headD false) (h.trans h'))

theorem h0n_39630 : ∀ T : Q, sub ratR zeroQ n39630 ≠ ratR.mul T T :=
  nonsq_of P39630 chk_39630 pos_39630 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ e0n

theorem hn0_39630 : ∀ T : Q, sub ratR n39630 zeroQ ≠ ratR.mul T T :=
  nonsq_of P39630 chk_39630 pos_39630 false tK rfl 1 TransStep2.one_ne (fun _ h => tK_ne' tK rfl h) _ en0

theorem hm0_39630 : ∀ T : Q, sub ratR (negQ n39630) zeroQ ≠ ratR.mul T T :=
  nonsq_of P39630 chk_39630 pos_39630 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ em0

theorem tr39630 : TorRel n39630 P39630 td39630 where
  r01a := rfl
  r01b := rfl
  r02a := rfl
  r02b := rfl
  r12a := rfl
  r12b := rfl

theorem n_ne : n39630 ≠ zeroQ :=
  normQ_ne_zero one_pos' (fun h => Nat.noConfusion (Int.ofNat.inj h))

theorem H39630 : Hyp n39630 P39630 td39630 :=
  ⟨chk_39630, pos_39630, tr39630, n_ne, h0n_39630, hn0_39630, hm0_39630⟩

end Tor39630

#print axioms Tor39630.negQ_n
#print axioms Tor39630.e0n
#print axioms Tor39630.e0m
#print axioms Tor39630.en0
#print axioms Tor39630.enm
#print axioms Tor39630.em0
#print axioms Tor39630.emn
#print axioms Tor39630.chk_39630
#print axioms Tor39630.pos_39630
#print axioms Tor39630.tK_ne'
#print axioms Tor39630.h0n_39630
#print axioms Tor39630.hn0_39630
#print axioms Tor39630.hm0_39630
#print axioms Tor39630.tr39630
#print axioms Tor39630.n_ne
#print axioms Tor39630.H39630

/-
  bsd/Tor129630.lean — T39 (goal G289f-4h-5g, first piece): the torsion data StepN.TorData, the relations
  PtClsN2.TorRel and the hypotheses Rank3FinalN.Hyp for E_n, n = 129630, ps = [2, 3, 5, 29, 149] (as bsd/TorGen,
  bsd/TorGen2 for n = 42486), all by rfl.
    td129630, tr129630, h0n_129630, hn0_129630, hm0_129630, H129630
  Lean 4 core plus bsd/TorGen, bsd/Rank3FinalN, bsd/QModelZ.
-/
import bsd.TorGen
import bsd.Rank3FinalN
import bsd.QModelZ

namespace Tor129630
open DetChain LibRing LibRat LibInt QModel QCls B5S SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN QModelZ TorGen

def n129630 : Q := nz 129630
def tK : List Bool := [true, true, true, true, true]
def fK : List Bool := [false, true, true, true, true]
def P129630 : List Nat := [2, 3, 5, 29, 149]

theorem negQ_n : negQ n129630 = normQ (-129630) 1 one_pos' := negQ_nz 129630

theorem e0n : sub ratR zeroQ n129630 = castQ (clsL true P129630 tK * (1 * 1)) := cvalI 0 129630 _ rfl
theorem e0m : sub ratR zeroQ (negQ n129630) = castQ (clsL false P129630 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 0 (-129630) _ rfl
theorem en0 : sub ratR n129630 zeroQ = castQ (clsL false P129630 tK * (1 * 1)) := cvalI 129630 0 _ rfl
theorem enm : sub ratR n129630 (negQ n129630) = castQ (clsL false P129630 fK * (2 * 2)) := by
  rw [negQ_n]; exact cvalI 129630 (-129630) _ rfl
theorem em0 : sub ratR (negQ n129630) zeroQ = castQ (clsL true P129630 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-129630) 0 _ rfl
theorem emn : sub ratR (negQ n129630) n129630 = castQ (clsL true P129630 fK * (2 * 2)) := by
  rw [negQ_n]; exact cvalI (-129630) 129630 _ rfl

/-- **The torsion data of E_129630.** -/
def td129630 : TorData n129630 P129630 where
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

theorem chk_129630 : chkL P129630 = true := rfl
theorem pos_129630 : posL P129630 = true := rfl

theorem tK_ne' (b : List Bool) (h : tK = b) (h' : b = zL P129630) : False :=
  Bool.noConfusion (congrArg (fun l => l.headD false) (h.trans h'))

theorem h0n_129630 : ∀ T : Q, sub ratR zeroQ n129630 ≠ ratR.mul T T :=
  nonsq_of P129630 chk_129630 pos_129630 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ e0n

theorem hn0_129630 : ∀ T : Q, sub ratR n129630 zeroQ ≠ ratR.mul T T :=
  nonsq_of P129630 chk_129630 pos_129630 false tK rfl 1 TransStep2.one_ne (fun _ h => tK_ne' tK rfl h) _ en0

theorem hm0_129630 : ∀ T : Q, sub ratR (negQ n129630) zeroQ ≠ ratR.mul T T :=
  nonsq_of P129630 chk_129630 pos_129630 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ em0

theorem tr129630 : TorRel n129630 P129630 td129630 where
  r01a := rfl
  r01b := rfl
  r02a := rfl
  r02b := rfl
  r12a := rfl
  r12b := rfl

theorem n_ne : n129630 ≠ zeroQ :=
  normQ_ne_zero one_pos' (fun h => Nat.noConfusion (Int.ofNat.inj h))

theorem H129630 : Hyp n129630 P129630 td129630 :=
  ⟨chk_129630, pos_129630, tr129630, n_ne, h0n_129630, hn0_129630, hm0_129630⟩

end Tor129630

#print axioms Tor129630.negQ_n
#print axioms Tor129630.e0n
#print axioms Tor129630.e0m
#print axioms Tor129630.en0
#print axioms Tor129630.enm
#print axioms Tor129630.em0
#print axioms Tor129630.emn
#print axioms Tor129630.chk_129630
#print axioms Tor129630.pos_129630
#print axioms Tor129630.tK_ne'
#print axioms Tor129630.h0n_129630
#print axioms Tor129630.hn0_129630
#print axioms Tor129630.hm0_129630
#print axioms Tor129630.tr129630
#print axioms Tor129630.n_ne
#print axioms Tor129630.H129630

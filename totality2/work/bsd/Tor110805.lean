/-
  bsd/Tor110805.lean — T39 (goal G289f-4h-5g, first piece): the torsion data StepN.TorData, the relations
  PtClsN2.TorRel and the hypotheses Rank3FinalN.Hyp for E_n, n = 110805, ps = [2, 3, 5, 83, 89] (as bsd/TorGen,
  bsd/TorGen2 for n = 42486), all by rfl.
    td110805, tr110805, h0n_110805, hn0_110805, hm0_110805, H110805
  Lean 4 core plus bsd/TorGen, bsd/Rank3FinalN, bsd/QModelZ.
-/
import bsd.TorGen
import bsd.Rank3FinalN
import bsd.QModelZ

namespace Tor110805
open DetChain LibRing LibRat LibInt QModel QCls B5S SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN QModelZ TorGen

def n110805 : Q := nz 110805
def tK : List Bool := [false, true, true, true, true]
def fK : List Bool := [true, true, true, true, true]
def P110805 : List Nat := [2, 3, 5, 83, 89]

theorem negQ_n : negQ n110805 = normQ (-110805) 1 one_pos' := negQ_nz 110805

theorem e0n : sub ratR zeroQ n110805 = castQ (clsL true P110805 tK * (1 * 1)) := cvalI 0 110805 _ rfl
theorem e0m : sub ratR zeroQ (negQ n110805) = castQ (clsL false P110805 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 0 (-110805) _ rfl
theorem en0 : sub ratR n110805 zeroQ = castQ (clsL false P110805 tK * (1 * 1)) := cvalI 110805 0 _ rfl
theorem enm : sub ratR n110805 (negQ n110805) = castQ (clsL false P110805 fK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 110805 (-110805) _ rfl
theorem em0 : sub ratR (negQ n110805) zeroQ = castQ (clsL true P110805 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-110805) 0 _ rfl
theorem emn : sub ratR (negQ n110805) n110805 = castQ (clsL true P110805 fK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-110805) 110805 _ rfl

/-- **The torsion data of E_110805.** -/
def td110805 : TorData n110805 P110805 where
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

theorem chk_110805 : chkL P110805 = true := rfl
theorem pos_110805 : posL P110805 = true := rfl

theorem tK_ne' (b : List Bool) (h : tK = b) (h' : b = zL P110805) : False :=
  Bool.noConfusion (congrArg (fun l => l.tail.headD false) (h.trans h'))

theorem h0n_110805 : ∀ T : Q, sub ratR zeroQ n110805 ≠ ratR.mul T T :=
  nonsq_of P110805 chk_110805 pos_110805 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ e0n

theorem hn0_110805 : ∀ T : Q, sub ratR n110805 zeroQ ≠ ratR.mul T T :=
  nonsq_of P110805 chk_110805 pos_110805 false tK rfl 1 TransStep2.one_ne (fun _ h => tK_ne' tK rfl h) _ en0

theorem hm0_110805 : ∀ T : Q, sub ratR (negQ n110805) zeroQ ≠ ratR.mul T T :=
  nonsq_of P110805 chk_110805 pos_110805 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ em0

theorem tr110805 : TorRel n110805 P110805 td110805 where
  r01a := rfl
  r01b := rfl
  r02a := rfl
  r02b := rfl
  r12a := rfl
  r12b := rfl

theorem n_ne : n110805 ≠ zeroQ :=
  normQ_ne_zero one_pos' (fun h => Nat.noConfusion (Int.ofNat.inj h))

theorem H110805 : Hyp n110805 P110805 td110805 :=
  ⟨chk_110805, pos_110805, tr110805, n_ne, h0n_110805, hn0_110805, hm0_110805⟩

end Tor110805

#print axioms Tor110805.negQ_n
#print axioms Tor110805.e0n
#print axioms Tor110805.e0m
#print axioms Tor110805.en0
#print axioms Tor110805.enm
#print axioms Tor110805.em0
#print axioms Tor110805.emn
#print axioms Tor110805.chk_110805
#print axioms Tor110805.pos_110805
#print axioms Tor110805.tK_ne'
#print axioms Tor110805.h0n_110805
#print axioms Tor110805.hn0_110805
#print axioms Tor110805.hm0_110805
#print axioms Tor110805.tr110805
#print axioms Tor110805.n_ne
#print axioms Tor110805.H110805

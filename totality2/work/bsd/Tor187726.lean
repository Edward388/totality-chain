/-
  bsd/Tor187726.lean — T39 (goal G289f-4h-5g, first piece): the torsion data StepN.TorData, the relations
  PtClsN2.TorRel and the hypotheses Rank3FinalN.Hyp for E_n, n = 187726, ps = [2, 7, 11, 23, 53] (as bsd/TorGen,
  bsd/TorGen2 for n = 42486), all by rfl.
    td187726, tr187726, h0n_187726, hn0_187726, hm0_187726, H187726
  Lean 4 core plus bsd/TorGen, bsd/Rank3FinalN, bsd/QModelZ.
-/
import bsd.TorGen
import bsd.Rank3FinalN
import bsd.QModelZ

namespace Tor187726
open DetChain LibRing LibRat LibInt QModel QCls B5S SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN QModelZ TorGen

def n187726 : Q := nz 187726
def tK : List Bool := [true, true, true, true, true]
def fK : List Bool := [false, true, true, true, true]
def P187726 : List Nat := [2, 7, 11, 23, 53]

theorem negQ_n : negQ n187726 = normQ (-187726) 1 one_pos' := negQ_nz 187726

theorem e0n : sub ratR zeroQ n187726 = castQ (clsL true P187726 tK * (1 * 1)) := cvalI 0 187726 _ rfl
theorem e0m : sub ratR zeroQ (negQ n187726) = castQ (clsL false P187726 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 0 (-187726) _ rfl
theorem en0 : sub ratR n187726 zeroQ = castQ (clsL false P187726 tK * (1 * 1)) := cvalI 187726 0 _ rfl
theorem enm : sub ratR n187726 (negQ n187726) = castQ (clsL false P187726 fK * (2 * 2)) := by
  rw [negQ_n]; exact cvalI 187726 (-187726) _ rfl
theorem em0 : sub ratR (negQ n187726) zeroQ = castQ (clsL true P187726 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-187726) 0 _ rfl
theorem emn : sub ratR (negQ n187726) n187726 = castQ (clsL true P187726 fK * (2 * 2)) := by
  rw [negQ_n]; exact cvalI (-187726) 187726 _ rfl

/-- **The torsion data of E_187726.** -/
def td187726 : TorData n187726 P187726 where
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

theorem chk_187726 : chkL P187726 = true := rfl
theorem pos_187726 : posL P187726 = true := rfl

theorem tK_ne' (b : List Bool) (h : tK = b) (h' : b = zL P187726) : False :=
  Bool.noConfusion (congrArg (fun l => l.headD false) (h.trans h'))

theorem h0n_187726 : ∀ T : Q, sub ratR zeroQ n187726 ≠ ratR.mul T T :=
  nonsq_of P187726 chk_187726 pos_187726 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ e0n

theorem hn0_187726 : ∀ T : Q, sub ratR n187726 zeroQ ≠ ratR.mul T T :=
  nonsq_of P187726 chk_187726 pos_187726 false tK rfl 1 TransStep2.one_ne (fun _ h => tK_ne' tK rfl h) _ en0

theorem hm0_187726 : ∀ T : Q, sub ratR (negQ n187726) zeroQ ≠ ratR.mul T T :=
  nonsq_of P187726 chk_187726 pos_187726 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ em0

theorem tr187726 : TorRel n187726 P187726 td187726 where
  r01a := rfl
  r01b := rfl
  r02a := rfl
  r02b := rfl
  r12a := rfl
  r12b := rfl

theorem n_ne : n187726 ≠ zeroQ :=
  normQ_ne_zero one_pos' (fun h => Nat.noConfusion (Int.ofNat.inj h))

theorem H187726 : Hyp n187726 P187726 td187726 :=
  ⟨chk_187726, pos_187726, tr187726, n_ne, h0n_187726, hn0_187726, hm0_187726⟩

end Tor187726

#print axioms Tor187726.negQ_n
#print axioms Tor187726.e0n
#print axioms Tor187726.e0m
#print axioms Tor187726.en0
#print axioms Tor187726.enm
#print axioms Tor187726.em0
#print axioms Tor187726.emn
#print axioms Tor187726.chk_187726
#print axioms Tor187726.pos_187726
#print axioms Tor187726.tK_ne'
#print axioms Tor187726.h0n_187726
#print axioms Tor187726.hn0_187726
#print axioms Tor187726.hm0_187726
#print axioms Tor187726.tr187726
#print axioms Tor187726.n_ne
#print axioms Tor187726.H187726

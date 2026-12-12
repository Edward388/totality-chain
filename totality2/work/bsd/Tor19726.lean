/-
  bsd/Tor19726.lean — T39 (goal G289f-4h-5g, first piece): the torsion data StepN.TorData, the relations
  PtClsN2.TorRel and the hypotheses Rank3FinalN.Hyp for E_n, n = 19726, ps = [2, 7, 1409] (as bsd/TorGen,
  bsd/TorGen2 for n = 42486), all by rfl.
    td19726, tr19726, h0n_19726, hn0_19726, hm0_19726, H19726
  Lean 4 core plus bsd/TorGen, bsd/Rank3FinalN, bsd/QModelZ.
-/
import bsd.TorGen
import bsd.Rank3FinalN
import bsd.QModelZ

namespace Tor19726
open DetChain LibRing LibRat LibInt QModel QCls B5S SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN QModelZ TorGen

def n19726 : Q := nz 19726
def tK : List Bool := [true, true, true]
def fK : List Bool := [false, true, true]
def P19726 : List Nat := [2, 7, 1409]

theorem negQ_n : negQ n19726 = normQ (-19726) 1 one_pos' := negQ_nz 19726

theorem e0n : sub ratR zeroQ n19726 = castQ (clsL true P19726 tK * (1 * 1)) := cvalI 0 19726 _ rfl
theorem e0m : sub ratR zeroQ (negQ n19726) = castQ (clsL false P19726 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 0 (-19726) _ rfl
theorem en0 : sub ratR n19726 zeroQ = castQ (clsL false P19726 tK * (1 * 1)) := cvalI 19726 0 _ rfl
theorem enm : sub ratR n19726 (negQ n19726) = castQ (clsL false P19726 fK * (2 * 2)) := by
  rw [negQ_n]; exact cvalI 19726 (-19726) _ rfl
theorem em0 : sub ratR (negQ n19726) zeroQ = castQ (clsL true P19726 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-19726) 0 _ rfl
theorem emn : sub ratR (negQ n19726) n19726 = castQ (clsL true P19726 fK * (2 * 2)) := by
  rw [negQ_n]; exact cvalI (-19726) 19726 _ rfl

/-- **The torsion data of E_19726.** -/
def td19726 : TorData n19726 P19726 where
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

theorem chk_19726 : chkL P19726 = true := rfl
theorem pos_19726 : posL P19726 = true := rfl

theorem tK_ne' (b : List Bool) (h : tK = b) (h' : b = zL P19726) : False :=
  Bool.noConfusion (congrArg (fun l => l.headD false) (h.trans h'))

theorem h0n_19726 : ∀ T : Q, sub ratR zeroQ n19726 ≠ ratR.mul T T :=
  nonsq_of P19726 chk_19726 pos_19726 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ e0n

theorem hn0_19726 : ∀ T : Q, sub ratR n19726 zeroQ ≠ ratR.mul T T :=
  nonsq_of P19726 chk_19726 pos_19726 false tK rfl 1 TransStep2.one_ne (fun _ h => tK_ne' tK rfl h) _ en0

theorem hm0_19726 : ∀ T : Q, sub ratR (negQ n19726) zeroQ ≠ ratR.mul T T :=
  nonsq_of P19726 chk_19726 pos_19726 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ em0

theorem tr19726 : TorRel n19726 P19726 td19726 where
  r01a := rfl
  r01b := rfl
  r02a := rfl
  r02b := rfl
  r12a := rfl
  r12b := rfl

theorem n_ne : n19726 ≠ zeroQ :=
  normQ_ne_zero one_pos' (fun h => Nat.noConfusion (Int.ofNat.inj h))

theorem H19726 : Hyp n19726 P19726 td19726 :=
  ⟨chk_19726, pos_19726, tr19726, n_ne, h0n_19726, hn0_19726, hm0_19726⟩

end Tor19726

#print axioms Tor19726.negQ_n
#print axioms Tor19726.e0n
#print axioms Tor19726.e0m
#print axioms Tor19726.en0
#print axioms Tor19726.enm
#print axioms Tor19726.em0
#print axioms Tor19726.emn
#print axioms Tor19726.chk_19726
#print axioms Tor19726.pos_19726
#print axioms Tor19726.tK_ne'
#print axioms Tor19726.h0n_19726
#print axioms Tor19726.hn0_19726
#print axioms Tor19726.hm0_19726
#print axioms Tor19726.tr19726
#print axioms Tor19726.n_ne
#print axioms Tor19726.H19726

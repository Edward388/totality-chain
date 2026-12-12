/-
  bsd/Tor81959.lean — T39 (goal G289f-4h-5g, first piece): the torsion data StepN.TorData, the relations
  PtClsN2.TorRel and the hypotheses Rank3FinalN.Hyp for E_n, n = 81959, ps = [2, 41, 1999] (as bsd/TorGen,
  bsd/TorGen2 for n = 42486), all by rfl.
    td81959, tr81959, h0n_81959, hn0_81959, hm0_81959, H81959
  Lean 4 core plus bsd/TorGen, bsd/Rank3FinalN, bsd/QModelZ.
-/
import bsd.TorGen
import bsd.Rank3FinalN
import bsd.QModelZ

namespace Tor81959
open DetChain LibRing LibRat LibInt QModel QCls B5S SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN QModelZ TorGen

def n81959 : Q := nz 81959
def tK : List Bool := [false, true, true]
def fK : List Bool := [true, true, true]
def P81959 : List Nat := [2, 41, 1999]

theorem negQ_n : negQ n81959 = normQ (-81959) 1 one_pos' := negQ_nz 81959

theorem e0n : sub ratR zeroQ n81959 = castQ (clsL true P81959 tK * (1 * 1)) := cvalI 0 81959 _ rfl
theorem e0m : sub ratR zeroQ (negQ n81959) = castQ (clsL false P81959 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 0 (-81959) _ rfl
theorem en0 : sub ratR n81959 zeroQ = castQ (clsL false P81959 tK * (1 * 1)) := cvalI 81959 0 _ rfl
theorem enm : sub ratR n81959 (negQ n81959) = castQ (clsL false P81959 fK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 81959 (-81959) _ rfl
theorem em0 : sub ratR (negQ n81959) zeroQ = castQ (clsL true P81959 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-81959) 0 _ rfl
theorem emn : sub ratR (negQ n81959) n81959 = castQ (clsL true P81959 fK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-81959) 81959 _ rfl

/-- **The torsion data of E_81959.** -/
def td81959 : TorData n81959 P81959 where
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

theorem chk_81959 : chkL P81959 = true := rfl
theorem pos_81959 : posL P81959 = true := rfl

theorem tK_ne' (b : List Bool) (h : tK = b) (h' : b = zL P81959) : False :=
  Bool.noConfusion (congrArg (fun l => l.tail.headD false) (h.trans h'))

theorem h0n_81959 : ∀ T : Q, sub ratR zeroQ n81959 ≠ ratR.mul T T :=
  nonsq_of P81959 chk_81959 pos_81959 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ e0n

theorem hn0_81959 : ∀ T : Q, sub ratR n81959 zeroQ ≠ ratR.mul T T :=
  nonsq_of P81959 chk_81959 pos_81959 false tK rfl 1 TransStep2.one_ne (fun _ h => tK_ne' tK rfl h) _ en0

theorem hm0_81959 : ∀ T : Q, sub ratR (negQ n81959) zeroQ ≠ ratR.mul T T :=
  nonsq_of P81959 chk_81959 pos_81959 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ em0

theorem tr81959 : TorRel n81959 P81959 td81959 where
  r01a := rfl
  r01b := rfl
  r02a := rfl
  r02b := rfl
  r12a := rfl
  r12b := rfl

theorem n_ne : n81959 ≠ zeroQ :=
  normQ_ne_zero one_pos' (fun h => Nat.noConfusion (Int.ofNat.inj h))

theorem H81959 : Hyp n81959 P81959 td81959 :=
  ⟨chk_81959, pos_81959, tr81959, n_ne, h0n_81959, hn0_81959, hm0_81959⟩

end Tor81959

#print axioms Tor81959.negQ_n
#print axioms Tor81959.e0n
#print axioms Tor81959.e0m
#print axioms Tor81959.en0
#print axioms Tor81959.enm
#print axioms Tor81959.em0
#print axioms Tor81959.emn
#print axioms Tor81959.chk_81959
#print axioms Tor81959.pos_81959
#print axioms Tor81959.tK_ne'
#print axioms Tor81959.h0n_81959
#print axioms Tor81959.hn0_81959
#print axioms Tor81959.hm0_81959
#print axioms Tor81959.tr81959
#print axioms Tor81959.n_ne
#print axioms Tor81959.H81959

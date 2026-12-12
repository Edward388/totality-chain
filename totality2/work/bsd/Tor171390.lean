/-
  bsd/Tor171390.lean — T39 (goal G289f-4h-5g, first piece): the torsion data StepN.TorData, the relations
  PtClsN2.TorRel and the hypotheses Rank3FinalN.Hyp for E_n, n = 171390, ps = [2, 3, 5, 29, 197] (as bsd/TorGen,
  bsd/TorGen2 for n = 42486), all by rfl.
    td171390, tr171390, h0n_171390, hn0_171390, hm0_171390, H171390
  Lean 4 core plus bsd/TorGen, bsd/Rank3FinalN, bsd/QModelZ.
-/
import bsd.TorGen
import bsd.Rank3FinalN
import bsd.QModelZ

namespace Tor171390
open DetChain LibRing LibRat LibInt QModel QCls B5S SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN QModelZ TorGen

def n171390 : Q := nz 171390
def tK : List Bool := [true, true, true, true, true]
def fK : List Bool := [false, true, true, true, true]
def P171390 : List Nat := [2, 3, 5, 29, 197]

theorem negQ_n : negQ n171390 = normQ (-171390) 1 one_pos' := negQ_nz 171390

theorem e0n : sub ratR zeroQ n171390 = castQ (clsL true P171390 tK * (1 * 1)) := cvalI 0 171390 _ rfl
theorem e0m : sub ratR zeroQ (negQ n171390) = castQ (clsL false P171390 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 0 (-171390) _ rfl
theorem en0 : sub ratR n171390 zeroQ = castQ (clsL false P171390 tK * (1 * 1)) := cvalI 171390 0 _ rfl
theorem enm : sub ratR n171390 (negQ n171390) = castQ (clsL false P171390 fK * (2 * 2)) := by
  rw [negQ_n]; exact cvalI 171390 (-171390) _ rfl
theorem em0 : sub ratR (negQ n171390) zeroQ = castQ (clsL true P171390 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-171390) 0 _ rfl
theorem emn : sub ratR (negQ n171390) n171390 = castQ (clsL true P171390 fK * (2 * 2)) := by
  rw [negQ_n]; exact cvalI (-171390) 171390 _ rfl

/-- **The torsion data of E_171390.** -/
def td171390 : TorData n171390 P171390 where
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

theorem chk_171390 : chkL P171390 = true := rfl
theorem pos_171390 : posL P171390 = true := rfl

theorem tK_ne' (b : List Bool) (h : tK = b) (h' : b = zL P171390) : False :=
  Bool.noConfusion (congrArg (fun l => l.headD false) (h.trans h'))

theorem h0n_171390 : ∀ T : Q, sub ratR zeroQ n171390 ≠ ratR.mul T T :=
  nonsq_of P171390 chk_171390 pos_171390 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ e0n

theorem hn0_171390 : ∀ T : Q, sub ratR n171390 zeroQ ≠ ratR.mul T T :=
  nonsq_of P171390 chk_171390 pos_171390 false tK rfl 1 TransStep2.one_ne (fun _ h => tK_ne' tK rfl h) _ en0

theorem hm0_171390 : ∀ T : Q, sub ratR (negQ n171390) zeroQ ≠ ratR.mul T T :=
  nonsq_of P171390 chk_171390 pos_171390 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ em0

theorem tr171390 : TorRel n171390 P171390 td171390 where
  r01a := rfl
  r01b := rfl
  r02a := rfl
  r02b := rfl
  r12a := rfl
  r12b := rfl

theorem n_ne : n171390 ≠ zeroQ :=
  normQ_ne_zero one_pos' (fun h => Nat.noConfusion (Int.ofNat.inj h))

theorem H171390 : Hyp n171390 P171390 td171390 :=
  ⟨chk_171390, pos_171390, tr171390, n_ne, h0n_171390, hn0_171390, hm0_171390⟩

end Tor171390

#print axioms Tor171390.negQ_n
#print axioms Tor171390.e0n
#print axioms Tor171390.e0m
#print axioms Tor171390.en0
#print axioms Tor171390.enm
#print axioms Tor171390.em0
#print axioms Tor171390.emn
#print axioms Tor171390.chk_171390
#print axioms Tor171390.pos_171390
#print axioms Tor171390.tK_ne'
#print axioms Tor171390.h0n_171390
#print axioms Tor171390.hn0_171390
#print axioms Tor171390.hm0_171390
#print axioms Tor171390.tr171390
#print axioms Tor171390.n_ne
#print axioms Tor171390.H171390

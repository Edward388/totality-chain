/-
  bsd/Tor114086.lean — T39 (goal G289f-4h-5g, first piece): the torsion data StepN.TorData, the relations
  PtClsN2.TorRel and the hypotheses Rank3FinalN.Hyp for E_n, n = 114086, ps = [2, 7, 29, 281] (as bsd/TorGen,
  bsd/TorGen2 for n = 42486), all by rfl.
    td114086, tr114086, h0n_114086, hn0_114086, hm0_114086, H114086
  Lean 4 core plus bsd/TorGen, bsd/Rank3FinalN, bsd/QModelZ.
-/
import bsd.TorGen
import bsd.Rank3FinalN
import bsd.QModelZ

namespace Tor114086
open DetChain LibRing LibRat LibInt QModel QCls B5S SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN QModelZ TorGen

def n114086 : Q := nz 114086
def tK : List Bool := [true, true, true, true]
def fK : List Bool := [false, true, true, true]
def P114086 : List Nat := [2, 7, 29, 281]

theorem negQ_n : negQ n114086 = normQ (-114086) 1 one_pos' := negQ_nz 114086

theorem e0n : sub ratR zeroQ n114086 = castQ (clsL true P114086 tK * (1 * 1)) := cvalI 0 114086 _ rfl
theorem e0m : sub ratR zeroQ (negQ n114086) = castQ (clsL false P114086 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 0 (-114086) _ rfl
theorem en0 : sub ratR n114086 zeroQ = castQ (clsL false P114086 tK * (1 * 1)) := cvalI 114086 0 _ rfl
theorem enm : sub ratR n114086 (negQ n114086) = castQ (clsL false P114086 fK * (2 * 2)) := by
  rw [negQ_n]; exact cvalI 114086 (-114086) _ rfl
theorem em0 : sub ratR (negQ n114086) zeroQ = castQ (clsL true P114086 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-114086) 0 _ rfl
theorem emn : sub ratR (negQ n114086) n114086 = castQ (clsL true P114086 fK * (2 * 2)) := by
  rw [negQ_n]; exact cvalI (-114086) 114086 _ rfl

/-- **The torsion data of E_114086.** -/
def td114086 : TorData n114086 P114086 where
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

theorem chk_114086 : chkL P114086 = true := rfl
theorem pos_114086 : posL P114086 = true := rfl

theorem tK_ne' (b : List Bool) (h : tK = b) (h' : b = zL P114086) : False :=
  Bool.noConfusion (congrArg (fun l => l.headD false) (h.trans h'))

theorem h0n_114086 : ∀ T : Q, sub ratR zeroQ n114086 ≠ ratR.mul T T :=
  nonsq_of P114086 chk_114086 pos_114086 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ e0n

theorem hn0_114086 : ∀ T : Q, sub ratR n114086 zeroQ ≠ ratR.mul T T :=
  nonsq_of P114086 chk_114086 pos_114086 false tK rfl 1 TransStep2.one_ne (fun _ h => tK_ne' tK rfl h) _ en0

theorem hm0_114086 : ∀ T : Q, sub ratR (negQ n114086) zeroQ ≠ ratR.mul T T :=
  nonsq_of P114086 chk_114086 pos_114086 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ em0

theorem tr114086 : TorRel n114086 P114086 td114086 where
  r01a := rfl
  r01b := rfl
  r02a := rfl
  r02b := rfl
  r12a := rfl
  r12b := rfl

theorem n_ne : n114086 ≠ zeroQ :=
  normQ_ne_zero one_pos' (fun h => Nat.noConfusion (Int.ofNat.inj h))

theorem H114086 : Hyp n114086 P114086 td114086 :=
  ⟨chk_114086, pos_114086, tr114086, n_ne, h0n_114086, hn0_114086, hm0_114086⟩

end Tor114086

#print axioms Tor114086.negQ_n
#print axioms Tor114086.e0n
#print axioms Tor114086.e0m
#print axioms Tor114086.en0
#print axioms Tor114086.enm
#print axioms Tor114086.em0
#print axioms Tor114086.emn
#print axioms Tor114086.chk_114086
#print axioms Tor114086.pos_114086
#print axioms Tor114086.tK_ne'
#print axioms Tor114086.h0n_114086
#print axioms Tor114086.hn0_114086
#print axioms Tor114086.hm0_114086
#print axioms Tor114086.tr114086
#print axioms Tor114086.n_ne
#print axioms Tor114086.H114086

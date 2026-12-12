/-
  bsd/Tor114294.lean — T39 (goal G289f-4h-5g, first piece): the torsion data StepN.TorData, the relations
  PtClsN2.TorRel and the hypotheses Rank3FinalN.Hyp for E_n, n = 114294, ps = [2, 3, 43, 443] (as bsd/TorGen,
  bsd/TorGen2 for n = 42486), all by rfl.
    td114294, tr114294, h0n_114294, hn0_114294, hm0_114294, H114294
  Lean 4 core plus bsd/TorGen, bsd/Rank3FinalN, bsd/QModelZ.
-/
import bsd.TorGen
import bsd.Rank3FinalN
import bsd.QModelZ

namespace Tor114294
open DetChain LibRing LibRat LibInt QModel QCls B5S SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN QModelZ TorGen

def n114294 : Q := nz 114294
def tK : List Bool := [true, true, true, true]
def fK : List Bool := [false, true, true, true]
def P114294 : List Nat := [2, 3, 43, 443]

theorem negQ_n : negQ n114294 = normQ (-114294) 1 one_pos' := negQ_nz 114294

theorem e0n : sub ratR zeroQ n114294 = castQ (clsL true P114294 tK * (1 * 1)) := cvalI 0 114294 _ rfl
theorem e0m : sub ratR zeroQ (negQ n114294) = castQ (clsL false P114294 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 0 (-114294) _ rfl
theorem en0 : sub ratR n114294 zeroQ = castQ (clsL false P114294 tK * (1 * 1)) := cvalI 114294 0 _ rfl
theorem enm : sub ratR n114294 (negQ n114294) = castQ (clsL false P114294 fK * (2 * 2)) := by
  rw [negQ_n]; exact cvalI 114294 (-114294) _ rfl
theorem em0 : sub ratR (negQ n114294) zeroQ = castQ (clsL true P114294 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-114294) 0 _ rfl
theorem emn : sub ratR (negQ n114294) n114294 = castQ (clsL true P114294 fK * (2 * 2)) := by
  rw [negQ_n]; exact cvalI (-114294) 114294 _ rfl

/-- **The torsion data of E_114294.** -/
def td114294 : TorData n114294 P114294 where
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

theorem chk_114294 : chkL P114294 = true := rfl
theorem pos_114294 : posL P114294 = true := rfl

theorem tK_ne' (b : List Bool) (h : tK = b) (h' : b = zL P114294) : False :=
  Bool.noConfusion (congrArg (fun l => l.headD false) (h.trans h'))

theorem h0n_114294 : ∀ T : Q, sub ratR zeroQ n114294 ≠ ratR.mul T T :=
  nonsq_of P114294 chk_114294 pos_114294 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ e0n

theorem hn0_114294 : ∀ T : Q, sub ratR n114294 zeroQ ≠ ratR.mul T T :=
  nonsq_of P114294 chk_114294 pos_114294 false tK rfl 1 TransStep2.one_ne (fun _ h => tK_ne' tK rfl h) _ en0

theorem hm0_114294 : ∀ T : Q, sub ratR (negQ n114294) zeroQ ≠ ratR.mul T T :=
  nonsq_of P114294 chk_114294 pos_114294 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ em0

theorem tr114294 : TorRel n114294 P114294 td114294 where
  r01a := rfl
  r01b := rfl
  r02a := rfl
  r02b := rfl
  r12a := rfl
  r12b := rfl

theorem n_ne : n114294 ≠ zeroQ :=
  normQ_ne_zero one_pos' (fun h => Nat.noConfusion (Int.ofNat.inj h))

theorem H114294 : Hyp n114294 P114294 td114294 :=
  ⟨chk_114294, pos_114294, tr114294, n_ne, h0n_114294, hn0_114294, hm0_114294⟩

end Tor114294

#print axioms Tor114294.negQ_n
#print axioms Tor114294.e0n
#print axioms Tor114294.e0m
#print axioms Tor114294.en0
#print axioms Tor114294.enm
#print axioms Tor114294.em0
#print axioms Tor114294.emn
#print axioms Tor114294.chk_114294
#print axioms Tor114294.pos_114294
#print axioms Tor114294.tK_ne'
#print axioms Tor114294.h0n_114294
#print axioms Tor114294.hn0_114294
#print axioms Tor114294.hm0_114294
#print axioms Tor114294.tr114294
#print axioms Tor114294.n_ne
#print axioms Tor114294.H114294

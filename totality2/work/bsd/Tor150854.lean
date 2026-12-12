/-
  bsd/Tor150854.lean — T39 (goal G289f-4h-5g, first piece): the torsion data StepN.TorData, the relations
  PtClsN2.TorRel and the hypotheses Rank3FinalN.Hyp for E_n, n = 150854, ps = [2, 11, 6857] (as bsd/TorGen,
  bsd/TorGen2 for n = 42486), all by rfl.
    td150854, tr150854, h0n_150854, hn0_150854, hm0_150854, H150854
  Lean 4 core plus bsd/TorGen, bsd/Rank3FinalN, bsd/QModelZ.
-/
import bsd.TorGen
import bsd.Rank3FinalN
import bsd.QModelZ

namespace Tor150854
open DetChain LibRing LibRat LibInt QModel QCls B5S SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN QModelZ TorGen

def n150854 : Q := nz 150854
def tK : List Bool := [true, true, true]
def fK : List Bool := [false, true, true]
def P150854 : List Nat := [2, 11, 6857]

theorem negQ_n : negQ n150854 = normQ (-150854) 1 one_pos' := negQ_nz 150854

theorem e0n : sub ratR zeroQ n150854 = castQ (clsL true P150854 tK * (1 * 1)) := cvalI 0 150854 _ rfl
theorem e0m : sub ratR zeroQ (negQ n150854) = castQ (clsL false P150854 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 0 (-150854) _ rfl
theorem en0 : sub ratR n150854 zeroQ = castQ (clsL false P150854 tK * (1 * 1)) := cvalI 150854 0 _ rfl
theorem enm : sub ratR n150854 (negQ n150854) = castQ (clsL false P150854 fK * (2 * 2)) := by
  rw [negQ_n]; exact cvalI 150854 (-150854) _ rfl
theorem em0 : sub ratR (negQ n150854) zeroQ = castQ (clsL true P150854 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-150854) 0 _ rfl
theorem emn : sub ratR (negQ n150854) n150854 = castQ (clsL true P150854 fK * (2 * 2)) := by
  rw [negQ_n]; exact cvalI (-150854) 150854 _ rfl

/-- **The torsion data of E_150854.** -/
def td150854 : TorData n150854 P150854 where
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

theorem chk_150854 : chkL P150854 = true := rfl
theorem pos_150854 : posL P150854 = true := rfl

theorem tK_ne' (b : List Bool) (h : tK = b) (h' : b = zL P150854) : False :=
  Bool.noConfusion (congrArg (fun l => l.headD false) (h.trans h'))

theorem h0n_150854 : ∀ T : Q, sub ratR zeroQ n150854 ≠ ratR.mul T T :=
  nonsq_of P150854 chk_150854 pos_150854 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ e0n

theorem hn0_150854 : ∀ T : Q, sub ratR n150854 zeroQ ≠ ratR.mul T T :=
  nonsq_of P150854 chk_150854 pos_150854 false tK rfl 1 TransStep2.one_ne (fun _ h => tK_ne' tK rfl h) _ en0

theorem hm0_150854 : ∀ T : Q, sub ratR (negQ n150854) zeroQ ≠ ratR.mul T T :=
  nonsq_of P150854 chk_150854 pos_150854 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ em0

theorem tr150854 : TorRel n150854 P150854 td150854 where
  r01a := rfl
  r01b := rfl
  r02a := rfl
  r02b := rfl
  r12a := rfl
  r12b := rfl

theorem n_ne : n150854 ≠ zeroQ :=
  normQ_ne_zero one_pos' (fun h => Nat.noConfusion (Int.ofNat.inj h))

theorem H150854 : Hyp n150854 P150854 td150854 :=
  ⟨chk_150854, pos_150854, tr150854, n_ne, h0n_150854, hn0_150854, hm0_150854⟩

end Tor150854

#print axioms Tor150854.negQ_n
#print axioms Tor150854.e0n
#print axioms Tor150854.e0m
#print axioms Tor150854.en0
#print axioms Tor150854.enm
#print axioms Tor150854.em0
#print axioms Tor150854.emn
#print axioms Tor150854.chk_150854
#print axioms Tor150854.pos_150854
#print axioms Tor150854.tK_ne'
#print axioms Tor150854.h0n_150854
#print axioms Tor150854.hn0_150854
#print axioms Tor150854.hm0_150854
#print axioms Tor150854.tr150854
#print axioms Tor150854.n_ne
#print axioms Tor150854.H150854

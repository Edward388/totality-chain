/-
  bsd/Tor150990.lean — T39 (goal G289f-4h-5g, first piece): the torsion data StepN.TorData, the relations
  PtClsN2.TorRel and the hypotheses Rank3FinalN.Hyp for E_n, n = 150990, ps = [2, 3, 5, 7, 719] (as bsd/TorGen,
  bsd/TorGen2 for n = 42486), all by rfl.
    td150990, tr150990, h0n_150990, hn0_150990, hm0_150990, H150990
  Lean 4 core plus bsd/TorGen, bsd/Rank3FinalN, bsd/QModelZ.
-/
import bsd.TorGen
import bsd.Rank3FinalN
import bsd.QModelZ

namespace Tor150990
open DetChain LibRing LibRat LibInt QModel QCls B5S SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN QModelZ TorGen

def n150990 : Q := nz 150990
def tK : List Bool := [true, true, true, true, true]
def fK : List Bool := [false, true, true, true, true]
def P150990 : List Nat := [2, 3, 5, 7, 719]

theorem negQ_n : negQ n150990 = normQ (-150990) 1 one_pos' := negQ_nz 150990

theorem e0n : sub ratR zeroQ n150990 = castQ (clsL true P150990 tK * (1 * 1)) := cvalI 0 150990 _ rfl
theorem e0m : sub ratR zeroQ (negQ n150990) = castQ (clsL false P150990 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 0 (-150990) _ rfl
theorem en0 : sub ratR n150990 zeroQ = castQ (clsL false P150990 tK * (1 * 1)) := cvalI 150990 0 _ rfl
theorem enm : sub ratR n150990 (negQ n150990) = castQ (clsL false P150990 fK * (2 * 2)) := by
  rw [negQ_n]; exact cvalI 150990 (-150990) _ rfl
theorem em0 : sub ratR (negQ n150990) zeroQ = castQ (clsL true P150990 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-150990) 0 _ rfl
theorem emn : sub ratR (negQ n150990) n150990 = castQ (clsL true P150990 fK * (2 * 2)) := by
  rw [negQ_n]; exact cvalI (-150990) 150990 _ rfl

/-- **The torsion data of E_150990.** -/
def td150990 : TorData n150990 P150990 where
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

theorem chk_150990 : chkL P150990 = true := rfl
theorem pos_150990 : posL P150990 = true := rfl

theorem tK_ne' (b : List Bool) (h : tK = b) (h' : b = zL P150990) : False :=
  Bool.noConfusion (congrArg (fun l => l.headD false) (h.trans h'))

theorem h0n_150990 : ∀ T : Q, sub ratR zeroQ n150990 ≠ ratR.mul T T :=
  nonsq_of P150990 chk_150990 pos_150990 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ e0n

theorem hn0_150990 : ∀ T : Q, sub ratR n150990 zeroQ ≠ ratR.mul T T :=
  nonsq_of P150990 chk_150990 pos_150990 false tK rfl 1 TransStep2.one_ne (fun _ h => tK_ne' tK rfl h) _ en0

theorem hm0_150990 : ∀ T : Q, sub ratR (negQ n150990) zeroQ ≠ ratR.mul T T :=
  nonsq_of P150990 chk_150990 pos_150990 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ em0

theorem tr150990 : TorRel n150990 P150990 td150990 where
  r01a := rfl
  r01b := rfl
  r02a := rfl
  r02b := rfl
  r12a := rfl
  r12b := rfl

theorem n_ne : n150990 ≠ zeroQ :=
  normQ_ne_zero one_pos' (fun h => Nat.noConfusion (Int.ofNat.inj h))

theorem H150990 : Hyp n150990 P150990 td150990 :=
  ⟨chk_150990, pos_150990, tr150990, n_ne, h0n_150990, hn0_150990, hm0_150990⟩

end Tor150990

#print axioms Tor150990.negQ_n
#print axioms Tor150990.e0n
#print axioms Tor150990.e0m
#print axioms Tor150990.en0
#print axioms Tor150990.enm
#print axioms Tor150990.em0
#print axioms Tor150990.emn
#print axioms Tor150990.chk_150990
#print axioms Tor150990.pos_150990
#print axioms Tor150990.tK_ne'
#print axioms Tor150990.h0n_150990
#print axioms Tor150990.hn0_150990
#print axioms Tor150990.hm0_150990
#print axioms Tor150990.tr150990
#print axioms Tor150990.n_ne
#print axioms Tor150990.H150990

/-
  bsd/Tor46246.lean — T39 (goal G289f-4h-5g, first piece): the torsion data StepN.TorData, the relations
  PtClsN2.TorRel and the hypotheses Rank3FinalN.Hyp for E_n, n = 46246, ps = [2, 19, 1217] (as bsd/TorGen,
  bsd/TorGen2 for n = 42486), all by rfl.
    td46246, tr46246, h0n_46246, hn0_46246, hm0_46246, H46246
  Lean 4 core plus bsd/TorGen, bsd/Rank3FinalN, bsd/QModelZ.
-/
import bsd.TorGen
import bsd.Rank3FinalN
import bsd.QModelZ

namespace Tor46246
open DetChain LibRing LibRat LibInt QModel QCls B5S SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN QModelZ TorGen

def n46246 : Q := nz 46246
def tK : List Bool := [true, true, true]
def fK : List Bool := [false, true, true]
def P46246 : List Nat := [2, 19, 1217]

theorem negQ_n : negQ n46246 = normQ (-46246) 1 one_pos' := negQ_nz 46246

theorem e0n : sub ratR zeroQ n46246 = castQ (clsL true P46246 tK * (1 * 1)) := cvalI 0 46246 _ rfl
theorem e0m : sub ratR zeroQ (negQ n46246) = castQ (clsL false P46246 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 0 (-46246) _ rfl
theorem en0 : sub ratR n46246 zeroQ = castQ (clsL false P46246 tK * (1 * 1)) := cvalI 46246 0 _ rfl
theorem enm : sub ratR n46246 (negQ n46246) = castQ (clsL false P46246 fK * (2 * 2)) := by
  rw [negQ_n]; exact cvalI 46246 (-46246) _ rfl
theorem em0 : sub ratR (negQ n46246) zeroQ = castQ (clsL true P46246 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-46246) 0 _ rfl
theorem emn : sub ratR (negQ n46246) n46246 = castQ (clsL true P46246 fK * (2 * 2)) := by
  rw [negQ_n]; exact cvalI (-46246) 46246 _ rfl

/-- **The torsion data of E_46246.** -/
def td46246 : TorData n46246 P46246 where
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

theorem chk_46246 : chkL P46246 = true := rfl
theorem pos_46246 : posL P46246 = true := rfl

theorem tK_ne' (b : List Bool) (h : tK = b) (h' : b = zL P46246) : False :=
  Bool.noConfusion (congrArg (fun l => l.headD false) (h.trans h'))

theorem h0n_46246 : ∀ T : Q, sub ratR zeroQ n46246 ≠ ratR.mul T T :=
  nonsq_of P46246 chk_46246 pos_46246 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ e0n

theorem hn0_46246 : ∀ T : Q, sub ratR n46246 zeroQ ≠ ratR.mul T T :=
  nonsq_of P46246 chk_46246 pos_46246 false tK rfl 1 TransStep2.one_ne (fun _ h => tK_ne' tK rfl h) _ en0

theorem hm0_46246 : ∀ T : Q, sub ratR (negQ n46246) zeroQ ≠ ratR.mul T T :=
  nonsq_of P46246 chk_46246 pos_46246 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ em0

theorem tr46246 : TorRel n46246 P46246 td46246 where
  r01a := rfl
  r01b := rfl
  r02a := rfl
  r02b := rfl
  r12a := rfl
  r12b := rfl

theorem n_ne : n46246 ≠ zeroQ :=
  normQ_ne_zero one_pos' (fun h => Nat.noConfusion (Int.ofNat.inj h))

theorem H46246 : Hyp n46246 P46246 td46246 :=
  ⟨chk_46246, pos_46246, tr46246, n_ne, h0n_46246, hn0_46246, hm0_46246⟩

end Tor46246

#print axioms Tor46246.negQ_n
#print axioms Tor46246.e0n
#print axioms Tor46246.e0m
#print axioms Tor46246.en0
#print axioms Tor46246.enm
#print axioms Tor46246.em0
#print axioms Tor46246.emn
#print axioms Tor46246.chk_46246
#print axioms Tor46246.pos_46246
#print axioms Tor46246.tK_ne'
#print axioms Tor46246.h0n_46246
#print axioms Tor46246.hn0_46246
#print axioms Tor46246.hm0_46246
#print axioms Tor46246.tr46246
#print axioms Tor46246.n_ne
#print axioms Tor46246.H46246

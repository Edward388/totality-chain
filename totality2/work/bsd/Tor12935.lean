/-
  bsd/Tor12935.lean — T39 (goal G289f-4h-5g, first piece): the torsion data StepN.TorData, the relations
  PtClsN2.TorRel and the hypotheses Rank3FinalN.Hyp for E_n, n = 12935, ps = [2, 5, 13, 199] (as bsd/TorGen,
  bsd/TorGen2 for n = 42486), all by rfl.
    td12935, tr12935, h0n_12935, hn0_12935, hm0_12935, H12935
  Lean 4 core plus bsd/TorGen, bsd/Rank3FinalN, bsd/QModelZ.
-/
import bsd.TorGen
import bsd.Rank3FinalN
import bsd.QModelZ

namespace Tor12935
open DetChain LibRing LibRat LibInt QModel QCls B5S SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN QModelZ TorGen

def n12935 : Q := nz 12935
def tK : List Bool := [false, true, true, true]
def fK : List Bool := [true, true, true, true]
def P12935 : List Nat := [2, 5, 13, 199]

theorem negQ_n : negQ n12935 = normQ (-12935) 1 one_pos' := negQ_nz 12935

theorem e0n : sub ratR zeroQ n12935 = castQ (clsL true P12935 tK * (1 * 1)) := cvalI 0 12935 _ rfl
theorem e0m : sub ratR zeroQ (negQ n12935) = castQ (clsL false P12935 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 0 (-12935) _ rfl
theorem en0 : sub ratR n12935 zeroQ = castQ (clsL false P12935 tK * (1 * 1)) := cvalI 12935 0 _ rfl
theorem enm : sub ratR n12935 (negQ n12935) = castQ (clsL false P12935 fK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 12935 (-12935) _ rfl
theorem em0 : sub ratR (negQ n12935) zeroQ = castQ (clsL true P12935 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-12935) 0 _ rfl
theorem emn : sub ratR (negQ n12935) n12935 = castQ (clsL true P12935 fK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-12935) 12935 _ rfl

/-- **The torsion data of E_12935.** -/
def td12935 : TorData n12935 P12935 where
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

theorem chk_12935 : chkL P12935 = true := rfl
theorem pos_12935 : posL P12935 = true := rfl

theorem tK_ne' (b : List Bool) (h : tK = b) (h' : b = zL P12935) : False :=
  Bool.noConfusion (congrArg (fun l => l.tail.headD false) (h.trans h'))

theorem h0n_12935 : ∀ T : Q, sub ratR zeroQ n12935 ≠ ratR.mul T T :=
  nonsq_of P12935 chk_12935 pos_12935 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ e0n

theorem hn0_12935 : ∀ T : Q, sub ratR n12935 zeroQ ≠ ratR.mul T T :=
  nonsq_of P12935 chk_12935 pos_12935 false tK rfl 1 TransStep2.one_ne (fun _ h => tK_ne' tK rfl h) _ en0

theorem hm0_12935 : ∀ T : Q, sub ratR (negQ n12935) zeroQ ≠ ratR.mul T T :=
  nonsq_of P12935 chk_12935 pos_12935 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ em0

theorem tr12935 : TorRel n12935 P12935 td12935 where
  r01a := rfl
  r01b := rfl
  r02a := rfl
  r02b := rfl
  r12a := rfl
  r12b := rfl

theorem n_ne : n12935 ≠ zeroQ :=
  normQ_ne_zero one_pos' (fun h => Nat.noConfusion (Int.ofNat.inj h))

theorem H12935 : Hyp n12935 P12935 td12935 :=
  ⟨chk_12935, pos_12935, tr12935, n_ne, h0n_12935, hn0_12935, hm0_12935⟩

end Tor12935

#print axioms Tor12935.negQ_n
#print axioms Tor12935.e0n
#print axioms Tor12935.e0m
#print axioms Tor12935.en0
#print axioms Tor12935.enm
#print axioms Tor12935.em0
#print axioms Tor12935.emn
#print axioms Tor12935.chk_12935
#print axioms Tor12935.pos_12935
#print axioms Tor12935.tK_ne'
#print axioms Tor12935.h0n_12935
#print axioms Tor12935.hn0_12935
#print axioms Tor12935.hm0_12935
#print axioms Tor12935.tr12935
#print axioms Tor12935.n_ne
#print axioms Tor12935.H12935

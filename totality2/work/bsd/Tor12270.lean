/-
  bsd/Tor12270.lean — T39 (goal G289f-4h-5g, first piece): the torsion data StepN.TorData, the relations
  PtClsN2.TorRel and the hypotheses Rank3FinalN.Hyp for E_n, n = 12270, ps = [2, 3, 5, 409] (as bsd/TorGen,
  bsd/TorGen2 for n = 42486), all by rfl.
    td12270, tr12270, h0n_12270, hn0_12270, hm0_12270, H12270
  Lean 4 core plus bsd/TorGen, bsd/Rank3FinalN, bsd/QModelZ.
-/
import bsd.TorGen
import bsd.Rank3FinalN
import bsd.QModelZ

namespace Tor12270
open DetChain LibRing LibRat LibInt QModel QCls B5S SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN QModelZ TorGen

def n12270 : Q := nz 12270
def tK : List Bool := [true, true, true, true]
def fK : List Bool := [false, true, true, true]
def P12270 : List Nat := [2, 3, 5, 409]

theorem negQ_n : negQ n12270 = normQ (-12270) 1 one_pos' := negQ_nz 12270

theorem e0n : sub ratR zeroQ n12270 = castQ (clsL true P12270 tK * (1 * 1)) := cvalI 0 12270 _ rfl
theorem e0m : sub ratR zeroQ (negQ n12270) = castQ (clsL false P12270 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 0 (-12270) _ rfl
theorem en0 : sub ratR n12270 zeroQ = castQ (clsL false P12270 tK * (1 * 1)) := cvalI 12270 0 _ rfl
theorem enm : sub ratR n12270 (negQ n12270) = castQ (clsL false P12270 fK * (2 * 2)) := by
  rw [negQ_n]; exact cvalI 12270 (-12270) _ rfl
theorem em0 : sub ratR (negQ n12270) zeroQ = castQ (clsL true P12270 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-12270) 0 _ rfl
theorem emn : sub ratR (negQ n12270) n12270 = castQ (clsL true P12270 fK * (2 * 2)) := by
  rw [negQ_n]; exact cvalI (-12270) 12270 _ rfl

/-- **The torsion data of E_12270.** -/
def td12270 : TorData n12270 P12270 where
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

theorem chk_12270 : chkL P12270 = true := rfl
theorem pos_12270 : posL P12270 = true := rfl

theorem tK_ne' (b : List Bool) (h : tK = b) (h' : b = zL P12270) : False :=
  Bool.noConfusion (congrArg (fun l => l.headD false) (h.trans h'))

theorem h0n_12270 : ∀ T : Q, sub ratR zeroQ n12270 ≠ ratR.mul T T :=
  nonsq_of P12270 chk_12270 pos_12270 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ e0n

theorem hn0_12270 : ∀ T : Q, sub ratR n12270 zeroQ ≠ ratR.mul T T :=
  nonsq_of P12270 chk_12270 pos_12270 false tK rfl 1 TransStep2.one_ne (fun _ h => tK_ne' tK rfl h) _ en0

theorem hm0_12270 : ∀ T : Q, sub ratR (negQ n12270) zeroQ ≠ ratR.mul T T :=
  nonsq_of P12270 chk_12270 pos_12270 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ em0

theorem tr12270 : TorRel n12270 P12270 td12270 where
  r01a := rfl
  r01b := rfl
  r02a := rfl
  r02b := rfl
  r12a := rfl
  r12b := rfl

theorem n_ne : n12270 ≠ zeroQ :=
  normQ_ne_zero one_pos' (fun h => Nat.noConfusion (Int.ofNat.inj h))

theorem H12270 : Hyp n12270 P12270 td12270 :=
  ⟨chk_12270, pos_12270, tr12270, n_ne, h0n_12270, hn0_12270, hm0_12270⟩

end Tor12270

#print axioms Tor12270.negQ_n
#print axioms Tor12270.e0n
#print axioms Tor12270.e0m
#print axioms Tor12270.en0
#print axioms Tor12270.enm
#print axioms Tor12270.em0
#print axioms Tor12270.emn
#print axioms Tor12270.chk_12270
#print axioms Tor12270.pos_12270
#print axioms Tor12270.tK_ne'
#print axioms Tor12270.h0n_12270
#print axioms Tor12270.hn0_12270
#print axioms Tor12270.hm0_12270
#print axioms Tor12270.tr12270
#print axioms Tor12270.n_ne
#print axioms Tor12270.H12270

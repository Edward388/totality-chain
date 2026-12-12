/-
  bsd/Tor12534.lean — T39 (goal G289f-4h-5g, first piece): the torsion data StepN.TorData, the relations
  PtClsN2.TorRel and the hypotheses Rank3FinalN.Hyp for E_n, n = 12534, ps = [2, 3, 2089] (as bsd/TorGen,
  bsd/TorGen2 for n = 42486), all by rfl.
    td12534, tr12534, h0n_12534, hn0_12534, hm0_12534, H12534
  Lean 4 core plus bsd/TorGen, bsd/Rank3FinalN, bsd/QModelZ.
-/
import bsd.TorGen
import bsd.Rank3FinalN
import bsd.QModelZ

namespace Tor12534
open DetChain LibRing LibRat LibInt QModel QCls B5S SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN QModelZ TorGen

def n12534 : Q := nz 12534
def tK : List Bool := [true, true, true]
def fK : List Bool := [false, true, true]
def P12534 : List Nat := [2, 3, 2089]

theorem negQ_n : negQ n12534 = normQ (-12534) 1 one_pos' := negQ_nz 12534

theorem e0n : sub ratR zeroQ n12534 = castQ (clsL true P12534 tK * (1 * 1)) := cvalI 0 12534 _ rfl
theorem e0m : sub ratR zeroQ (negQ n12534) = castQ (clsL false P12534 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 0 (-12534) _ rfl
theorem en0 : sub ratR n12534 zeroQ = castQ (clsL false P12534 tK * (1 * 1)) := cvalI 12534 0 _ rfl
theorem enm : sub ratR n12534 (negQ n12534) = castQ (clsL false P12534 fK * (2 * 2)) := by
  rw [negQ_n]; exact cvalI 12534 (-12534) _ rfl
theorem em0 : sub ratR (negQ n12534) zeroQ = castQ (clsL true P12534 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-12534) 0 _ rfl
theorem emn : sub ratR (negQ n12534) n12534 = castQ (clsL true P12534 fK * (2 * 2)) := by
  rw [negQ_n]; exact cvalI (-12534) 12534 _ rfl

/-- **The torsion data of E_12534.** -/
def td12534 : TorData n12534 P12534 where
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

theorem chk_12534 : chkL P12534 = true := rfl
theorem pos_12534 : posL P12534 = true := rfl

theorem tK_ne' (b : List Bool) (h : tK = b) (h' : b = zL P12534) : False :=
  Bool.noConfusion (congrArg (fun l => l.headD false) (h.trans h'))

theorem h0n_12534 : ∀ T : Q, sub ratR zeroQ n12534 ≠ ratR.mul T T :=
  nonsq_of P12534 chk_12534 pos_12534 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ e0n

theorem hn0_12534 : ∀ T : Q, sub ratR n12534 zeroQ ≠ ratR.mul T T :=
  nonsq_of P12534 chk_12534 pos_12534 false tK rfl 1 TransStep2.one_ne (fun _ h => tK_ne' tK rfl h) _ en0

theorem hm0_12534 : ∀ T : Q, sub ratR (negQ n12534) zeroQ ≠ ratR.mul T T :=
  nonsq_of P12534 chk_12534 pos_12534 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ em0

theorem tr12534 : TorRel n12534 P12534 td12534 where
  r01a := rfl
  r01b := rfl
  r02a := rfl
  r02b := rfl
  r12a := rfl
  r12b := rfl

theorem n_ne : n12534 ≠ zeroQ :=
  normQ_ne_zero one_pos' (fun h => Nat.noConfusion (Int.ofNat.inj h))

theorem H12534 : Hyp n12534 P12534 td12534 :=
  ⟨chk_12534, pos_12534, tr12534, n_ne, h0n_12534, hn0_12534, hm0_12534⟩

end Tor12534

#print axioms Tor12534.negQ_n
#print axioms Tor12534.e0n
#print axioms Tor12534.e0m
#print axioms Tor12534.en0
#print axioms Tor12534.enm
#print axioms Tor12534.em0
#print axioms Tor12534.emn
#print axioms Tor12534.chk_12534
#print axioms Tor12534.pos_12534
#print axioms Tor12534.tK_ne'
#print axioms Tor12534.h0n_12534
#print axioms Tor12534.hn0_12534
#print axioms Tor12534.hm0_12534
#print axioms Tor12534.tr12534
#print axioms Tor12534.n_ne
#print axioms Tor12534.H12534

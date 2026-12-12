/-
  bsd/Tor12166.lean — T39 (goal G289f-4h-5g, first piece): the torsion data StepN.TorData, the relations
  PtClsN2.TorRel and the hypotheses Rank3FinalN.Hyp for E_n, n = 12166, ps = [2, 7, 11, 79] (as bsd/TorGen,
  bsd/TorGen2 for n = 42486), all by rfl.
    td12166, tr12166, h0n_12166, hn0_12166, hm0_12166, H12166
  Lean 4 core plus bsd/TorGen, bsd/Rank3FinalN, bsd/QModelZ.
-/
import bsd.TorGen
import bsd.Rank3FinalN
import bsd.QModelZ

namespace Tor12166
open DetChain LibRing LibRat LibInt QModel QCls B5S SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN QModelZ TorGen

def n12166 : Q := nz 12166
def tK : List Bool := [true, true, true, true]
def fK : List Bool := [false, true, true, true]
def P12166 : List Nat := [2, 7, 11, 79]

theorem negQ_n : negQ n12166 = normQ (-12166) 1 one_pos' := negQ_nz 12166

theorem e0n : sub ratR zeroQ n12166 = castQ (clsL true P12166 tK * (1 * 1)) := cvalI 0 12166 _ rfl
theorem e0m : sub ratR zeroQ (negQ n12166) = castQ (clsL false P12166 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 0 (-12166) _ rfl
theorem en0 : sub ratR n12166 zeroQ = castQ (clsL false P12166 tK * (1 * 1)) := cvalI 12166 0 _ rfl
theorem enm : sub ratR n12166 (negQ n12166) = castQ (clsL false P12166 fK * (2 * 2)) := by
  rw [negQ_n]; exact cvalI 12166 (-12166) _ rfl
theorem em0 : sub ratR (negQ n12166) zeroQ = castQ (clsL true P12166 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-12166) 0 _ rfl
theorem emn : sub ratR (negQ n12166) n12166 = castQ (clsL true P12166 fK * (2 * 2)) := by
  rw [negQ_n]; exact cvalI (-12166) 12166 _ rfl

/-- **The torsion data of E_12166.** -/
def td12166 : TorData n12166 P12166 where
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

theorem chk_12166 : chkL P12166 = true := rfl
theorem pos_12166 : posL P12166 = true := rfl

theorem tK_ne' (b : List Bool) (h : tK = b) (h' : b = zL P12166) : False :=
  Bool.noConfusion (congrArg (fun l => l.headD false) (h.trans h'))

theorem h0n_12166 : ∀ T : Q, sub ratR zeroQ n12166 ≠ ratR.mul T T :=
  nonsq_of P12166 chk_12166 pos_12166 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ e0n

theorem hn0_12166 : ∀ T : Q, sub ratR n12166 zeroQ ≠ ratR.mul T T :=
  nonsq_of P12166 chk_12166 pos_12166 false tK rfl 1 TransStep2.one_ne (fun _ h => tK_ne' tK rfl h) _ en0

theorem hm0_12166 : ∀ T : Q, sub ratR (negQ n12166) zeroQ ≠ ratR.mul T T :=
  nonsq_of P12166 chk_12166 pos_12166 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ em0

theorem tr12166 : TorRel n12166 P12166 td12166 where
  r01a := rfl
  r01b := rfl
  r02a := rfl
  r02b := rfl
  r12a := rfl
  r12b := rfl

theorem n_ne : n12166 ≠ zeroQ :=
  normQ_ne_zero one_pos' (fun h => Nat.noConfusion (Int.ofNat.inj h))

theorem H12166 : Hyp n12166 P12166 td12166 :=
  ⟨chk_12166, pos_12166, tr12166, n_ne, h0n_12166, hn0_12166, hm0_12166⟩

end Tor12166

#print axioms Tor12166.negQ_n
#print axioms Tor12166.e0n
#print axioms Tor12166.e0m
#print axioms Tor12166.en0
#print axioms Tor12166.enm
#print axioms Tor12166.em0
#print axioms Tor12166.emn
#print axioms Tor12166.chk_12166
#print axioms Tor12166.pos_12166
#print axioms Tor12166.tK_ne'
#print axioms Tor12166.h0n_12166
#print axioms Tor12166.hn0_12166
#print axioms Tor12166.hm0_12166
#print axioms Tor12166.tr12166
#print axioms Tor12166.n_ne
#print axioms Tor12166.H12166

/-
  bsd/Tor134246.lean — T39 (goal G289f-4h-5g, first piece): the torsion data StepN.TorData, the relations
  PtClsN2.TorRel and the hypotheses Rank3FinalN.Hyp for E_n, n = 134246, ps = [2, 7, 43, 223] (as bsd/TorGen,
  bsd/TorGen2 for n = 42486), all by rfl.
    td134246, tr134246, h0n_134246, hn0_134246, hm0_134246, H134246
  Lean 4 core plus bsd/TorGen, bsd/Rank3FinalN, bsd/QModelZ.
-/
import bsd.TorGen
import bsd.Rank3FinalN
import bsd.QModelZ

namespace Tor134246
open DetChain LibRing LibRat LibInt QModel QCls B5S SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN QModelZ TorGen

def n134246 : Q := nz 134246
def tK : List Bool := [true, true, true, true]
def fK : List Bool := [false, true, true, true]
def P134246 : List Nat := [2, 7, 43, 223]

theorem negQ_n : negQ n134246 = normQ (-134246) 1 one_pos' := negQ_nz 134246

theorem e0n : sub ratR zeroQ n134246 = castQ (clsL true P134246 tK * (1 * 1)) := cvalI 0 134246 _ rfl
theorem e0m : sub ratR zeroQ (negQ n134246) = castQ (clsL false P134246 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 0 (-134246) _ rfl
theorem en0 : sub ratR n134246 zeroQ = castQ (clsL false P134246 tK * (1 * 1)) := cvalI 134246 0 _ rfl
theorem enm : sub ratR n134246 (negQ n134246) = castQ (clsL false P134246 fK * (2 * 2)) := by
  rw [negQ_n]; exact cvalI 134246 (-134246) _ rfl
theorem em0 : sub ratR (negQ n134246) zeroQ = castQ (clsL true P134246 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-134246) 0 _ rfl
theorem emn : sub ratR (negQ n134246) n134246 = castQ (clsL true P134246 fK * (2 * 2)) := by
  rw [negQ_n]; exact cvalI (-134246) 134246 _ rfl

/-- **The torsion data of E_134246.** -/
def td134246 : TorData n134246 P134246 where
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

theorem chk_134246 : chkL P134246 = true := rfl
theorem pos_134246 : posL P134246 = true := rfl

theorem tK_ne' (b : List Bool) (h : tK = b) (h' : b = zL P134246) : False :=
  Bool.noConfusion (congrArg (fun l => l.headD false) (h.trans h'))

theorem h0n_134246 : ∀ T : Q, sub ratR zeroQ n134246 ≠ ratR.mul T T :=
  nonsq_of P134246 chk_134246 pos_134246 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ e0n

theorem hn0_134246 : ∀ T : Q, sub ratR n134246 zeroQ ≠ ratR.mul T T :=
  nonsq_of P134246 chk_134246 pos_134246 false tK rfl 1 TransStep2.one_ne (fun _ h => tK_ne' tK rfl h) _ en0

theorem hm0_134246 : ∀ T : Q, sub ratR (negQ n134246) zeroQ ≠ ratR.mul T T :=
  nonsq_of P134246 chk_134246 pos_134246 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ em0

theorem tr134246 : TorRel n134246 P134246 td134246 where
  r01a := rfl
  r01b := rfl
  r02a := rfl
  r02b := rfl
  r12a := rfl
  r12b := rfl

theorem n_ne : n134246 ≠ zeroQ :=
  normQ_ne_zero one_pos' (fun h => Nat.noConfusion (Int.ofNat.inj h))

theorem H134246 : Hyp n134246 P134246 td134246 :=
  ⟨chk_134246, pos_134246, tr134246, n_ne, h0n_134246, hn0_134246, hm0_134246⟩

end Tor134246

#print axioms Tor134246.negQ_n
#print axioms Tor134246.e0n
#print axioms Tor134246.e0m
#print axioms Tor134246.en0
#print axioms Tor134246.enm
#print axioms Tor134246.em0
#print axioms Tor134246.emn
#print axioms Tor134246.chk_134246
#print axioms Tor134246.pos_134246
#print axioms Tor134246.tK_ne'
#print axioms Tor134246.h0n_134246
#print axioms Tor134246.hn0_134246
#print axioms Tor134246.hm0_134246
#print axioms Tor134246.tr134246
#print axioms Tor134246.n_ne
#print axioms Tor134246.H134246

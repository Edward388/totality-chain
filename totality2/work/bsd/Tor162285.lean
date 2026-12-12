/-
  bsd/Tor162285.lean — T39 (goal G289f-4h-5g, first piece): the torsion data StepN.TorData, the relations
  PtClsN2.TorRel and the hypotheses Rank3FinalN.Hyp for E_n, n = 162285, ps = [2, 3, 5, 31, 349] (as bsd/TorGen,
  bsd/TorGen2 for n = 42486), all by rfl.
    td162285, tr162285, h0n_162285, hn0_162285, hm0_162285, H162285
  Lean 4 core plus bsd/TorGen, bsd/Rank3FinalN, bsd/QModelZ.
-/
import bsd.TorGen
import bsd.Rank3FinalN
import bsd.QModelZ

namespace Tor162285
open DetChain LibRing LibRat LibInt QModel QCls B5S SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN QModelZ TorGen

def n162285 : Q := nz 162285
def tK : List Bool := [false, true, true, true, true]
def fK : List Bool := [true, true, true, true, true]
def P162285 : List Nat := [2, 3, 5, 31, 349]

theorem negQ_n : negQ n162285 = normQ (-162285) 1 one_pos' := negQ_nz 162285

theorem e0n : sub ratR zeroQ n162285 = castQ (clsL true P162285 tK * (1 * 1)) := cvalI 0 162285 _ rfl
theorem e0m : sub ratR zeroQ (negQ n162285) = castQ (clsL false P162285 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 0 (-162285) _ rfl
theorem en0 : sub ratR n162285 zeroQ = castQ (clsL false P162285 tK * (1 * 1)) := cvalI 162285 0 _ rfl
theorem enm : sub ratR n162285 (negQ n162285) = castQ (clsL false P162285 fK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 162285 (-162285) _ rfl
theorem em0 : sub ratR (negQ n162285) zeroQ = castQ (clsL true P162285 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-162285) 0 _ rfl
theorem emn : sub ratR (negQ n162285) n162285 = castQ (clsL true P162285 fK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-162285) 162285 _ rfl

/-- **The torsion data of E_162285.** -/
def td162285 : TorData n162285 P162285 where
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

theorem chk_162285 : chkL P162285 = true := rfl
theorem pos_162285 : posL P162285 = true := rfl

theorem tK_ne' (b : List Bool) (h : tK = b) (h' : b = zL P162285) : False :=
  Bool.noConfusion (congrArg (fun l => l.tail.headD false) (h.trans h'))

theorem h0n_162285 : ∀ T : Q, sub ratR zeroQ n162285 ≠ ratR.mul T T :=
  nonsq_of P162285 chk_162285 pos_162285 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ e0n

theorem hn0_162285 : ∀ T : Q, sub ratR n162285 zeroQ ≠ ratR.mul T T :=
  nonsq_of P162285 chk_162285 pos_162285 false tK rfl 1 TransStep2.one_ne (fun _ h => tK_ne' tK rfl h) _ en0

theorem hm0_162285 : ∀ T : Q, sub ratR (negQ n162285) zeroQ ≠ ratR.mul T T :=
  nonsq_of P162285 chk_162285 pos_162285 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ em0

theorem tr162285 : TorRel n162285 P162285 td162285 where
  r01a := rfl
  r01b := rfl
  r02a := rfl
  r02b := rfl
  r12a := rfl
  r12b := rfl

theorem n_ne : n162285 ≠ zeroQ :=
  normQ_ne_zero one_pos' (fun h => Nat.noConfusion (Int.ofNat.inj h))

theorem H162285 : Hyp n162285 P162285 td162285 :=
  ⟨chk_162285, pos_162285, tr162285, n_ne, h0n_162285, hn0_162285, hm0_162285⟩

end Tor162285

#print axioms Tor162285.negQ_n
#print axioms Tor162285.e0n
#print axioms Tor162285.e0m
#print axioms Tor162285.en0
#print axioms Tor162285.enm
#print axioms Tor162285.em0
#print axioms Tor162285.emn
#print axioms Tor162285.chk_162285
#print axioms Tor162285.pos_162285
#print axioms Tor162285.tK_ne'
#print axioms Tor162285.h0n_162285
#print axioms Tor162285.hn0_162285
#print axioms Tor162285.hm0_162285
#print axioms Tor162285.tr162285
#print axioms Tor162285.n_ne
#print axioms Tor162285.H162285

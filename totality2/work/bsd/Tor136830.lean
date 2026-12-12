/-
  bsd/Tor136830.lean — T39 (goal G289f-4h-5g, first piece): the torsion data StepN.TorData, the relations
  PtClsN2.TorRel and the hypotheses Rank3FinalN.Hyp for E_n, n = 136830, ps = [2, 3, 5, 4561] (as bsd/TorGen,
  bsd/TorGen2 for n = 42486), all by rfl.
    td136830, tr136830, h0n_136830, hn0_136830, hm0_136830, H136830
  Lean 4 core plus bsd/TorGen, bsd/Rank3FinalN, bsd/QModelZ.
-/
import bsd.TorGen
import bsd.Rank3FinalN
import bsd.QModelZ

namespace Tor136830
open DetChain LibRing LibRat LibInt QModel QCls B5S SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN QModelZ TorGen

def n136830 : Q := nz 136830
def tK : List Bool := [true, true, true, true]
def fK : List Bool := [false, true, true, true]
def P136830 : List Nat := [2, 3, 5, 4561]

theorem negQ_n : negQ n136830 = normQ (-136830) 1 one_pos' := negQ_nz 136830

theorem e0n : sub ratR zeroQ n136830 = castQ (clsL true P136830 tK * (1 * 1)) := cvalI 0 136830 _ rfl
theorem e0m : sub ratR zeroQ (negQ n136830) = castQ (clsL false P136830 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 0 (-136830) _ rfl
theorem en0 : sub ratR n136830 zeroQ = castQ (clsL false P136830 tK * (1 * 1)) := cvalI 136830 0 _ rfl
theorem enm : sub ratR n136830 (negQ n136830) = castQ (clsL false P136830 fK * (2 * 2)) := by
  rw [negQ_n]; exact cvalI 136830 (-136830) _ rfl
theorem em0 : sub ratR (negQ n136830) zeroQ = castQ (clsL true P136830 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-136830) 0 _ rfl
theorem emn : sub ratR (negQ n136830) n136830 = castQ (clsL true P136830 fK * (2 * 2)) := by
  rw [negQ_n]; exact cvalI (-136830) 136830 _ rfl

/-- **The torsion data of E_136830.** -/
def td136830 : TorData n136830 P136830 where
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

theorem chk_136830 : chkL P136830 = true := rfl
theorem pos_136830 : posL P136830 = true := rfl

theorem tK_ne' (b : List Bool) (h : tK = b) (h' : b = zL P136830) : False :=
  Bool.noConfusion (congrArg (fun l => l.headD false) (h.trans h'))

theorem h0n_136830 : ∀ T : Q, sub ratR zeroQ n136830 ≠ ratR.mul T T :=
  nonsq_of P136830 chk_136830 pos_136830 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ e0n

theorem hn0_136830 : ∀ T : Q, sub ratR n136830 zeroQ ≠ ratR.mul T T :=
  nonsq_of P136830 chk_136830 pos_136830 false tK rfl 1 TransStep2.one_ne (fun _ h => tK_ne' tK rfl h) _ en0

theorem hm0_136830 : ∀ T : Q, sub ratR (negQ n136830) zeroQ ≠ ratR.mul T T :=
  nonsq_of P136830 chk_136830 pos_136830 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ em0

theorem tr136830 : TorRel n136830 P136830 td136830 where
  r01a := rfl
  r01b := rfl
  r02a := rfl
  r02b := rfl
  r12a := rfl
  r12b := rfl

theorem n_ne : n136830 ≠ zeroQ :=
  normQ_ne_zero one_pos' (fun h => Nat.noConfusion (Int.ofNat.inj h))

theorem H136830 : Hyp n136830 P136830 td136830 :=
  ⟨chk_136830, pos_136830, tr136830, n_ne, h0n_136830, hn0_136830, hm0_136830⟩

end Tor136830

#print axioms Tor136830.negQ_n
#print axioms Tor136830.e0n
#print axioms Tor136830.e0m
#print axioms Tor136830.en0
#print axioms Tor136830.enm
#print axioms Tor136830.em0
#print axioms Tor136830.emn
#print axioms Tor136830.chk_136830
#print axioms Tor136830.pos_136830
#print axioms Tor136830.tK_ne'
#print axioms Tor136830.h0n_136830
#print axioms Tor136830.hn0_136830
#print axioms Tor136830.hm0_136830
#print axioms Tor136830.tr136830
#print axioms Tor136830.n_ne
#print axioms Tor136830.H136830

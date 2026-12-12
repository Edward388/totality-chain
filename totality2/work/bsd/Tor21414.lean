/-
  bsd/Tor21414.lean — T39 (goal G289f-4h-5g, first piece): the torsion data StepN.TorData, the relations
  PtClsN2.TorRel and the hypotheses Rank3FinalN.Hyp for E_n, n = 21414, ps = [2, 3, 43, 83] (as bsd/TorGen,
  bsd/TorGen2 for n = 42486), all by rfl.
    td21414, tr21414, h0n_21414, hn0_21414, hm0_21414, H21414
  Lean 4 core plus bsd/TorGen, bsd/Rank3FinalN, bsd/QModelZ.
-/
import bsd.TorGen
import bsd.Rank3FinalN
import bsd.QModelZ

namespace Tor21414
open DetChain LibRing LibRat LibInt QModel QCls B5S SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN QModelZ TorGen

def n21414 : Q := nz 21414
def tK : List Bool := [true, true, true, true]
def fK : List Bool := [false, true, true, true]
def P21414 : List Nat := [2, 3, 43, 83]

theorem negQ_n : negQ n21414 = normQ (-21414) 1 one_pos' := negQ_nz 21414

theorem e0n : sub ratR zeroQ n21414 = castQ (clsL true P21414 tK * (1 * 1)) := cvalI 0 21414 _ rfl
theorem e0m : sub ratR zeroQ (negQ n21414) = castQ (clsL false P21414 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 0 (-21414) _ rfl
theorem en0 : sub ratR n21414 zeroQ = castQ (clsL false P21414 tK * (1 * 1)) := cvalI 21414 0 _ rfl
theorem enm : sub ratR n21414 (negQ n21414) = castQ (clsL false P21414 fK * (2 * 2)) := by
  rw [negQ_n]; exact cvalI 21414 (-21414) _ rfl
theorem em0 : sub ratR (negQ n21414) zeroQ = castQ (clsL true P21414 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-21414) 0 _ rfl
theorem emn : sub ratR (negQ n21414) n21414 = castQ (clsL true P21414 fK * (2 * 2)) := by
  rw [negQ_n]; exact cvalI (-21414) 21414 _ rfl

/-- **The torsion data of E_21414.** -/
def td21414 : TorData n21414 P21414 where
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

theorem chk_21414 : chkL P21414 = true := rfl
theorem pos_21414 : posL P21414 = true := rfl

theorem tK_ne' (b : List Bool) (h : tK = b) (h' : b = zL P21414) : False :=
  Bool.noConfusion (congrArg (fun l => l.headD false) (h.trans h'))

theorem h0n_21414 : ∀ T : Q, sub ratR zeroQ n21414 ≠ ratR.mul T T :=
  nonsq_of P21414 chk_21414 pos_21414 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ e0n

theorem hn0_21414 : ∀ T : Q, sub ratR n21414 zeroQ ≠ ratR.mul T T :=
  nonsq_of P21414 chk_21414 pos_21414 false tK rfl 1 TransStep2.one_ne (fun _ h => tK_ne' tK rfl h) _ en0

theorem hm0_21414 : ∀ T : Q, sub ratR (negQ n21414) zeroQ ≠ ratR.mul T T :=
  nonsq_of P21414 chk_21414 pos_21414 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ em0

theorem tr21414 : TorRel n21414 P21414 td21414 where
  r01a := rfl
  r01b := rfl
  r02a := rfl
  r02b := rfl
  r12a := rfl
  r12b := rfl

theorem n_ne : n21414 ≠ zeroQ :=
  normQ_ne_zero one_pos' (fun h => Nat.noConfusion (Int.ofNat.inj h))

theorem H21414 : Hyp n21414 P21414 td21414 :=
  ⟨chk_21414, pos_21414, tr21414, n_ne, h0n_21414, hn0_21414, hm0_21414⟩

end Tor21414

#print axioms Tor21414.negQ_n
#print axioms Tor21414.e0n
#print axioms Tor21414.e0m
#print axioms Tor21414.en0
#print axioms Tor21414.enm
#print axioms Tor21414.em0
#print axioms Tor21414.emn
#print axioms Tor21414.chk_21414
#print axioms Tor21414.pos_21414
#print axioms Tor21414.tK_ne'
#print axioms Tor21414.h0n_21414
#print axioms Tor21414.hn0_21414
#print axioms Tor21414.hm0_21414
#print axioms Tor21414.tr21414
#print axioms Tor21414.n_ne
#print axioms Tor21414.H21414

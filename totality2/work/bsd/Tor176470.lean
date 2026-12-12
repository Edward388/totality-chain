/-
  bsd/Tor176470.lean — T39 (goal G289f-4h-5g, first piece): the torsion data StepN.TorData, the relations
  PtClsN2.TorRel and the hypotheses Rank3FinalN.Hyp for E_n, n = 176470, ps = [2, 5, 7, 2521] (as bsd/TorGen,
  bsd/TorGen2 for n = 42486), all by rfl.
    td176470, tr176470, h0n_176470, hn0_176470, hm0_176470, H176470
  Lean 4 core plus bsd/TorGen, bsd/Rank3FinalN, bsd/QModelZ.
-/
import bsd.TorGen
import bsd.Rank3FinalN
import bsd.QModelZ

namespace Tor176470
open DetChain LibRing LibRat LibInt QModel QCls B5S SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN QModelZ TorGen

def n176470 : Q := nz 176470
def tK : List Bool := [true, true, true, true]
def fK : List Bool := [false, true, true, true]
def P176470 : List Nat := [2, 5, 7, 2521]

theorem negQ_n : negQ n176470 = normQ (-176470) 1 one_pos' := negQ_nz 176470

theorem e0n : sub ratR zeroQ n176470 = castQ (clsL true P176470 tK * (1 * 1)) := cvalI 0 176470 _ rfl
theorem e0m : sub ratR zeroQ (negQ n176470) = castQ (clsL false P176470 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 0 (-176470) _ rfl
theorem en0 : sub ratR n176470 zeroQ = castQ (clsL false P176470 tK * (1 * 1)) := cvalI 176470 0 _ rfl
theorem enm : sub ratR n176470 (negQ n176470) = castQ (clsL false P176470 fK * (2 * 2)) := by
  rw [negQ_n]; exact cvalI 176470 (-176470) _ rfl
theorem em0 : sub ratR (negQ n176470) zeroQ = castQ (clsL true P176470 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-176470) 0 _ rfl
theorem emn : sub ratR (negQ n176470) n176470 = castQ (clsL true P176470 fK * (2 * 2)) := by
  rw [negQ_n]; exact cvalI (-176470) 176470 _ rfl

/-- **The torsion data of E_176470.** -/
def td176470 : TorData n176470 P176470 where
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

theorem chk_176470 : chkL P176470 = true := rfl
theorem pos_176470 : posL P176470 = true := rfl

theorem tK_ne' (b : List Bool) (h : tK = b) (h' : b = zL P176470) : False :=
  Bool.noConfusion (congrArg (fun l => l.headD false) (h.trans h'))

theorem h0n_176470 : ∀ T : Q, sub ratR zeroQ n176470 ≠ ratR.mul T T :=
  nonsq_of P176470 chk_176470 pos_176470 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ e0n

theorem hn0_176470 : ∀ T : Q, sub ratR n176470 zeroQ ≠ ratR.mul T T :=
  nonsq_of P176470 chk_176470 pos_176470 false tK rfl 1 TransStep2.one_ne (fun _ h => tK_ne' tK rfl h) _ en0

theorem hm0_176470 : ∀ T : Q, sub ratR (negQ n176470) zeroQ ≠ ratR.mul T T :=
  nonsq_of P176470 chk_176470 pos_176470 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ em0

theorem tr176470 : TorRel n176470 P176470 td176470 where
  r01a := rfl
  r01b := rfl
  r02a := rfl
  r02b := rfl
  r12a := rfl
  r12b := rfl

theorem n_ne : n176470 ≠ zeroQ :=
  normQ_ne_zero one_pos' (fun h => Nat.noConfusion (Int.ofNat.inj h))

theorem H176470 : Hyp n176470 P176470 td176470 :=
  ⟨chk_176470, pos_176470, tr176470, n_ne, h0n_176470, hn0_176470, hm0_176470⟩

end Tor176470

#print axioms Tor176470.negQ_n
#print axioms Tor176470.e0n
#print axioms Tor176470.e0m
#print axioms Tor176470.en0
#print axioms Tor176470.enm
#print axioms Tor176470.em0
#print axioms Tor176470.emn
#print axioms Tor176470.chk_176470
#print axioms Tor176470.pos_176470
#print axioms Tor176470.tK_ne'
#print axioms Tor176470.h0n_176470
#print axioms Tor176470.hn0_176470
#print axioms Tor176470.hm0_176470
#print axioms Tor176470.tr176470
#print axioms Tor176470.n_ne
#print axioms Tor176470.H176470

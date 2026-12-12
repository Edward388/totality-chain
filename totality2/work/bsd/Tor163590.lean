/-
  bsd/Tor163590.lean — T39 (goal G289f-4h-5g, first piece): the torsion data StepN.TorData, the relations
  PtClsN2.TorRel and the hypotheses Rank3FinalN.Hyp for E_n, n = 163590, ps = [2, 3, 5, 7, 19, 41] (as bsd/TorGen,
  bsd/TorGen2 for n = 42486), all by rfl.
    td163590, tr163590, h0n_163590, hn0_163590, hm0_163590, H163590
  Lean 4 core plus bsd/TorGen, bsd/Rank3FinalN, bsd/QModelZ.
-/
import bsd.TorGen
import bsd.Rank3FinalN
import bsd.QModelZ

namespace Tor163590
open DetChain LibRing LibRat LibInt QModel QCls B5S SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN QModelZ TorGen

def n163590 : Q := nz 163590
def tK : List Bool := [true, true, true, true, true, true]
def fK : List Bool := [false, true, true, true, true, true]
def P163590 : List Nat := [2, 3, 5, 7, 19, 41]

theorem negQ_n : negQ n163590 = normQ (-163590) 1 one_pos' := negQ_nz 163590

theorem e0n : sub ratR zeroQ n163590 = castQ (clsL true P163590 tK * (1 * 1)) := cvalI 0 163590 _ rfl
theorem e0m : sub ratR zeroQ (negQ n163590) = castQ (clsL false P163590 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 0 (-163590) _ rfl
theorem en0 : sub ratR n163590 zeroQ = castQ (clsL false P163590 tK * (1 * 1)) := cvalI 163590 0 _ rfl
theorem enm : sub ratR n163590 (negQ n163590) = castQ (clsL false P163590 fK * (2 * 2)) := by
  rw [negQ_n]; exact cvalI 163590 (-163590) _ rfl
theorem em0 : sub ratR (negQ n163590) zeroQ = castQ (clsL true P163590 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-163590) 0 _ rfl
theorem emn : sub ratR (negQ n163590) n163590 = castQ (clsL true P163590 fK * (2 * 2)) := by
  rw [negQ_n]; exact cvalI (-163590) 163590 _ rfl

/-- **The torsion data of E_163590.** -/
def td163590 : TorData n163590 P163590 where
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

theorem chk_163590 : chkL P163590 = true := rfl
theorem pos_163590 : posL P163590 = true := rfl

theorem tK_ne' (b : List Bool) (h : tK = b) (h' : b = zL P163590) : False :=
  Bool.noConfusion (congrArg (fun l => l.headD false) (h.trans h'))

theorem h0n_163590 : ∀ T : Q, sub ratR zeroQ n163590 ≠ ratR.mul T T :=
  nonsq_of P163590 chk_163590 pos_163590 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ e0n

theorem hn0_163590 : ∀ T : Q, sub ratR n163590 zeroQ ≠ ratR.mul T T :=
  nonsq_of P163590 chk_163590 pos_163590 false tK rfl 1 TransStep2.one_ne (fun _ h => tK_ne' tK rfl h) _ en0

theorem hm0_163590 : ∀ T : Q, sub ratR (negQ n163590) zeroQ ≠ ratR.mul T T :=
  nonsq_of P163590 chk_163590 pos_163590 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ em0

theorem tr163590 : TorRel n163590 P163590 td163590 where
  r01a := rfl
  r01b := rfl
  r02a := rfl
  r02b := rfl
  r12a := rfl
  r12b := rfl

theorem n_ne : n163590 ≠ zeroQ :=
  normQ_ne_zero one_pos' (fun h => Nat.noConfusion (Int.ofNat.inj h))

theorem H163590 : Hyp n163590 P163590 td163590 :=
  ⟨chk_163590, pos_163590, tr163590, n_ne, h0n_163590, hn0_163590, hm0_163590⟩

end Tor163590

#print axioms Tor163590.negQ_n
#print axioms Tor163590.e0n
#print axioms Tor163590.e0m
#print axioms Tor163590.en0
#print axioms Tor163590.enm
#print axioms Tor163590.em0
#print axioms Tor163590.emn
#print axioms Tor163590.chk_163590
#print axioms Tor163590.pos_163590
#print axioms Tor163590.tK_ne'
#print axioms Tor163590.h0n_163590
#print axioms Tor163590.hn0_163590
#print axioms Tor163590.hm0_163590
#print axioms Tor163590.tr163590
#print axioms Tor163590.n_ne
#print axioms Tor163590.H163590

/-
  bsd/Tor26565.lean — T39 (goal G289f-4h-5g, first piece): the torsion data StepN.TorData, the relations
  PtClsN2.TorRel and the hypotheses Rank3FinalN.Hyp for E_n, n = 26565, ps = [2, 3, 5, 7, 11, 23] (as bsd/TorGen,
  bsd/TorGen2 for n = 42486), all by rfl.
    td26565, tr26565, h0n_26565, hn0_26565, hm0_26565, H26565
  Lean 4 core plus bsd/TorGen, bsd/Rank3FinalN, bsd/QModelZ.
-/
import bsd.TorGen
import bsd.Rank3FinalN
import bsd.QModelZ

namespace Tor26565
open DetChain LibRing LibRat LibInt QModel QCls B5S SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN QModelZ TorGen

def n26565 : Q := nz 26565
def tK : List Bool := [false, true, true, true, true, true]
def fK : List Bool := [true, true, true, true, true, true]
def P26565 : List Nat := [2, 3, 5, 7, 11, 23]

theorem negQ_n : negQ n26565 = normQ (-26565) 1 one_pos' := negQ_nz 26565

theorem e0n : sub ratR zeroQ n26565 = castQ (clsL true P26565 tK * (1 * 1)) := cvalI 0 26565 _ rfl
theorem e0m : sub ratR zeroQ (negQ n26565) = castQ (clsL false P26565 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 0 (-26565) _ rfl
theorem en0 : sub ratR n26565 zeroQ = castQ (clsL false P26565 tK * (1 * 1)) := cvalI 26565 0 _ rfl
theorem enm : sub ratR n26565 (negQ n26565) = castQ (clsL false P26565 fK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 26565 (-26565) _ rfl
theorem em0 : sub ratR (negQ n26565) zeroQ = castQ (clsL true P26565 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-26565) 0 _ rfl
theorem emn : sub ratR (negQ n26565) n26565 = castQ (clsL true P26565 fK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-26565) 26565 _ rfl

/-- **The torsion data of E_26565.** -/
def td26565 : TorData n26565 P26565 where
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

theorem chk_26565 : chkL P26565 = true := rfl
theorem pos_26565 : posL P26565 = true := rfl

theorem tK_ne' (b : List Bool) (h : tK = b) (h' : b = zL P26565) : False :=
  Bool.noConfusion (congrArg (fun l => l.tail.headD false) (h.trans h'))

theorem h0n_26565 : ∀ T : Q, sub ratR zeroQ n26565 ≠ ratR.mul T T :=
  nonsq_of P26565 chk_26565 pos_26565 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ e0n

theorem hn0_26565 : ∀ T : Q, sub ratR n26565 zeroQ ≠ ratR.mul T T :=
  nonsq_of P26565 chk_26565 pos_26565 false tK rfl 1 TransStep2.one_ne (fun _ h => tK_ne' tK rfl h) _ en0

theorem hm0_26565 : ∀ T : Q, sub ratR (negQ n26565) zeroQ ≠ ratR.mul T T :=
  nonsq_of P26565 chk_26565 pos_26565 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ em0

theorem tr26565 : TorRel n26565 P26565 td26565 where
  r01a := rfl
  r01b := rfl
  r02a := rfl
  r02b := rfl
  r12a := rfl
  r12b := rfl

theorem n_ne : n26565 ≠ zeroQ :=
  normQ_ne_zero one_pos' (fun h => Nat.noConfusion (Int.ofNat.inj h))

theorem H26565 : Hyp n26565 P26565 td26565 :=
  ⟨chk_26565, pos_26565, tr26565, n_ne, h0n_26565, hn0_26565, hm0_26565⟩

end Tor26565

#print axioms Tor26565.negQ_n
#print axioms Tor26565.e0n
#print axioms Tor26565.e0m
#print axioms Tor26565.en0
#print axioms Tor26565.enm
#print axioms Tor26565.em0
#print axioms Tor26565.emn
#print axioms Tor26565.chk_26565
#print axioms Tor26565.pos_26565
#print axioms Tor26565.tK_ne'
#print axioms Tor26565.h0n_26565
#print axioms Tor26565.hn0_26565
#print axioms Tor26565.hm0_26565
#print axioms Tor26565.tr26565
#print axioms Tor26565.n_ne
#print axioms Tor26565.H26565

/-
  bsd/Tor20909.lean — T39 (goal G289f-4h-5g, first piece): the torsion data StepN.TorData, the relations
  PtClsN2.TorRel and the hypotheses Rank3FinalN.Hyp for E_n, n = 20909, ps = [2, 7, 29, 103] (as bsd/TorGen,
  bsd/TorGen2 for n = 42486), all by rfl.
    td20909, tr20909, h0n_20909, hn0_20909, hm0_20909, H20909
  Lean 4 core plus bsd/TorGen, bsd/Rank3FinalN, bsd/QModelZ.
-/
import bsd.TorGen
import bsd.Rank3FinalN
import bsd.QModelZ

namespace Tor20909
open DetChain LibRing LibRat LibInt QModel QCls B5S SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN QModelZ TorGen

def n20909 : Q := nz 20909
def tK : List Bool := [false, true, true, true]
def fK : List Bool := [true, true, true, true]
def P20909 : List Nat := [2, 7, 29, 103]

theorem negQ_n : negQ n20909 = normQ (-20909) 1 one_pos' := negQ_nz 20909

theorem e0n : sub ratR zeroQ n20909 = castQ (clsL true P20909 tK * (1 * 1)) := cvalI 0 20909 _ rfl
theorem e0m : sub ratR zeroQ (negQ n20909) = castQ (clsL false P20909 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 0 (-20909) _ rfl
theorem en0 : sub ratR n20909 zeroQ = castQ (clsL false P20909 tK * (1 * 1)) := cvalI 20909 0 _ rfl
theorem enm : sub ratR n20909 (negQ n20909) = castQ (clsL false P20909 fK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 20909 (-20909) _ rfl
theorem em0 : sub ratR (negQ n20909) zeroQ = castQ (clsL true P20909 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-20909) 0 _ rfl
theorem emn : sub ratR (negQ n20909) n20909 = castQ (clsL true P20909 fK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-20909) 20909 _ rfl

/-- **The torsion data of E_20909.** -/
def td20909 : TorData n20909 P20909 where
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

theorem chk_20909 : chkL P20909 = true := rfl
theorem pos_20909 : posL P20909 = true := rfl

theorem tK_ne' (b : List Bool) (h : tK = b) (h' : b = zL P20909) : False :=
  Bool.noConfusion (congrArg (fun l => l.tail.headD false) (h.trans h'))

theorem h0n_20909 : ∀ T : Q, sub ratR zeroQ n20909 ≠ ratR.mul T T :=
  nonsq_of P20909 chk_20909 pos_20909 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ e0n

theorem hn0_20909 : ∀ T : Q, sub ratR n20909 zeroQ ≠ ratR.mul T T :=
  nonsq_of P20909 chk_20909 pos_20909 false tK rfl 1 TransStep2.one_ne (fun _ h => tK_ne' tK rfl h) _ en0

theorem hm0_20909 : ∀ T : Q, sub ratR (negQ n20909) zeroQ ≠ ratR.mul T T :=
  nonsq_of P20909 chk_20909 pos_20909 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ em0

theorem tr20909 : TorRel n20909 P20909 td20909 where
  r01a := rfl
  r01b := rfl
  r02a := rfl
  r02b := rfl
  r12a := rfl
  r12b := rfl

theorem n_ne : n20909 ≠ zeroQ :=
  normQ_ne_zero one_pos' (fun h => Nat.noConfusion (Int.ofNat.inj h))

theorem H20909 : Hyp n20909 P20909 td20909 :=
  ⟨chk_20909, pos_20909, tr20909, n_ne, h0n_20909, hn0_20909, hm0_20909⟩

end Tor20909

#print axioms Tor20909.negQ_n
#print axioms Tor20909.e0n
#print axioms Tor20909.e0m
#print axioms Tor20909.en0
#print axioms Tor20909.enm
#print axioms Tor20909.em0
#print axioms Tor20909.emn
#print axioms Tor20909.chk_20909
#print axioms Tor20909.pos_20909
#print axioms Tor20909.tK_ne'
#print axioms Tor20909.h0n_20909
#print axioms Tor20909.hn0_20909
#print axioms Tor20909.hm0_20909
#print axioms Tor20909.tr20909
#print axioms Tor20909.n_ne
#print axioms Tor20909.H20909

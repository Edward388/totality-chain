/-
  bsd/Tor50629.lean — T39 (goal G289f-4h-5g, first piece): the torsion data StepN.TorData, the relations
  PtClsN2.TorRel and the hypotheses Rank3FinalN.Hyp for E_n, n = 50629, ps = [2, 197, 257] (as bsd/TorGen,
  bsd/TorGen2 for n = 42486), all by rfl.
    td50629, tr50629, h0n_50629, hn0_50629, hm0_50629, H50629
  Lean 4 core plus bsd/TorGen, bsd/Rank3FinalN, bsd/QModelZ.
-/
import bsd.TorGen
import bsd.Rank3FinalN
import bsd.QModelZ

namespace Tor50629
open DetChain LibRing LibRat LibInt QModel QCls B5S SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN QModelZ TorGen

def n50629 : Q := nz 50629
def tK : List Bool := [false, true, true]
def fK : List Bool := [true, true, true]
def P50629 : List Nat := [2, 197, 257]

theorem negQ_n : negQ n50629 = normQ (-50629) 1 one_pos' := negQ_nz 50629

theorem e0n : sub ratR zeroQ n50629 = castQ (clsL true P50629 tK * (1 * 1)) := cvalI 0 50629 _ rfl
theorem e0m : sub ratR zeroQ (negQ n50629) = castQ (clsL false P50629 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 0 (-50629) _ rfl
theorem en0 : sub ratR n50629 zeroQ = castQ (clsL false P50629 tK * (1 * 1)) := cvalI 50629 0 _ rfl
theorem enm : sub ratR n50629 (negQ n50629) = castQ (clsL false P50629 fK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 50629 (-50629) _ rfl
theorem em0 : sub ratR (negQ n50629) zeroQ = castQ (clsL true P50629 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-50629) 0 _ rfl
theorem emn : sub ratR (negQ n50629) n50629 = castQ (clsL true P50629 fK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-50629) 50629 _ rfl

/-- **The torsion data of E_50629.** -/
def td50629 : TorData n50629 P50629 where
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

theorem chk_50629 : chkL P50629 = true := rfl
theorem pos_50629 : posL P50629 = true := rfl

theorem tK_ne' (b : List Bool) (h : tK = b) (h' : b = zL P50629) : False :=
  Bool.noConfusion (congrArg (fun l => l.tail.headD false) (h.trans h'))

theorem h0n_50629 : ∀ T : Q, sub ratR zeroQ n50629 ≠ ratR.mul T T :=
  nonsq_of P50629 chk_50629 pos_50629 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ e0n

theorem hn0_50629 : ∀ T : Q, sub ratR n50629 zeroQ ≠ ratR.mul T T :=
  nonsq_of P50629 chk_50629 pos_50629 false tK rfl 1 TransStep2.one_ne (fun _ h => tK_ne' tK rfl h) _ en0

theorem hm0_50629 : ∀ T : Q, sub ratR (negQ n50629) zeroQ ≠ ratR.mul T T :=
  nonsq_of P50629 chk_50629 pos_50629 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ em0

theorem tr50629 : TorRel n50629 P50629 td50629 where
  r01a := rfl
  r01b := rfl
  r02a := rfl
  r02b := rfl
  r12a := rfl
  r12b := rfl

theorem n_ne : n50629 ≠ zeroQ :=
  normQ_ne_zero one_pos' (fun h => Nat.noConfusion (Int.ofNat.inj h))

theorem H50629 : Hyp n50629 P50629 td50629 :=
  ⟨chk_50629, pos_50629, tr50629, n_ne, h0n_50629, hn0_50629, hm0_50629⟩

end Tor50629

#print axioms Tor50629.negQ_n
#print axioms Tor50629.e0n
#print axioms Tor50629.e0m
#print axioms Tor50629.en0
#print axioms Tor50629.enm
#print axioms Tor50629.em0
#print axioms Tor50629.emn
#print axioms Tor50629.chk_50629
#print axioms Tor50629.pos_50629
#print axioms Tor50629.tK_ne'
#print axioms Tor50629.h0n_50629
#print axioms Tor50629.hn0_50629
#print axioms Tor50629.hm0_50629
#print axioms Tor50629.tr50629
#print axioms Tor50629.n_ne
#print axioms Tor50629.H50629

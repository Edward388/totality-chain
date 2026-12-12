/-
  bsd/Tor50583.lean — T39 (goal G289f-4h-5g, first piece): the torsion data StepN.TorData, the relations
  PtClsN2.TorRel and the hypotheses Rank3FinalN.Hyp for E_n, n = 50583, ps = [2, 3, 13, 1297] (as bsd/TorGen,
  bsd/TorGen2 for n = 42486), all by rfl.
    td50583, tr50583, h0n_50583, hn0_50583, hm0_50583, H50583
  Lean 4 core plus bsd/TorGen, bsd/Rank3FinalN, bsd/QModelZ.
-/
import bsd.TorGen
import bsd.Rank3FinalN
import bsd.QModelZ

namespace Tor50583
open DetChain LibRing LibRat LibInt QModel QCls B5S SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN QModelZ TorGen

def n50583 : Q := nz 50583
def tK : List Bool := [false, true, true, true]
def fK : List Bool := [true, true, true, true]
def P50583 : List Nat := [2, 3, 13, 1297]

theorem negQ_n : negQ n50583 = normQ (-50583) 1 one_pos' := negQ_nz 50583

theorem e0n : sub ratR zeroQ n50583 = castQ (clsL true P50583 tK * (1 * 1)) := cvalI 0 50583 _ rfl
theorem e0m : sub ratR zeroQ (negQ n50583) = castQ (clsL false P50583 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 0 (-50583) _ rfl
theorem en0 : sub ratR n50583 zeroQ = castQ (clsL false P50583 tK * (1 * 1)) := cvalI 50583 0 _ rfl
theorem enm : sub ratR n50583 (negQ n50583) = castQ (clsL false P50583 fK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 50583 (-50583) _ rfl
theorem em0 : sub ratR (negQ n50583) zeroQ = castQ (clsL true P50583 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-50583) 0 _ rfl
theorem emn : sub ratR (negQ n50583) n50583 = castQ (clsL true P50583 fK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-50583) 50583 _ rfl

/-- **The torsion data of E_50583.** -/
def td50583 : TorData n50583 P50583 where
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

theorem chk_50583 : chkL P50583 = true := rfl
theorem pos_50583 : posL P50583 = true := rfl

theorem tK_ne' (b : List Bool) (h : tK = b) (h' : b = zL P50583) : False :=
  Bool.noConfusion (congrArg (fun l => l.tail.headD false) (h.trans h'))

theorem h0n_50583 : ∀ T : Q, sub ratR zeroQ n50583 ≠ ratR.mul T T :=
  nonsq_of P50583 chk_50583 pos_50583 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ e0n

theorem hn0_50583 : ∀ T : Q, sub ratR n50583 zeroQ ≠ ratR.mul T T :=
  nonsq_of P50583 chk_50583 pos_50583 false tK rfl 1 TransStep2.one_ne (fun _ h => tK_ne' tK rfl h) _ en0

theorem hm0_50583 : ∀ T : Q, sub ratR (negQ n50583) zeroQ ≠ ratR.mul T T :=
  nonsq_of P50583 chk_50583 pos_50583 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ em0

theorem tr50583 : TorRel n50583 P50583 td50583 where
  r01a := rfl
  r01b := rfl
  r02a := rfl
  r02b := rfl
  r12a := rfl
  r12b := rfl

theorem n_ne : n50583 ≠ zeroQ :=
  normQ_ne_zero one_pos' (fun h => Nat.noConfusion (Int.ofNat.inj h))

theorem H50583 : Hyp n50583 P50583 td50583 :=
  ⟨chk_50583, pos_50583, tr50583, n_ne, h0n_50583, hn0_50583, hm0_50583⟩

end Tor50583

#print axioms Tor50583.negQ_n
#print axioms Tor50583.e0n
#print axioms Tor50583.e0m
#print axioms Tor50583.en0
#print axioms Tor50583.enm
#print axioms Tor50583.em0
#print axioms Tor50583.emn
#print axioms Tor50583.chk_50583
#print axioms Tor50583.pos_50583
#print axioms Tor50583.tK_ne'
#print axioms Tor50583.h0n_50583
#print axioms Tor50583.hn0_50583
#print axioms Tor50583.hm0_50583
#print axioms Tor50583.tr50583
#print axioms Tor50583.n_ne
#print axioms Tor50583.H50583

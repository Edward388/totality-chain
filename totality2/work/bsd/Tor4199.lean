/-
  bsd/Tor4199.lean — T39 (goal G289f-4h-5g, first piece): the torsion data StepN.TorData, the relations
  PtClsN2.TorRel and the hypotheses Rank3FinalN.Hyp for E_n, n = 4199, ps = [2, 13, 17, 19] (as bsd/TorGen,
  bsd/TorGen2 for n = 42486), all by rfl.
    td4199, tr4199, h0n_4199, hn0_4199, hm0_4199, H4199
  Lean 4 core plus bsd/TorGen, bsd/Rank3FinalN, bsd/QModelZ.
-/
import bsd.TorGen
import bsd.Rank3FinalN
import bsd.QModelZ

namespace Tor4199
open DetChain LibRing LibRat LibInt QModel QCls B5S SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN QModelZ TorGen

def n4199 : Q := nz 4199
def tK : List Bool := [false, true, true, true]
def fK : List Bool := [true, true, true, true]
def P4199 : List Nat := [2, 13, 17, 19]

theorem negQ_n : negQ n4199 = normQ (-4199) 1 one_pos' := negQ_nz 4199

theorem e0n : sub ratR zeroQ n4199 = castQ (clsL true P4199 tK * (1 * 1)) := cvalI 0 4199 _ rfl
theorem e0m : sub ratR zeroQ (negQ n4199) = castQ (clsL false P4199 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 0 (-4199) _ rfl
theorem en0 : sub ratR n4199 zeroQ = castQ (clsL false P4199 tK * (1 * 1)) := cvalI 4199 0 _ rfl
theorem enm : sub ratR n4199 (negQ n4199) = castQ (clsL false P4199 fK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 4199 (-4199) _ rfl
theorem em0 : sub ratR (negQ n4199) zeroQ = castQ (clsL true P4199 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-4199) 0 _ rfl
theorem emn : sub ratR (negQ n4199) n4199 = castQ (clsL true P4199 fK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-4199) 4199 _ rfl

/-- **The torsion data of E_4199.** -/
def td4199 : TorData n4199 P4199 where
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

theorem chk_4199 : chkL P4199 = true := rfl
theorem pos_4199 : posL P4199 = true := rfl

theorem tK_ne' (b : List Bool) (h : tK = b) (h' : b = zL P4199) : False :=
  Bool.noConfusion (congrArg (fun l => l.tail.headD false) (h.trans h'))

theorem h0n_4199 : ∀ T : Q, sub ratR zeroQ n4199 ≠ ratR.mul T T :=
  nonsq_of P4199 chk_4199 pos_4199 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ e0n

theorem hn0_4199 : ∀ T : Q, sub ratR n4199 zeroQ ≠ ratR.mul T T :=
  nonsq_of P4199 chk_4199 pos_4199 false tK rfl 1 TransStep2.one_ne (fun _ h => tK_ne' tK rfl h) _ en0

theorem hm0_4199 : ∀ T : Q, sub ratR (negQ n4199) zeroQ ≠ ratR.mul T T :=
  nonsq_of P4199 chk_4199 pos_4199 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ em0

theorem tr4199 : TorRel n4199 P4199 td4199 where
  r01a := rfl
  r01b := rfl
  r02a := rfl
  r02b := rfl
  r12a := rfl
  r12b := rfl

theorem n_ne : n4199 ≠ zeroQ :=
  normQ_ne_zero one_pos' (fun h => Nat.noConfusion (Int.ofNat.inj h))

theorem H4199 : Hyp n4199 P4199 td4199 :=
  ⟨chk_4199, pos_4199, tr4199, n_ne, h0n_4199, hn0_4199, hm0_4199⟩

end Tor4199

#print axioms Tor4199.negQ_n
#print axioms Tor4199.e0n
#print axioms Tor4199.e0m
#print axioms Tor4199.en0
#print axioms Tor4199.enm
#print axioms Tor4199.em0
#print axioms Tor4199.emn
#print axioms Tor4199.chk_4199
#print axioms Tor4199.pos_4199
#print axioms Tor4199.tK_ne'
#print axioms Tor4199.h0n_4199
#print axioms Tor4199.hn0_4199
#print axioms Tor4199.hm0_4199
#print axioms Tor4199.tr4199
#print axioms Tor4199.n_ne
#print axioms Tor4199.H4199

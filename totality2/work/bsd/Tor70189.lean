/-
  bsd/Tor70189.lean — T39 (goal G289f-4h-5g, first piece): the torsion data StepN.TorData, the relations
  PtClsN2.TorRel and the hypotheses Rank3FinalN.Hyp for E_n, n = 70189, ps = [2, 7, 37, 271] (as bsd/TorGen,
  bsd/TorGen2 for n = 42486), all by rfl.
    td70189, tr70189, h0n_70189, hn0_70189, hm0_70189, H70189
  Lean 4 core plus bsd/TorGen, bsd/Rank3FinalN, bsd/QModelZ.
-/
import bsd.TorGen
import bsd.Rank3FinalN
import bsd.QModelZ

namespace Tor70189
open DetChain LibRing LibRat LibInt QModel QCls B5S SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN QModelZ TorGen

def n70189 : Q := nz 70189
def tK : List Bool := [false, true, true, true]
def fK : List Bool := [true, true, true, true]
def P70189 : List Nat := [2, 7, 37, 271]

theorem negQ_n : negQ n70189 = normQ (-70189) 1 one_pos' := negQ_nz 70189

theorem e0n : sub ratR zeroQ n70189 = castQ (clsL true P70189 tK * (1 * 1)) := cvalI 0 70189 _ rfl
theorem e0m : sub ratR zeroQ (negQ n70189) = castQ (clsL false P70189 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 0 (-70189) _ rfl
theorem en0 : sub ratR n70189 zeroQ = castQ (clsL false P70189 tK * (1 * 1)) := cvalI 70189 0 _ rfl
theorem enm : sub ratR n70189 (negQ n70189) = castQ (clsL false P70189 fK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 70189 (-70189) _ rfl
theorem em0 : sub ratR (negQ n70189) zeroQ = castQ (clsL true P70189 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-70189) 0 _ rfl
theorem emn : sub ratR (negQ n70189) n70189 = castQ (clsL true P70189 fK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-70189) 70189 _ rfl

/-- **The torsion data of E_70189.** -/
def td70189 : TorData n70189 P70189 where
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

theorem chk_70189 : chkL P70189 = true := rfl
theorem pos_70189 : posL P70189 = true := rfl

theorem tK_ne' (b : List Bool) (h : tK = b) (h' : b = zL P70189) : False :=
  Bool.noConfusion (congrArg (fun l => l.tail.headD false) (h.trans h'))

theorem h0n_70189 : ∀ T : Q, sub ratR zeroQ n70189 ≠ ratR.mul T T :=
  nonsq_of P70189 chk_70189 pos_70189 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ e0n

theorem hn0_70189 : ∀ T : Q, sub ratR n70189 zeroQ ≠ ratR.mul T T :=
  nonsq_of P70189 chk_70189 pos_70189 false tK rfl 1 TransStep2.one_ne (fun _ h => tK_ne' tK rfl h) _ en0

theorem hm0_70189 : ∀ T : Q, sub ratR (negQ n70189) zeroQ ≠ ratR.mul T T :=
  nonsq_of P70189 chk_70189 pos_70189 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ em0

theorem tr70189 : TorRel n70189 P70189 td70189 where
  r01a := rfl
  r01b := rfl
  r02a := rfl
  r02b := rfl
  r12a := rfl
  r12b := rfl

theorem n_ne : n70189 ≠ zeroQ :=
  normQ_ne_zero one_pos' (fun h => Nat.noConfusion (Int.ofNat.inj h))

theorem H70189 : Hyp n70189 P70189 td70189 :=
  ⟨chk_70189, pos_70189, tr70189, n_ne, h0n_70189, hn0_70189, hm0_70189⟩

end Tor70189

#print axioms Tor70189.negQ_n
#print axioms Tor70189.e0n
#print axioms Tor70189.e0m
#print axioms Tor70189.en0
#print axioms Tor70189.enm
#print axioms Tor70189.em0
#print axioms Tor70189.emn
#print axioms Tor70189.chk_70189
#print axioms Tor70189.pos_70189
#print axioms Tor70189.tK_ne'
#print axioms Tor70189.h0n_70189
#print axioms Tor70189.hn0_70189
#print axioms Tor70189.hm0_70189
#print axioms Tor70189.tr70189
#print axioms Tor70189.n_ne
#print axioms Tor70189.H70189

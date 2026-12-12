/-
  bsd/Tor70959.lean — T39 (goal G289f-4h-5g, first piece): the torsion data StepN.TorData, the relations
  PtClsN2.TorRel and the hypotheses Rank3FinalN.Hyp for E_n, n = 70959, ps = [2, 3, 7, 31, 109] (as bsd/TorGen,
  bsd/TorGen2 for n = 42486), all by rfl.
    td70959, tr70959, h0n_70959, hn0_70959, hm0_70959, H70959
  Lean 4 core plus bsd/TorGen, bsd/Rank3FinalN, bsd/QModelZ.
-/
import bsd.TorGen
import bsd.Rank3FinalN
import bsd.QModelZ

namespace Tor70959
open DetChain LibRing LibRat LibInt QModel QCls B5S SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN QModelZ TorGen

def n70959 : Q := nz 70959
def tK : List Bool := [false, true, true, true, true]
def fK : List Bool := [true, true, true, true, true]
def P70959 : List Nat := [2, 3, 7, 31, 109]

theorem negQ_n : negQ n70959 = normQ (-70959) 1 one_pos' := negQ_nz 70959

theorem e0n : sub ratR zeroQ n70959 = castQ (clsL true P70959 tK * (1 * 1)) := cvalI 0 70959 _ rfl
theorem e0m : sub ratR zeroQ (negQ n70959) = castQ (clsL false P70959 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 0 (-70959) _ rfl
theorem en0 : sub ratR n70959 zeroQ = castQ (clsL false P70959 tK * (1 * 1)) := cvalI 70959 0 _ rfl
theorem enm : sub ratR n70959 (negQ n70959) = castQ (clsL false P70959 fK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 70959 (-70959) _ rfl
theorem em0 : sub ratR (negQ n70959) zeroQ = castQ (clsL true P70959 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-70959) 0 _ rfl
theorem emn : sub ratR (negQ n70959) n70959 = castQ (clsL true P70959 fK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-70959) 70959 _ rfl

/-- **The torsion data of E_70959.** -/
def td70959 : TorData n70959 P70959 where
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

theorem chk_70959 : chkL P70959 = true := rfl
theorem pos_70959 : posL P70959 = true := rfl

theorem tK_ne' (b : List Bool) (h : tK = b) (h' : b = zL P70959) : False :=
  Bool.noConfusion (congrArg (fun l => l.tail.headD false) (h.trans h'))

theorem h0n_70959 : ∀ T : Q, sub ratR zeroQ n70959 ≠ ratR.mul T T :=
  nonsq_of P70959 chk_70959 pos_70959 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ e0n

theorem hn0_70959 : ∀ T : Q, sub ratR n70959 zeroQ ≠ ratR.mul T T :=
  nonsq_of P70959 chk_70959 pos_70959 false tK rfl 1 TransStep2.one_ne (fun _ h => tK_ne' tK rfl h) _ en0

theorem hm0_70959 : ∀ T : Q, sub ratR (negQ n70959) zeroQ ≠ ratR.mul T T :=
  nonsq_of P70959 chk_70959 pos_70959 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ em0

theorem tr70959 : TorRel n70959 P70959 td70959 where
  r01a := rfl
  r01b := rfl
  r02a := rfl
  r02b := rfl
  r12a := rfl
  r12b := rfl

theorem n_ne : n70959 ≠ zeroQ :=
  normQ_ne_zero one_pos' (fun h => Nat.noConfusion (Int.ofNat.inj h))

theorem H70959 : Hyp n70959 P70959 td70959 :=
  ⟨chk_70959, pos_70959, tr70959, n_ne, h0n_70959, hn0_70959, hm0_70959⟩

end Tor70959

#print axioms Tor70959.negQ_n
#print axioms Tor70959.e0n
#print axioms Tor70959.e0m
#print axioms Tor70959.en0
#print axioms Tor70959.enm
#print axioms Tor70959.em0
#print axioms Tor70959.emn
#print axioms Tor70959.chk_70959
#print axioms Tor70959.pos_70959
#print axioms Tor70959.tK_ne'
#print axioms Tor70959.h0n_70959
#print axioms Tor70959.hn0_70959
#print axioms Tor70959.hm0_70959
#print axioms Tor70959.tr70959
#print axioms Tor70959.n_ne
#print axioms Tor70959.H70959

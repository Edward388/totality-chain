/-
  bsd/Tor70013.lean — T39 (goal G289f-4h-5g, first piece): the torsion data StepN.TorData, the relations
  PtClsN2.TorRel and the hypotheses Rank3FinalN.Hyp for E_n, n = 70013, ps = [2, 53, 1321] (as bsd/TorGen,
  bsd/TorGen2 for n = 42486), all by rfl.
    td70013, tr70013, h0n_70013, hn0_70013, hm0_70013, H70013
  Lean 4 core plus bsd/TorGen, bsd/Rank3FinalN, bsd/QModelZ.
-/
import bsd.TorGen
import bsd.Rank3FinalN
import bsd.QModelZ

namespace Tor70013
open DetChain LibRing LibRat LibInt QModel QCls B5S SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN QModelZ TorGen

def n70013 : Q := nz 70013
def tK : List Bool := [false, true, true]
def fK : List Bool := [true, true, true]
def P70013 : List Nat := [2, 53, 1321]

theorem negQ_n : negQ n70013 = normQ (-70013) 1 one_pos' := negQ_nz 70013

theorem e0n : sub ratR zeroQ n70013 = castQ (clsL true P70013 tK * (1 * 1)) := cvalI 0 70013 _ rfl
theorem e0m : sub ratR zeroQ (negQ n70013) = castQ (clsL false P70013 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 0 (-70013) _ rfl
theorem en0 : sub ratR n70013 zeroQ = castQ (clsL false P70013 tK * (1 * 1)) := cvalI 70013 0 _ rfl
theorem enm : sub ratR n70013 (negQ n70013) = castQ (clsL false P70013 fK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 70013 (-70013) _ rfl
theorem em0 : sub ratR (negQ n70013) zeroQ = castQ (clsL true P70013 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-70013) 0 _ rfl
theorem emn : sub ratR (negQ n70013) n70013 = castQ (clsL true P70013 fK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-70013) 70013 _ rfl

/-- **The torsion data of E_70013.** -/
def td70013 : TorData n70013 P70013 where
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

theorem chk_70013 : chkL P70013 = true := rfl
theorem pos_70013 : posL P70013 = true := rfl

theorem tK_ne' (b : List Bool) (h : tK = b) (h' : b = zL P70013) : False :=
  Bool.noConfusion (congrArg (fun l => l.tail.headD false) (h.trans h'))

theorem h0n_70013 : ∀ T : Q, sub ratR zeroQ n70013 ≠ ratR.mul T T :=
  nonsq_of P70013 chk_70013 pos_70013 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ e0n

theorem hn0_70013 : ∀ T : Q, sub ratR n70013 zeroQ ≠ ratR.mul T T :=
  nonsq_of P70013 chk_70013 pos_70013 false tK rfl 1 TransStep2.one_ne (fun _ h => tK_ne' tK rfl h) _ en0

theorem hm0_70013 : ∀ T : Q, sub ratR (negQ n70013) zeroQ ≠ ratR.mul T T :=
  nonsq_of P70013 chk_70013 pos_70013 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ em0

theorem tr70013 : TorRel n70013 P70013 td70013 where
  r01a := rfl
  r01b := rfl
  r02a := rfl
  r02b := rfl
  r12a := rfl
  r12b := rfl

theorem n_ne : n70013 ≠ zeroQ :=
  normQ_ne_zero one_pos' (fun h => Nat.noConfusion (Int.ofNat.inj h))

theorem H70013 : Hyp n70013 P70013 td70013 :=
  ⟨chk_70013, pos_70013, tr70013, n_ne, h0n_70013, hn0_70013, hm0_70013⟩

end Tor70013

#print axioms Tor70013.negQ_n
#print axioms Tor70013.e0n
#print axioms Tor70013.e0m
#print axioms Tor70013.en0
#print axioms Tor70013.enm
#print axioms Tor70013.em0
#print axioms Tor70013.emn
#print axioms Tor70013.chk_70013
#print axioms Tor70013.pos_70013
#print axioms Tor70013.tK_ne'
#print axioms Tor70013.h0n_70013
#print axioms Tor70013.hn0_70013
#print axioms Tor70013.hm0_70013
#print axioms Tor70013.tr70013
#print axioms Tor70013.n_ne
#print axioms Tor70013.H70013

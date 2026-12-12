/-
  bsd/Tor157591.lean — T39 (goal G289f-4h-5g, first piece): the torsion data StepN.TorData, the relations
  PtClsN2.TorRel and the hypotheses Rank3FinalN.Hyp for E_n, n = 157591, ps = [2, 7, 47, 479] (as bsd/TorGen,
  bsd/TorGen2 for n = 42486), all by rfl.
    td157591, tr157591, h0n_157591, hn0_157591, hm0_157591, H157591
  Lean 4 core plus bsd/TorGen, bsd/Rank3FinalN, bsd/QModelZ.
-/
import bsd.TorGen
import bsd.Rank3FinalN
import bsd.QModelZ

namespace Tor157591
open DetChain LibRing LibRat LibInt QModel QCls B5S SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN QModelZ TorGen

def n157591 : Q := nz 157591
def tK : List Bool := [false, true, true, true]
def fK : List Bool := [true, true, true, true]
def P157591 : List Nat := [2, 7, 47, 479]

theorem negQ_n : negQ n157591 = normQ (-157591) 1 one_pos' := negQ_nz 157591

theorem e0n : sub ratR zeroQ n157591 = castQ (clsL true P157591 tK * (1 * 1)) := cvalI 0 157591 _ rfl
theorem e0m : sub ratR zeroQ (negQ n157591) = castQ (clsL false P157591 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 0 (-157591) _ rfl
theorem en0 : sub ratR n157591 zeroQ = castQ (clsL false P157591 tK * (1 * 1)) := cvalI 157591 0 _ rfl
theorem enm : sub ratR n157591 (negQ n157591) = castQ (clsL false P157591 fK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 157591 (-157591) _ rfl
theorem em0 : sub ratR (negQ n157591) zeroQ = castQ (clsL true P157591 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-157591) 0 _ rfl
theorem emn : sub ratR (negQ n157591) n157591 = castQ (clsL true P157591 fK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-157591) 157591 _ rfl

/-- **The torsion data of E_157591.** -/
def td157591 : TorData n157591 P157591 where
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

theorem chk_157591 : chkL P157591 = true := rfl
theorem pos_157591 : posL P157591 = true := rfl

theorem tK_ne' (b : List Bool) (h : tK = b) (h' : b = zL P157591) : False :=
  Bool.noConfusion (congrArg (fun l => l.tail.headD false) (h.trans h'))

theorem h0n_157591 : ∀ T : Q, sub ratR zeroQ n157591 ≠ ratR.mul T T :=
  nonsq_of P157591 chk_157591 pos_157591 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ e0n

theorem hn0_157591 : ∀ T : Q, sub ratR n157591 zeroQ ≠ ratR.mul T T :=
  nonsq_of P157591 chk_157591 pos_157591 false tK rfl 1 TransStep2.one_ne (fun _ h => tK_ne' tK rfl h) _ en0

theorem hm0_157591 : ∀ T : Q, sub ratR (negQ n157591) zeroQ ≠ ratR.mul T T :=
  nonsq_of P157591 chk_157591 pos_157591 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ em0

theorem tr157591 : TorRel n157591 P157591 td157591 where
  r01a := rfl
  r01b := rfl
  r02a := rfl
  r02b := rfl
  r12a := rfl
  r12b := rfl

theorem n_ne : n157591 ≠ zeroQ :=
  normQ_ne_zero one_pos' (fun h => Nat.noConfusion (Int.ofNat.inj h))

theorem H157591 : Hyp n157591 P157591 td157591 :=
  ⟨chk_157591, pos_157591, tr157591, n_ne, h0n_157591, hn0_157591, hm0_157591⟩

end Tor157591

#print axioms Tor157591.negQ_n
#print axioms Tor157591.e0n
#print axioms Tor157591.e0m
#print axioms Tor157591.en0
#print axioms Tor157591.enm
#print axioms Tor157591.em0
#print axioms Tor157591.emn
#print axioms Tor157591.chk_157591
#print axioms Tor157591.pos_157591
#print axioms Tor157591.tK_ne'
#print axioms Tor157591.h0n_157591
#print axioms Tor157591.hn0_157591
#print axioms Tor157591.hm0_157591
#print axioms Tor157591.tr157591
#print axioms Tor157591.n_ne
#print axioms Tor157591.H157591

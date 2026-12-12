/-
  bsd/Tor132405.lean — T39 (goal G289f-4h-5g, first piece): the torsion data StepN.TorData, the relations
  PtClsN2.TorRel and the hypotheses Rank3FinalN.Hyp for E_n, n = 132405, ps = [2, 3, 5, 7, 13, 97] (as bsd/TorGen,
  bsd/TorGen2 for n = 42486), all by rfl.
    td132405, tr132405, h0n_132405, hn0_132405, hm0_132405, H132405
  Lean 4 core plus bsd/TorGen, bsd/Rank3FinalN, bsd/QModelZ.
-/
import bsd.TorGen
import bsd.Rank3FinalN
import bsd.QModelZ

namespace Tor132405
open DetChain LibRing LibRat LibInt QModel QCls B5S SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN QModelZ TorGen

def n132405 : Q := nz 132405
def tK : List Bool := [false, true, true, true, true, true]
def fK : List Bool := [true, true, true, true, true, true]
def P132405 : List Nat := [2, 3, 5, 7, 13, 97]

theorem negQ_n : negQ n132405 = normQ (-132405) 1 one_pos' := negQ_nz 132405

theorem e0n : sub ratR zeroQ n132405 = castQ (clsL true P132405 tK * (1 * 1)) := cvalI 0 132405 _ rfl
theorem e0m : sub ratR zeroQ (negQ n132405) = castQ (clsL false P132405 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 0 (-132405) _ rfl
theorem en0 : sub ratR n132405 zeroQ = castQ (clsL false P132405 tK * (1 * 1)) := cvalI 132405 0 _ rfl
theorem enm : sub ratR n132405 (negQ n132405) = castQ (clsL false P132405 fK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 132405 (-132405) _ rfl
theorem em0 : sub ratR (negQ n132405) zeroQ = castQ (clsL true P132405 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-132405) 0 _ rfl
theorem emn : sub ratR (negQ n132405) n132405 = castQ (clsL true P132405 fK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-132405) 132405 _ rfl

/-- **The torsion data of E_132405.** -/
def td132405 : TorData n132405 P132405 where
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

theorem chk_132405 : chkL P132405 = true := rfl
theorem pos_132405 : posL P132405 = true := rfl

theorem tK_ne' (b : List Bool) (h : tK = b) (h' : b = zL P132405) : False :=
  Bool.noConfusion (congrArg (fun l => l.tail.headD false) (h.trans h'))

theorem h0n_132405 : ∀ T : Q, sub ratR zeroQ n132405 ≠ ratR.mul T T :=
  nonsq_of P132405 chk_132405 pos_132405 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ e0n

theorem hn0_132405 : ∀ T : Q, sub ratR n132405 zeroQ ≠ ratR.mul T T :=
  nonsq_of P132405 chk_132405 pos_132405 false tK rfl 1 TransStep2.one_ne (fun _ h => tK_ne' tK rfl h) _ en0

theorem hm0_132405 : ∀ T : Q, sub ratR (negQ n132405) zeroQ ≠ ratR.mul T T :=
  nonsq_of P132405 chk_132405 pos_132405 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ em0

theorem tr132405 : TorRel n132405 P132405 td132405 where
  r01a := rfl
  r01b := rfl
  r02a := rfl
  r02b := rfl
  r12a := rfl
  r12b := rfl

theorem n_ne : n132405 ≠ zeroQ :=
  normQ_ne_zero one_pos' (fun h => Nat.noConfusion (Int.ofNat.inj h))

theorem H132405 : Hyp n132405 P132405 td132405 :=
  ⟨chk_132405, pos_132405, tr132405, n_ne, h0n_132405, hn0_132405, hm0_132405⟩

end Tor132405

#print axioms Tor132405.negQ_n
#print axioms Tor132405.e0n
#print axioms Tor132405.e0m
#print axioms Tor132405.en0
#print axioms Tor132405.enm
#print axioms Tor132405.em0
#print axioms Tor132405.emn
#print axioms Tor132405.chk_132405
#print axioms Tor132405.pos_132405
#print axioms Tor132405.tK_ne'
#print axioms Tor132405.h0n_132405
#print axioms Tor132405.hn0_132405
#print axioms Tor132405.hm0_132405
#print axioms Tor132405.tr132405
#print axioms Tor132405.n_ne
#print axioms Tor132405.H132405

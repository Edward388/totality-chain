/-
  bsd/Tor28007.lean — T39 (goal G289f-4h-5g, first piece): the torsion data StepN.TorData, the relations
  PtClsN2.TorRel and the hypotheses Rank3FinalN.Hyp for E_n, n = 28007, ps = [2, 7, 4001] (as bsd/TorGen,
  bsd/TorGen2 for n = 42486), all by rfl.
    td28007, tr28007, h0n_28007, hn0_28007, hm0_28007, H28007
  Lean 4 core plus bsd/TorGen, bsd/Rank3FinalN, bsd/QModelZ.
-/
import bsd.TorGen
import bsd.Rank3FinalN
import bsd.QModelZ

namespace Tor28007
open DetChain LibRing LibRat LibInt QModel QCls B5S SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN QModelZ TorGen

def n28007 : Q := nz 28007
def tK : List Bool := [false, true, true]
def fK : List Bool := [true, true, true]
def P28007 : List Nat := [2, 7, 4001]

theorem negQ_n : negQ n28007 = normQ (-28007) 1 one_pos' := negQ_nz 28007

theorem e0n : sub ratR zeroQ n28007 = castQ (clsL true P28007 tK * (1 * 1)) := cvalI 0 28007 _ rfl
theorem e0m : sub ratR zeroQ (negQ n28007) = castQ (clsL false P28007 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 0 (-28007) _ rfl
theorem en0 : sub ratR n28007 zeroQ = castQ (clsL false P28007 tK * (1 * 1)) := cvalI 28007 0 _ rfl
theorem enm : sub ratR n28007 (negQ n28007) = castQ (clsL false P28007 fK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 28007 (-28007) _ rfl
theorem em0 : sub ratR (negQ n28007) zeroQ = castQ (clsL true P28007 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-28007) 0 _ rfl
theorem emn : sub ratR (negQ n28007) n28007 = castQ (clsL true P28007 fK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-28007) 28007 _ rfl

/-- **The torsion data of E_28007.** -/
def td28007 : TorData n28007 P28007 where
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

theorem chk_28007 : chkL P28007 = true := rfl
theorem pos_28007 : posL P28007 = true := rfl

theorem tK_ne' (b : List Bool) (h : tK = b) (h' : b = zL P28007) : False :=
  Bool.noConfusion (congrArg (fun l => l.tail.headD false) (h.trans h'))

theorem h0n_28007 : ∀ T : Q, sub ratR zeroQ n28007 ≠ ratR.mul T T :=
  nonsq_of P28007 chk_28007 pos_28007 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ e0n

theorem hn0_28007 : ∀ T : Q, sub ratR n28007 zeroQ ≠ ratR.mul T T :=
  nonsq_of P28007 chk_28007 pos_28007 false tK rfl 1 TransStep2.one_ne (fun _ h => tK_ne' tK rfl h) _ en0

theorem hm0_28007 : ∀ T : Q, sub ratR (negQ n28007) zeroQ ≠ ratR.mul T T :=
  nonsq_of P28007 chk_28007 pos_28007 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ em0

theorem tr28007 : TorRel n28007 P28007 td28007 where
  r01a := rfl
  r01b := rfl
  r02a := rfl
  r02b := rfl
  r12a := rfl
  r12b := rfl

theorem n_ne : n28007 ≠ zeroQ :=
  normQ_ne_zero one_pos' (fun h => Nat.noConfusion (Int.ofNat.inj h))

theorem H28007 : Hyp n28007 P28007 td28007 :=
  ⟨chk_28007, pos_28007, tr28007, n_ne, h0n_28007, hn0_28007, hm0_28007⟩

end Tor28007

#print axioms Tor28007.negQ_n
#print axioms Tor28007.e0n
#print axioms Tor28007.e0m
#print axioms Tor28007.en0
#print axioms Tor28007.enm
#print axioms Tor28007.em0
#print axioms Tor28007.emn
#print axioms Tor28007.chk_28007
#print axioms Tor28007.pos_28007
#print axioms Tor28007.tK_ne'
#print axioms Tor28007.h0n_28007
#print axioms Tor28007.hn0_28007
#print axioms Tor28007.hm0_28007
#print axioms Tor28007.tr28007
#print axioms Tor28007.n_ne
#print axioms Tor28007.H28007

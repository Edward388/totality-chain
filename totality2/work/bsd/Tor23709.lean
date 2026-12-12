/-
  bsd/Tor23709.lean — T39 (goal G289f-4h-5g, first piece): the torsion data StepN.TorData, the relations
  PtClsN2.TorRel and the hypotheses Rank3FinalN.Hyp for E_n, n = 23709, ps = [2, 3, 7, 1129] (as bsd/TorGen,
  bsd/TorGen2 for n = 42486), all by rfl.
    td23709, tr23709, h0n_23709, hn0_23709, hm0_23709, H23709
  Lean 4 core plus bsd/TorGen, bsd/Rank3FinalN, bsd/QModelZ.
-/
import bsd.TorGen
import bsd.Rank3FinalN
import bsd.QModelZ

namespace Tor23709
open DetChain LibRing LibRat LibInt QModel QCls B5S SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN QModelZ TorGen

def n23709 : Q := nz 23709
def tK : List Bool := [false, true, true, true]
def fK : List Bool := [true, true, true, true]
def P23709 : List Nat := [2, 3, 7, 1129]

theorem negQ_n : negQ n23709 = normQ (-23709) 1 one_pos' := negQ_nz 23709

theorem e0n : sub ratR zeroQ n23709 = castQ (clsL true P23709 tK * (1 * 1)) := cvalI 0 23709 _ rfl
theorem e0m : sub ratR zeroQ (negQ n23709) = castQ (clsL false P23709 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 0 (-23709) _ rfl
theorem en0 : sub ratR n23709 zeroQ = castQ (clsL false P23709 tK * (1 * 1)) := cvalI 23709 0 _ rfl
theorem enm : sub ratR n23709 (negQ n23709) = castQ (clsL false P23709 fK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 23709 (-23709) _ rfl
theorem em0 : sub ratR (negQ n23709) zeroQ = castQ (clsL true P23709 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-23709) 0 _ rfl
theorem emn : sub ratR (negQ n23709) n23709 = castQ (clsL true P23709 fK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-23709) 23709 _ rfl

/-- **The torsion data of E_23709.** -/
def td23709 : TorData n23709 P23709 where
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

theorem chk_23709 : chkL P23709 = true := rfl
theorem pos_23709 : posL P23709 = true := rfl

theorem tK_ne' (b : List Bool) (h : tK = b) (h' : b = zL P23709) : False :=
  Bool.noConfusion (congrArg (fun l => l.tail.headD false) (h.trans h'))

theorem h0n_23709 : ∀ T : Q, sub ratR zeroQ n23709 ≠ ratR.mul T T :=
  nonsq_of P23709 chk_23709 pos_23709 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ e0n

theorem hn0_23709 : ∀ T : Q, sub ratR n23709 zeroQ ≠ ratR.mul T T :=
  nonsq_of P23709 chk_23709 pos_23709 false tK rfl 1 TransStep2.one_ne (fun _ h => tK_ne' tK rfl h) _ en0

theorem hm0_23709 : ∀ T : Q, sub ratR (negQ n23709) zeroQ ≠ ratR.mul T T :=
  nonsq_of P23709 chk_23709 pos_23709 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ em0

theorem tr23709 : TorRel n23709 P23709 td23709 where
  r01a := rfl
  r01b := rfl
  r02a := rfl
  r02b := rfl
  r12a := rfl
  r12b := rfl

theorem n_ne : n23709 ≠ zeroQ :=
  normQ_ne_zero one_pos' (fun h => Nat.noConfusion (Int.ofNat.inj h))

theorem H23709 : Hyp n23709 P23709 td23709 :=
  ⟨chk_23709, pos_23709, tr23709, n_ne, h0n_23709, hn0_23709, hm0_23709⟩

end Tor23709

#print axioms Tor23709.negQ_n
#print axioms Tor23709.e0n
#print axioms Tor23709.e0m
#print axioms Tor23709.en0
#print axioms Tor23709.enm
#print axioms Tor23709.em0
#print axioms Tor23709.emn
#print axioms Tor23709.chk_23709
#print axioms Tor23709.pos_23709
#print axioms Tor23709.tK_ne'
#print axioms Tor23709.h0n_23709
#print axioms Tor23709.hn0_23709
#print axioms Tor23709.hm0_23709
#print axioms Tor23709.tr23709
#print axioms Tor23709.n_ne
#print axioms Tor23709.H23709

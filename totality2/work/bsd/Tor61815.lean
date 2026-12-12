/-
  bsd/Tor61815.lean — T39 (goal G289f-4h-5g, first piece): the torsion data StepN.TorData, the relations
  PtClsN2.TorRel and the hypotheses Rank3FinalN.Hyp for E_n, n = 61815, ps = [2, 3, 5, 13, 317] (as bsd/TorGen,
  bsd/TorGen2 for n = 42486), all by rfl.
    td61815, tr61815, h0n_61815, hn0_61815, hm0_61815, H61815
  Lean 4 core plus bsd/TorGen, bsd/Rank3FinalN, bsd/QModelZ.
-/
import bsd.TorGen
import bsd.Rank3FinalN
import bsd.QModelZ

namespace Tor61815
open DetChain LibRing LibRat LibInt QModel QCls B5S SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN QModelZ TorGen

def n61815 : Q := nz 61815
def tK : List Bool := [false, true, true, true, true]
def fK : List Bool := [true, true, true, true, true]
def P61815 : List Nat := [2, 3, 5, 13, 317]

theorem negQ_n : negQ n61815 = normQ (-61815) 1 one_pos' := negQ_nz 61815

theorem e0n : sub ratR zeroQ n61815 = castQ (clsL true P61815 tK * (1 * 1)) := cvalI 0 61815 _ rfl
theorem e0m : sub ratR zeroQ (negQ n61815) = castQ (clsL false P61815 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 0 (-61815) _ rfl
theorem en0 : sub ratR n61815 zeroQ = castQ (clsL false P61815 tK * (1 * 1)) := cvalI 61815 0 _ rfl
theorem enm : sub ratR n61815 (negQ n61815) = castQ (clsL false P61815 fK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 61815 (-61815) _ rfl
theorem em0 : sub ratR (negQ n61815) zeroQ = castQ (clsL true P61815 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-61815) 0 _ rfl
theorem emn : sub ratR (negQ n61815) n61815 = castQ (clsL true P61815 fK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-61815) 61815 _ rfl

/-- **The torsion data of E_61815.** -/
def td61815 : TorData n61815 P61815 where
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

theorem chk_61815 : chkL P61815 = true := rfl
theorem pos_61815 : posL P61815 = true := rfl

theorem tK_ne' (b : List Bool) (h : tK = b) (h' : b = zL P61815) : False :=
  Bool.noConfusion (congrArg (fun l => l.tail.headD false) (h.trans h'))

theorem h0n_61815 : ∀ T : Q, sub ratR zeroQ n61815 ≠ ratR.mul T T :=
  nonsq_of P61815 chk_61815 pos_61815 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ e0n

theorem hn0_61815 : ∀ T : Q, sub ratR n61815 zeroQ ≠ ratR.mul T T :=
  nonsq_of P61815 chk_61815 pos_61815 false tK rfl 1 TransStep2.one_ne (fun _ h => tK_ne' tK rfl h) _ en0

theorem hm0_61815 : ∀ T : Q, sub ratR (negQ n61815) zeroQ ≠ ratR.mul T T :=
  nonsq_of P61815 chk_61815 pos_61815 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ em0

theorem tr61815 : TorRel n61815 P61815 td61815 where
  r01a := rfl
  r01b := rfl
  r02a := rfl
  r02b := rfl
  r12a := rfl
  r12b := rfl

theorem n_ne : n61815 ≠ zeroQ :=
  normQ_ne_zero one_pos' (fun h => Nat.noConfusion (Int.ofNat.inj h))

theorem H61815 : Hyp n61815 P61815 td61815 :=
  ⟨chk_61815, pos_61815, tr61815, n_ne, h0n_61815, hn0_61815, hm0_61815⟩

end Tor61815

#print axioms Tor61815.negQ_n
#print axioms Tor61815.e0n
#print axioms Tor61815.e0m
#print axioms Tor61815.en0
#print axioms Tor61815.enm
#print axioms Tor61815.em0
#print axioms Tor61815.emn
#print axioms Tor61815.chk_61815
#print axioms Tor61815.pos_61815
#print axioms Tor61815.tK_ne'
#print axioms Tor61815.h0n_61815
#print axioms Tor61815.hn0_61815
#print axioms Tor61815.hm0_61815
#print axioms Tor61815.tr61815
#print axioms Tor61815.n_ne
#print axioms Tor61815.H61815

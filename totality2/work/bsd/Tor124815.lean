/-
  bsd/Tor124815.lean — T39 (goal G289f-4h-5g, first piece): the torsion data StepN.TorData, the relations
  PtClsN2.TorRel and the hypotheses Rank3FinalN.Hyp for E_n, n = 124815, ps = [2, 3, 5, 53, 157] (as bsd/TorGen,
  bsd/TorGen2 for n = 42486), all by rfl.
    td124815, tr124815, h0n_124815, hn0_124815, hm0_124815, H124815
  Lean 4 core plus bsd/TorGen, bsd/Rank3FinalN, bsd/QModelZ.
-/
import bsd.TorGen
import bsd.Rank3FinalN
import bsd.QModelZ

namespace Tor124815
open DetChain LibRing LibRat LibInt QModel QCls B5S SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN QModelZ TorGen

def n124815 : Q := nz 124815
def tK : List Bool := [false, true, true, true, true]
def fK : List Bool := [true, true, true, true, true]
def P124815 : List Nat := [2, 3, 5, 53, 157]

theorem negQ_n : negQ n124815 = normQ (-124815) 1 one_pos' := negQ_nz 124815

theorem e0n : sub ratR zeroQ n124815 = castQ (clsL true P124815 tK * (1 * 1)) := cvalI 0 124815 _ rfl
theorem e0m : sub ratR zeroQ (negQ n124815) = castQ (clsL false P124815 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 0 (-124815) _ rfl
theorem en0 : sub ratR n124815 zeroQ = castQ (clsL false P124815 tK * (1 * 1)) := cvalI 124815 0 _ rfl
theorem enm : sub ratR n124815 (negQ n124815) = castQ (clsL false P124815 fK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 124815 (-124815) _ rfl
theorem em0 : sub ratR (negQ n124815) zeroQ = castQ (clsL true P124815 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-124815) 0 _ rfl
theorem emn : sub ratR (negQ n124815) n124815 = castQ (clsL true P124815 fK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-124815) 124815 _ rfl

/-- **The torsion data of E_124815.** -/
def td124815 : TorData n124815 P124815 where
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

theorem chk_124815 : chkL P124815 = true := rfl
theorem pos_124815 : posL P124815 = true := rfl

theorem tK_ne' (b : List Bool) (h : tK = b) (h' : b = zL P124815) : False :=
  Bool.noConfusion (congrArg (fun l => l.tail.headD false) (h.trans h'))

theorem h0n_124815 : ∀ T : Q, sub ratR zeroQ n124815 ≠ ratR.mul T T :=
  nonsq_of P124815 chk_124815 pos_124815 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ e0n

theorem hn0_124815 : ∀ T : Q, sub ratR n124815 zeroQ ≠ ratR.mul T T :=
  nonsq_of P124815 chk_124815 pos_124815 false tK rfl 1 TransStep2.one_ne (fun _ h => tK_ne' tK rfl h) _ en0

theorem hm0_124815 : ∀ T : Q, sub ratR (negQ n124815) zeroQ ≠ ratR.mul T T :=
  nonsq_of P124815 chk_124815 pos_124815 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ em0

theorem tr124815 : TorRel n124815 P124815 td124815 where
  r01a := rfl
  r01b := rfl
  r02a := rfl
  r02b := rfl
  r12a := rfl
  r12b := rfl

theorem n_ne : n124815 ≠ zeroQ :=
  normQ_ne_zero one_pos' (fun h => Nat.noConfusion (Int.ofNat.inj h))

theorem H124815 : Hyp n124815 P124815 td124815 :=
  ⟨chk_124815, pos_124815, tr124815, n_ne, h0n_124815, hn0_124815, hm0_124815⟩

end Tor124815

#print axioms Tor124815.negQ_n
#print axioms Tor124815.e0n
#print axioms Tor124815.e0m
#print axioms Tor124815.en0
#print axioms Tor124815.enm
#print axioms Tor124815.em0
#print axioms Tor124815.emn
#print axioms Tor124815.chk_124815
#print axioms Tor124815.pos_124815
#print axioms Tor124815.tK_ne'
#print axioms Tor124815.h0n_124815
#print axioms Tor124815.hn0_124815
#print axioms Tor124815.hm0_124815
#print axioms Tor124815.tr124815
#print axioms Tor124815.n_ne
#print axioms Tor124815.H124815

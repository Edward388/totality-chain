/-
  bsd/Tor149495.lean — T39 (goal G289f-4h-5g, first piece): the torsion data StepN.TorData, the relations
  PtClsN2.TorRel and the hypotheses Rank3FinalN.Hyp for E_n, n = 149495, ps = [2, 5, 29, 1031] (as bsd/TorGen,
  bsd/TorGen2 for n = 42486), all by rfl.
    td149495, tr149495, h0n_149495, hn0_149495, hm0_149495, H149495
  Lean 4 core plus bsd/TorGen, bsd/Rank3FinalN, bsd/QModelZ.
-/
import bsd.TorGen
import bsd.Rank3FinalN
import bsd.QModelZ

namespace Tor149495
open DetChain LibRing LibRat LibInt QModel QCls B5S SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN QModelZ TorGen

def n149495 : Q := nz 149495
def tK : List Bool := [false, true, true, true]
def fK : List Bool := [true, true, true, true]
def P149495 : List Nat := [2, 5, 29, 1031]

theorem negQ_n : negQ n149495 = normQ (-149495) 1 one_pos' := negQ_nz 149495

theorem e0n : sub ratR zeroQ n149495 = castQ (clsL true P149495 tK * (1 * 1)) := cvalI 0 149495 _ rfl
theorem e0m : sub ratR zeroQ (negQ n149495) = castQ (clsL false P149495 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 0 (-149495) _ rfl
theorem en0 : sub ratR n149495 zeroQ = castQ (clsL false P149495 tK * (1 * 1)) := cvalI 149495 0 _ rfl
theorem enm : sub ratR n149495 (negQ n149495) = castQ (clsL false P149495 fK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 149495 (-149495) _ rfl
theorem em0 : sub ratR (negQ n149495) zeroQ = castQ (clsL true P149495 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-149495) 0 _ rfl
theorem emn : sub ratR (negQ n149495) n149495 = castQ (clsL true P149495 fK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-149495) 149495 _ rfl

/-- **The torsion data of E_149495.** -/
def td149495 : TorData n149495 P149495 where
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

theorem chk_149495 : chkL P149495 = true := rfl
theorem pos_149495 : posL P149495 = true := rfl

theorem tK_ne' (b : List Bool) (h : tK = b) (h' : b = zL P149495) : False :=
  Bool.noConfusion (congrArg (fun l => l.tail.headD false) (h.trans h'))

theorem h0n_149495 : ∀ T : Q, sub ratR zeroQ n149495 ≠ ratR.mul T T :=
  nonsq_of P149495 chk_149495 pos_149495 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ e0n

theorem hn0_149495 : ∀ T : Q, sub ratR n149495 zeroQ ≠ ratR.mul T T :=
  nonsq_of P149495 chk_149495 pos_149495 false tK rfl 1 TransStep2.one_ne (fun _ h => tK_ne' tK rfl h) _ en0

theorem hm0_149495 : ∀ T : Q, sub ratR (negQ n149495) zeroQ ≠ ratR.mul T T :=
  nonsq_of P149495 chk_149495 pos_149495 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ em0

theorem tr149495 : TorRel n149495 P149495 td149495 where
  r01a := rfl
  r01b := rfl
  r02a := rfl
  r02b := rfl
  r12a := rfl
  r12b := rfl

theorem n_ne : n149495 ≠ zeroQ :=
  normQ_ne_zero one_pos' (fun h => Nat.noConfusion (Int.ofNat.inj h))

theorem H149495 : Hyp n149495 P149495 td149495 :=
  ⟨chk_149495, pos_149495, tr149495, n_ne, h0n_149495, hn0_149495, hm0_149495⟩

end Tor149495

#print axioms Tor149495.negQ_n
#print axioms Tor149495.e0n
#print axioms Tor149495.e0m
#print axioms Tor149495.en0
#print axioms Tor149495.enm
#print axioms Tor149495.em0
#print axioms Tor149495.emn
#print axioms Tor149495.chk_149495
#print axioms Tor149495.pos_149495
#print axioms Tor149495.tK_ne'
#print axioms Tor149495.h0n_149495
#print axioms Tor149495.hn0_149495
#print axioms Tor149495.hm0_149495
#print axioms Tor149495.tr149495
#print axioms Tor149495.n_ne
#print axioms Tor149495.H149495

/-
  bsd/Tor92157.lean — T39 (goal G289f-4h-5g, first piece): the torsion data StepN.TorData, the relations
  PtClsN2.TorRel and the hypotheses Rank3FinalN.Hyp for E_n, n = 92157, ps = [2, 3, 13, 17, 139] (as bsd/TorGen,
  bsd/TorGen2 for n = 42486), all by rfl.
    td92157, tr92157, h0n_92157, hn0_92157, hm0_92157, H92157
  Lean 4 core plus bsd/TorGen, bsd/Rank3FinalN, bsd/QModelZ.
-/
import bsd.TorGen
import bsd.Rank3FinalN
import bsd.QModelZ

namespace Tor92157
open DetChain LibRing LibRat LibInt QModel QCls B5S SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN QModelZ TorGen

def n92157 : Q := nz 92157
def tK : List Bool := [false, true, true, true, true]
def fK : List Bool := [true, true, true, true, true]
def P92157 : List Nat := [2, 3, 13, 17, 139]

theorem negQ_n : negQ n92157 = normQ (-92157) 1 one_pos' := negQ_nz 92157

theorem e0n : sub ratR zeroQ n92157 = castQ (clsL true P92157 tK * (1 * 1)) := cvalI 0 92157 _ rfl
theorem e0m : sub ratR zeroQ (negQ n92157) = castQ (clsL false P92157 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 0 (-92157) _ rfl
theorem en0 : sub ratR n92157 zeroQ = castQ (clsL false P92157 tK * (1 * 1)) := cvalI 92157 0 _ rfl
theorem enm : sub ratR n92157 (negQ n92157) = castQ (clsL false P92157 fK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 92157 (-92157) _ rfl
theorem em0 : sub ratR (negQ n92157) zeroQ = castQ (clsL true P92157 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-92157) 0 _ rfl
theorem emn : sub ratR (negQ n92157) n92157 = castQ (clsL true P92157 fK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-92157) 92157 _ rfl

/-- **The torsion data of E_92157.** -/
def td92157 : TorData n92157 P92157 where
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

theorem chk_92157 : chkL P92157 = true := rfl
theorem pos_92157 : posL P92157 = true := rfl

theorem tK_ne' (b : List Bool) (h : tK = b) (h' : b = zL P92157) : False :=
  Bool.noConfusion (congrArg (fun l => l.tail.headD false) (h.trans h'))

theorem h0n_92157 : ∀ T : Q, sub ratR zeroQ n92157 ≠ ratR.mul T T :=
  nonsq_of P92157 chk_92157 pos_92157 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ e0n

theorem hn0_92157 : ∀ T : Q, sub ratR n92157 zeroQ ≠ ratR.mul T T :=
  nonsq_of P92157 chk_92157 pos_92157 false tK rfl 1 TransStep2.one_ne (fun _ h => tK_ne' tK rfl h) _ en0

theorem hm0_92157 : ∀ T : Q, sub ratR (negQ n92157) zeroQ ≠ ratR.mul T T :=
  nonsq_of P92157 chk_92157 pos_92157 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ em0

theorem tr92157 : TorRel n92157 P92157 td92157 where
  r01a := rfl
  r01b := rfl
  r02a := rfl
  r02b := rfl
  r12a := rfl
  r12b := rfl

theorem n_ne : n92157 ≠ zeroQ :=
  normQ_ne_zero one_pos' (fun h => Nat.noConfusion (Int.ofNat.inj h))

theorem H92157 : Hyp n92157 P92157 td92157 :=
  ⟨chk_92157, pos_92157, tr92157, n_ne, h0n_92157, hn0_92157, hm0_92157⟩

end Tor92157

#print axioms Tor92157.negQ_n
#print axioms Tor92157.e0n
#print axioms Tor92157.e0m
#print axioms Tor92157.en0
#print axioms Tor92157.enm
#print axioms Tor92157.em0
#print axioms Tor92157.emn
#print axioms Tor92157.chk_92157
#print axioms Tor92157.pos_92157
#print axioms Tor92157.tK_ne'
#print axioms Tor92157.h0n_92157
#print axioms Tor92157.hn0_92157
#print axioms Tor92157.hm0_92157
#print axioms Tor92157.tr92157
#print axioms Tor92157.n_ne
#print axioms Tor92157.H92157

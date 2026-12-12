/-
  bsd/Tor33117.lean — T39 (goal G289f-4h-5g, first piece): the torsion data StepN.TorData, the relations
  PtClsN2.TorRel and the hypotheses Rank3FinalN.Hyp for E_n, n = 33117, ps = [2, 3, 7, 19, 83] (as bsd/TorGen,
  bsd/TorGen2 for n = 42486), all by rfl.
    td33117, tr33117, h0n_33117, hn0_33117, hm0_33117, H33117
  Lean 4 core plus bsd/TorGen, bsd/Rank3FinalN, bsd/QModelZ.
-/
import bsd.TorGen
import bsd.Rank3FinalN
import bsd.QModelZ

namespace Tor33117
open DetChain LibRing LibRat LibInt QModel QCls B5S SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN QModelZ TorGen

def n33117 : Q := nz 33117
def tK : List Bool := [false, true, true, true, true]
def fK : List Bool := [true, true, true, true, true]
def P33117 : List Nat := [2, 3, 7, 19, 83]

theorem negQ_n : negQ n33117 = normQ (-33117) 1 one_pos' := negQ_nz 33117

theorem e0n : sub ratR zeroQ n33117 = castQ (clsL true P33117 tK * (1 * 1)) := cvalI 0 33117 _ rfl
theorem e0m : sub ratR zeroQ (negQ n33117) = castQ (clsL false P33117 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 0 (-33117) _ rfl
theorem en0 : sub ratR n33117 zeroQ = castQ (clsL false P33117 tK * (1 * 1)) := cvalI 33117 0 _ rfl
theorem enm : sub ratR n33117 (negQ n33117) = castQ (clsL false P33117 fK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 33117 (-33117) _ rfl
theorem em0 : sub ratR (negQ n33117) zeroQ = castQ (clsL true P33117 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-33117) 0 _ rfl
theorem emn : sub ratR (negQ n33117) n33117 = castQ (clsL true P33117 fK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-33117) 33117 _ rfl

/-- **The torsion data of E_33117.** -/
def td33117 : TorData n33117 P33117 where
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

theorem chk_33117 : chkL P33117 = true := rfl
theorem pos_33117 : posL P33117 = true := rfl

theorem tK_ne' (b : List Bool) (h : tK = b) (h' : b = zL P33117) : False :=
  Bool.noConfusion (congrArg (fun l => l.tail.headD false) (h.trans h'))

theorem h0n_33117 : ∀ T : Q, sub ratR zeroQ n33117 ≠ ratR.mul T T :=
  nonsq_of P33117 chk_33117 pos_33117 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ e0n

theorem hn0_33117 : ∀ T : Q, sub ratR n33117 zeroQ ≠ ratR.mul T T :=
  nonsq_of P33117 chk_33117 pos_33117 false tK rfl 1 TransStep2.one_ne (fun _ h => tK_ne' tK rfl h) _ en0

theorem hm0_33117 : ∀ T : Q, sub ratR (negQ n33117) zeroQ ≠ ratR.mul T T :=
  nonsq_of P33117 chk_33117 pos_33117 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ em0

theorem tr33117 : TorRel n33117 P33117 td33117 where
  r01a := rfl
  r01b := rfl
  r02a := rfl
  r02b := rfl
  r12a := rfl
  r12b := rfl

theorem n_ne : n33117 ≠ zeroQ :=
  normQ_ne_zero one_pos' (fun h => Nat.noConfusion (Int.ofNat.inj h))

theorem H33117 : Hyp n33117 P33117 td33117 :=
  ⟨chk_33117, pos_33117, tr33117, n_ne, h0n_33117, hn0_33117, hm0_33117⟩

end Tor33117

#print axioms Tor33117.negQ_n
#print axioms Tor33117.e0n
#print axioms Tor33117.e0m
#print axioms Tor33117.en0
#print axioms Tor33117.enm
#print axioms Tor33117.em0
#print axioms Tor33117.emn
#print axioms Tor33117.chk_33117
#print axioms Tor33117.pos_33117
#print axioms Tor33117.tK_ne'
#print axioms Tor33117.h0n_33117
#print axioms Tor33117.hn0_33117
#print axioms Tor33117.hm0_33117
#print axioms Tor33117.tr33117
#print axioms Tor33117.n_ne
#print axioms Tor33117.H33117

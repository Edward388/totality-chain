/-
  bsd/Tor147934.lean — T39 (goal G289f-4h-5g, first piece): the torsion data StepN.TorData, the relations
  PtClsN2.TorRel and the hypotheses Rank3FinalN.Hyp for E_n, n = 147934, ps = [2, 17, 19, 229] (as bsd/TorGen,
  bsd/TorGen2 for n = 42486), all by rfl.
    td147934, tr147934, h0n_147934, hn0_147934, hm0_147934, H147934
  Lean 4 core plus bsd/TorGen, bsd/Rank3FinalN, bsd/QModelZ.
-/
import bsd.TorGen
import bsd.Rank3FinalN
import bsd.QModelZ

namespace Tor147934
open DetChain LibRing LibRat LibInt QModel QCls B5S SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN QModelZ TorGen

def n147934 : Q := nz 147934
def tK : List Bool := [true, true, true, true]
def fK : List Bool := [false, true, true, true]
def P147934 : List Nat := [2, 17, 19, 229]

theorem negQ_n : negQ n147934 = normQ (-147934) 1 one_pos' := negQ_nz 147934

theorem e0n : sub ratR zeroQ n147934 = castQ (clsL true P147934 tK * (1 * 1)) := cvalI 0 147934 _ rfl
theorem e0m : sub ratR zeroQ (negQ n147934) = castQ (clsL false P147934 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 0 (-147934) _ rfl
theorem en0 : sub ratR n147934 zeroQ = castQ (clsL false P147934 tK * (1 * 1)) := cvalI 147934 0 _ rfl
theorem enm : sub ratR n147934 (negQ n147934) = castQ (clsL false P147934 fK * (2 * 2)) := by
  rw [negQ_n]; exact cvalI 147934 (-147934) _ rfl
theorem em0 : sub ratR (negQ n147934) zeroQ = castQ (clsL true P147934 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-147934) 0 _ rfl
theorem emn : sub ratR (negQ n147934) n147934 = castQ (clsL true P147934 fK * (2 * 2)) := by
  rw [negQ_n]; exact cvalI (-147934) 147934 _ rfl

/-- **The torsion data of E_147934.** -/
def td147934 : TorData n147934 P147934 where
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
  mnm := 2
  km0 := true
  bm0 := tK
  mm0 := 1
  kmn := true
  bmn := fK
  mmn := 2
  l0n := rfl
  l0m := rfl
  ln0 := rfl
  lnm := rfl
  lm0 := rfl
  lmn := rfl
  h0n := TransStep2.one_ne
  h0m := TransStep2.one_ne
  hn0 := TransStep2.one_ne
  hnm := two_ne'
  hm0 := TransStep2.one_ne
  hmn := two_ne'
  e0n := e0n
  e0m := e0m
  en0 := en0
  enm := enm
  em0 := em0
  emn := emn

theorem chk_147934 : chkL P147934 = true := rfl
theorem pos_147934 : posL P147934 = true := rfl

theorem tK_ne' (b : List Bool) (h : tK = b) (h' : b = zL P147934) : False :=
  Bool.noConfusion (congrArg (fun l => l.headD false) (h.trans h'))

theorem h0n_147934 : ∀ T : Q, sub ratR zeroQ n147934 ≠ ratR.mul T T :=
  nonsq_of P147934 chk_147934 pos_147934 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ e0n

theorem hn0_147934 : ∀ T : Q, sub ratR n147934 zeroQ ≠ ratR.mul T T :=
  nonsq_of P147934 chk_147934 pos_147934 false tK rfl 1 TransStep2.one_ne (fun _ h => tK_ne' tK rfl h) _ en0

theorem hm0_147934 : ∀ T : Q, sub ratR (negQ n147934) zeroQ ≠ ratR.mul T T :=
  nonsq_of P147934 chk_147934 pos_147934 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ em0

theorem tr147934 : TorRel n147934 P147934 td147934 where
  r01a := rfl
  r01b := rfl
  r02a := rfl
  r02b := rfl
  r12a := rfl
  r12b := rfl

theorem n_ne : n147934 ≠ zeroQ :=
  normQ_ne_zero one_pos' (fun h => Nat.noConfusion (Int.ofNat.inj h))

theorem H147934 : Hyp n147934 P147934 td147934 :=
  ⟨chk_147934, pos_147934, tr147934, n_ne, h0n_147934, hn0_147934, hm0_147934⟩

end Tor147934

#print axioms Tor147934.negQ_n
#print axioms Tor147934.e0n
#print axioms Tor147934.e0m
#print axioms Tor147934.en0
#print axioms Tor147934.enm
#print axioms Tor147934.em0
#print axioms Tor147934.emn
#print axioms Tor147934.chk_147934
#print axioms Tor147934.pos_147934
#print axioms Tor147934.tK_ne'
#print axioms Tor147934.h0n_147934
#print axioms Tor147934.hn0_147934
#print axioms Tor147934.hm0_147934
#print axioms Tor147934.tr147934
#print axioms Tor147934.n_ne
#print axioms Tor147934.H147934

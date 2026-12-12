/-
  bsd/Tor41582.lean — T39 (goal G289f-4h-5g, first piece): the torsion data StepN.TorData, the relations
  PtClsN2.TorRel and the hypotheses Rank3FinalN.Hyp for E_n, n = 41582, ps = [2, 17, 1223] (as bsd/TorGen,
  bsd/TorGen2 for n = 42486), all by rfl.
    td41582, tr41582, h0n_41582, hn0_41582, hm0_41582, H41582
  Lean 4 core plus bsd/TorGen, bsd/Rank3FinalN, bsd/QModelZ.
-/
import bsd.TorGen
import bsd.Rank3FinalN
import bsd.QModelZ

namespace Tor41582
open DetChain LibRing LibRat LibInt QModel QCls B5S SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN QModelZ TorGen

def n41582 : Q := nz 41582
def tK : List Bool := [true, true, true]
def fK : List Bool := [false, true, true]
def P41582 : List Nat := [2, 17, 1223]

theorem negQ_n : negQ n41582 = normQ (-41582) 1 one_pos' := negQ_nz 41582

theorem e0n : sub ratR zeroQ n41582 = castQ (clsL true P41582 tK * (1 * 1)) := cvalI 0 41582 _ rfl
theorem e0m : sub ratR zeroQ (negQ n41582) = castQ (clsL false P41582 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 0 (-41582) _ rfl
theorem en0 : sub ratR n41582 zeroQ = castQ (clsL false P41582 tK * (1 * 1)) := cvalI 41582 0 _ rfl
theorem enm : sub ratR n41582 (negQ n41582) = castQ (clsL false P41582 fK * (2 * 2)) := by
  rw [negQ_n]; exact cvalI 41582 (-41582) _ rfl
theorem em0 : sub ratR (negQ n41582) zeroQ = castQ (clsL true P41582 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-41582) 0 _ rfl
theorem emn : sub ratR (negQ n41582) n41582 = castQ (clsL true P41582 fK * (2 * 2)) := by
  rw [negQ_n]; exact cvalI (-41582) 41582 _ rfl

/-- **The torsion data of E_41582.** -/
def td41582 : TorData n41582 P41582 where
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

theorem chk_41582 : chkL P41582 = true := rfl
theorem pos_41582 : posL P41582 = true := rfl

theorem tK_ne' (b : List Bool) (h : tK = b) (h' : b = zL P41582) : False :=
  Bool.noConfusion (congrArg (fun l => l.headD false) (h.trans h'))

theorem h0n_41582 : ∀ T : Q, sub ratR zeroQ n41582 ≠ ratR.mul T T :=
  nonsq_of P41582 chk_41582 pos_41582 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ e0n

theorem hn0_41582 : ∀ T : Q, sub ratR n41582 zeroQ ≠ ratR.mul T T :=
  nonsq_of P41582 chk_41582 pos_41582 false tK rfl 1 TransStep2.one_ne (fun _ h => tK_ne' tK rfl h) _ en0

theorem hm0_41582 : ∀ T : Q, sub ratR (negQ n41582) zeroQ ≠ ratR.mul T T :=
  nonsq_of P41582 chk_41582 pos_41582 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ em0

theorem tr41582 : TorRel n41582 P41582 td41582 where
  r01a := rfl
  r01b := rfl
  r02a := rfl
  r02b := rfl
  r12a := rfl
  r12b := rfl

theorem n_ne : n41582 ≠ zeroQ :=
  normQ_ne_zero one_pos' (fun h => Nat.noConfusion (Int.ofNat.inj h))

theorem H41582 : Hyp n41582 P41582 td41582 :=
  ⟨chk_41582, pos_41582, tr41582, n_ne, h0n_41582, hn0_41582, hm0_41582⟩

end Tor41582

#print axioms Tor41582.negQ_n
#print axioms Tor41582.e0n
#print axioms Tor41582.e0m
#print axioms Tor41582.en0
#print axioms Tor41582.enm
#print axioms Tor41582.em0
#print axioms Tor41582.emn
#print axioms Tor41582.chk_41582
#print axioms Tor41582.pos_41582
#print axioms Tor41582.tK_ne'
#print axioms Tor41582.h0n_41582
#print axioms Tor41582.hn0_41582
#print axioms Tor41582.hm0_41582
#print axioms Tor41582.tr41582
#print axioms Tor41582.n_ne
#print axioms Tor41582.H41582

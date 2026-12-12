/-
  bsd/Tor19046.lean — T39 (goal G289f-4h-5g, first piece): the torsion data StepN.TorData, the relations
  PtClsN2.TorRel and the hypotheses Rank3FinalN.Hyp for E_n, n = 19046, ps = [2, 89, 107] (as bsd/TorGen,
  bsd/TorGen2 for n = 42486), all by rfl.
    td19046, tr19046, h0n_19046, hn0_19046, hm0_19046, H19046
  Lean 4 core plus bsd/TorGen, bsd/Rank3FinalN, bsd/QModelZ.
-/
import bsd.TorGen
import bsd.Rank3FinalN
import bsd.QModelZ

namespace Tor19046
open DetChain LibRing LibRat LibInt QModel QCls B5S SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN QModelZ TorGen

def n19046 : Q := nz 19046
def tK : List Bool := [true, true, true]
def fK : List Bool := [false, true, true]
def P19046 : List Nat := [2, 89, 107]

theorem negQ_n : negQ n19046 = normQ (-19046) 1 one_pos' := negQ_nz 19046

theorem e0n : sub ratR zeroQ n19046 = castQ (clsL true P19046 tK * (1 * 1)) := cvalI 0 19046 _ rfl
theorem e0m : sub ratR zeroQ (negQ n19046) = castQ (clsL false P19046 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 0 (-19046) _ rfl
theorem en0 : sub ratR n19046 zeroQ = castQ (clsL false P19046 tK * (1 * 1)) := cvalI 19046 0 _ rfl
theorem enm : sub ratR n19046 (negQ n19046) = castQ (clsL false P19046 fK * (2 * 2)) := by
  rw [negQ_n]; exact cvalI 19046 (-19046) _ rfl
theorem em0 : sub ratR (negQ n19046) zeroQ = castQ (clsL true P19046 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-19046) 0 _ rfl
theorem emn : sub ratR (negQ n19046) n19046 = castQ (clsL true P19046 fK * (2 * 2)) := by
  rw [negQ_n]; exact cvalI (-19046) 19046 _ rfl

/-- **The torsion data of E_19046.** -/
def td19046 : TorData n19046 P19046 where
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

theorem chk_19046 : chkL P19046 = true := rfl
theorem pos_19046 : posL P19046 = true := rfl

theorem tK_ne' (b : List Bool) (h : tK = b) (h' : b = zL P19046) : False :=
  Bool.noConfusion (congrArg (fun l => l.headD false) (h.trans h'))

theorem h0n_19046 : ∀ T : Q, sub ratR zeroQ n19046 ≠ ratR.mul T T :=
  nonsq_of P19046 chk_19046 pos_19046 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ e0n

theorem hn0_19046 : ∀ T : Q, sub ratR n19046 zeroQ ≠ ratR.mul T T :=
  nonsq_of P19046 chk_19046 pos_19046 false tK rfl 1 TransStep2.one_ne (fun _ h => tK_ne' tK rfl h) _ en0

theorem hm0_19046 : ∀ T : Q, sub ratR (negQ n19046) zeroQ ≠ ratR.mul T T :=
  nonsq_of P19046 chk_19046 pos_19046 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ em0

theorem tr19046 : TorRel n19046 P19046 td19046 where
  r01a := rfl
  r01b := rfl
  r02a := rfl
  r02b := rfl
  r12a := rfl
  r12b := rfl

theorem n_ne : n19046 ≠ zeroQ :=
  normQ_ne_zero one_pos' (fun h => Nat.noConfusion (Int.ofNat.inj h))

theorem H19046 : Hyp n19046 P19046 td19046 :=
  ⟨chk_19046, pos_19046, tr19046, n_ne, h0n_19046, hn0_19046, hm0_19046⟩

end Tor19046

#print axioms Tor19046.negQ_n
#print axioms Tor19046.e0n
#print axioms Tor19046.e0m
#print axioms Tor19046.en0
#print axioms Tor19046.enm
#print axioms Tor19046.em0
#print axioms Tor19046.emn
#print axioms Tor19046.chk_19046
#print axioms Tor19046.pos_19046
#print axioms Tor19046.tK_ne'
#print axioms Tor19046.h0n_19046
#print axioms Tor19046.hn0_19046
#print axioms Tor19046.hm0_19046
#print axioms Tor19046.tr19046
#print axioms Tor19046.n_ne
#print axioms Tor19046.H19046

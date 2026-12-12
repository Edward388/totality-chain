/-
  bsd/Tor103727.lean — T39 (goal G289f-4h-5g, first piece): the torsion data StepN.TorData, the relations
  PtClsN2.TorRel and the hypotheses Rank3FinalN.Hyp for E_n, n = 103727, ps = [2, 13, 79, 101] (as bsd/TorGen,
  bsd/TorGen2 for n = 42486), all by rfl.
    td103727, tr103727, h0n_103727, hn0_103727, hm0_103727, H103727
  Lean 4 core plus bsd/TorGen, bsd/Rank3FinalN, bsd/QModelZ.
-/
import bsd.TorGen
import bsd.Rank3FinalN
import bsd.QModelZ

namespace Tor103727
open DetChain LibRing LibRat LibInt QModel QCls B5S SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN QModelZ TorGen

def n103727 : Q := nz 103727
def tK : List Bool := [false, true, true, true]
def fK : List Bool := [true, true, true, true]
def P103727 : List Nat := [2, 13, 79, 101]

theorem negQ_n : negQ n103727 = normQ (-103727) 1 one_pos' := negQ_nz 103727

theorem e0n : sub ratR zeroQ n103727 = castQ (clsL true P103727 tK * (1 * 1)) := cvalI 0 103727 _ rfl
theorem e0m : sub ratR zeroQ (negQ n103727) = castQ (clsL false P103727 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 0 (-103727) _ rfl
theorem en0 : sub ratR n103727 zeroQ = castQ (clsL false P103727 tK * (1 * 1)) := cvalI 103727 0 _ rfl
theorem enm : sub ratR n103727 (negQ n103727) = castQ (clsL false P103727 fK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 103727 (-103727) _ rfl
theorem em0 : sub ratR (negQ n103727) zeroQ = castQ (clsL true P103727 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-103727) 0 _ rfl
theorem emn : sub ratR (negQ n103727) n103727 = castQ (clsL true P103727 fK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-103727) 103727 _ rfl

/-- **The torsion data of E_103727.** -/
def td103727 : TorData n103727 P103727 where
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

theorem chk_103727 : chkL P103727 = true := rfl
theorem pos_103727 : posL P103727 = true := rfl

theorem tK_ne' (b : List Bool) (h : tK = b) (h' : b = zL P103727) : False :=
  Bool.noConfusion (congrArg (fun l => l.tail.headD false) (h.trans h'))

theorem h0n_103727 : ∀ T : Q, sub ratR zeroQ n103727 ≠ ratR.mul T T :=
  nonsq_of P103727 chk_103727 pos_103727 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ e0n

theorem hn0_103727 : ∀ T : Q, sub ratR n103727 zeroQ ≠ ratR.mul T T :=
  nonsq_of P103727 chk_103727 pos_103727 false tK rfl 1 TransStep2.one_ne (fun _ h => tK_ne' tK rfl h) _ en0

theorem hm0_103727 : ∀ T : Q, sub ratR (negQ n103727) zeroQ ≠ ratR.mul T T :=
  nonsq_of P103727 chk_103727 pos_103727 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ em0

theorem tr103727 : TorRel n103727 P103727 td103727 where
  r01a := rfl
  r01b := rfl
  r02a := rfl
  r02b := rfl
  r12a := rfl
  r12b := rfl

theorem n_ne : n103727 ≠ zeroQ :=
  normQ_ne_zero one_pos' (fun h => Nat.noConfusion (Int.ofNat.inj h))

theorem H103727 : Hyp n103727 P103727 td103727 :=
  ⟨chk_103727, pos_103727, tr103727, n_ne, h0n_103727, hn0_103727, hm0_103727⟩

end Tor103727

#print axioms Tor103727.negQ_n
#print axioms Tor103727.e0n
#print axioms Tor103727.e0m
#print axioms Tor103727.en0
#print axioms Tor103727.enm
#print axioms Tor103727.em0
#print axioms Tor103727.emn
#print axioms Tor103727.chk_103727
#print axioms Tor103727.pos_103727
#print axioms Tor103727.tK_ne'
#print axioms Tor103727.h0n_103727
#print axioms Tor103727.hn0_103727
#print axioms Tor103727.hm0_103727
#print axioms Tor103727.tr103727
#print axioms Tor103727.n_ne
#print axioms Tor103727.H103727

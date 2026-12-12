/-
  bsd/Tor77486.lean — T39 (goal G289f-4h-5g, first piece): the torsion data StepN.TorData, the relations
  PtClsN2.TorRel and the hypotheses Rank3FinalN.Hyp for E_n, n = 77486, ps = [2, 17, 43, 53] (as bsd/TorGen,
  bsd/TorGen2 for n = 42486), all by rfl.
    td77486, tr77486, h0n_77486, hn0_77486, hm0_77486, H77486
  Lean 4 core plus bsd/TorGen, bsd/Rank3FinalN, bsd/QModelZ.
-/
import bsd.TorGen
import bsd.Rank3FinalN
import bsd.QModelZ

namespace Tor77486
open DetChain LibRing LibRat LibInt QModel QCls B5S SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN QModelZ TorGen

def n77486 : Q := nz 77486
def tK : List Bool := [true, true, true, true]
def fK : List Bool := [false, true, true, true]
def P77486 : List Nat := [2, 17, 43, 53]

theorem negQ_n : negQ n77486 = normQ (-77486) 1 one_pos' := negQ_nz 77486

theorem e0n : sub ratR zeroQ n77486 = castQ (clsL true P77486 tK * (1 * 1)) := cvalI 0 77486 _ rfl
theorem e0m : sub ratR zeroQ (negQ n77486) = castQ (clsL false P77486 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 0 (-77486) _ rfl
theorem en0 : sub ratR n77486 zeroQ = castQ (clsL false P77486 tK * (1 * 1)) := cvalI 77486 0 _ rfl
theorem enm : sub ratR n77486 (negQ n77486) = castQ (clsL false P77486 fK * (2 * 2)) := by
  rw [negQ_n]; exact cvalI 77486 (-77486) _ rfl
theorem em0 : sub ratR (negQ n77486) zeroQ = castQ (clsL true P77486 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-77486) 0 _ rfl
theorem emn : sub ratR (negQ n77486) n77486 = castQ (clsL true P77486 fK * (2 * 2)) := by
  rw [negQ_n]; exact cvalI (-77486) 77486 _ rfl

/-- **The torsion data of E_77486.** -/
def td77486 : TorData n77486 P77486 where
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

theorem chk_77486 : chkL P77486 = true := rfl
theorem pos_77486 : posL P77486 = true := rfl

theorem tK_ne' (b : List Bool) (h : tK = b) (h' : b = zL P77486) : False :=
  Bool.noConfusion (congrArg (fun l => l.headD false) (h.trans h'))

theorem h0n_77486 : ∀ T : Q, sub ratR zeroQ n77486 ≠ ratR.mul T T :=
  nonsq_of P77486 chk_77486 pos_77486 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ e0n

theorem hn0_77486 : ∀ T : Q, sub ratR n77486 zeroQ ≠ ratR.mul T T :=
  nonsq_of P77486 chk_77486 pos_77486 false tK rfl 1 TransStep2.one_ne (fun _ h => tK_ne' tK rfl h) _ en0

theorem hm0_77486 : ∀ T : Q, sub ratR (negQ n77486) zeroQ ≠ ratR.mul T T :=
  nonsq_of P77486 chk_77486 pos_77486 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ em0

theorem tr77486 : TorRel n77486 P77486 td77486 where
  r01a := rfl
  r01b := rfl
  r02a := rfl
  r02b := rfl
  r12a := rfl
  r12b := rfl

theorem n_ne : n77486 ≠ zeroQ :=
  normQ_ne_zero one_pos' (fun h => Nat.noConfusion (Int.ofNat.inj h))

theorem H77486 : Hyp n77486 P77486 td77486 :=
  ⟨chk_77486, pos_77486, tr77486, n_ne, h0n_77486, hn0_77486, hm0_77486⟩

end Tor77486

#print axioms Tor77486.negQ_n
#print axioms Tor77486.e0n
#print axioms Tor77486.e0m
#print axioms Tor77486.en0
#print axioms Tor77486.enm
#print axioms Tor77486.em0
#print axioms Tor77486.emn
#print axioms Tor77486.chk_77486
#print axioms Tor77486.pos_77486
#print axioms Tor77486.tK_ne'
#print axioms Tor77486.h0n_77486
#print axioms Tor77486.hn0_77486
#print axioms Tor77486.hm0_77486
#print axioms Tor77486.tr77486
#print axioms Tor77486.n_ne
#print axioms Tor77486.H77486

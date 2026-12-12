/-
  bsd/Tor181589.lean — T39 (goal G289f-4h-5g, first piece): the torsion data StepN.TorData, the relations
  PtClsN2.TorRel and the hypotheses Rank3FinalN.Hyp for E_n, n = 181589, ps = [2, 41, 43, 103] (as bsd/TorGen,
  bsd/TorGen2 for n = 42486), all by rfl.
    td181589, tr181589, h0n_181589, hn0_181589, hm0_181589, H181589
  Lean 4 core plus bsd/TorGen, bsd/Rank3FinalN, bsd/QModelZ.
-/
import bsd.TorGen
import bsd.Rank3FinalN
import bsd.QModelZ

namespace Tor181589
open DetChain LibRing LibRat LibInt QModel QCls B5S SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN QModelZ TorGen

def n181589 : Q := nz 181589
def tK : List Bool := [false, true, true, true]
def fK : List Bool := [true, true, true, true]
def P181589 : List Nat := [2, 41, 43, 103]

theorem negQ_n : negQ n181589 = normQ (-181589) 1 one_pos' := negQ_nz 181589

theorem e0n : sub ratR zeroQ n181589 = castQ (clsL true P181589 tK * (1 * 1)) := cvalI 0 181589 _ rfl
theorem e0m : sub ratR zeroQ (negQ n181589) = castQ (clsL false P181589 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 0 (-181589) _ rfl
theorem en0 : sub ratR n181589 zeroQ = castQ (clsL false P181589 tK * (1 * 1)) := cvalI 181589 0 _ rfl
theorem enm : sub ratR n181589 (negQ n181589) = castQ (clsL false P181589 fK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 181589 (-181589) _ rfl
theorem em0 : sub ratR (negQ n181589) zeroQ = castQ (clsL true P181589 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-181589) 0 _ rfl
theorem emn : sub ratR (negQ n181589) n181589 = castQ (clsL true P181589 fK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-181589) 181589 _ rfl

/-- **The torsion data of E_181589.** -/
def td181589 : TorData n181589 P181589 where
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

theorem chk_181589 : chkL P181589 = true := rfl
theorem pos_181589 : posL P181589 = true := rfl

theorem tK_ne' (b : List Bool) (h : tK = b) (h' : b = zL P181589) : False :=
  Bool.noConfusion (congrArg (fun l => l.tail.headD false) (h.trans h'))

theorem h0n_181589 : ∀ T : Q, sub ratR zeroQ n181589 ≠ ratR.mul T T :=
  nonsq_of P181589 chk_181589 pos_181589 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ e0n

theorem hn0_181589 : ∀ T : Q, sub ratR n181589 zeroQ ≠ ratR.mul T T :=
  nonsq_of P181589 chk_181589 pos_181589 false tK rfl 1 TransStep2.one_ne (fun _ h => tK_ne' tK rfl h) _ en0

theorem hm0_181589 : ∀ T : Q, sub ratR (negQ n181589) zeroQ ≠ ratR.mul T T :=
  nonsq_of P181589 chk_181589 pos_181589 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ em0

theorem tr181589 : TorRel n181589 P181589 td181589 where
  r01a := rfl
  r01b := rfl
  r02a := rfl
  r02b := rfl
  r12a := rfl
  r12b := rfl

theorem n_ne : n181589 ≠ zeroQ :=
  normQ_ne_zero one_pos' (fun h => Nat.noConfusion (Int.ofNat.inj h))

theorem H181589 : Hyp n181589 P181589 td181589 :=
  ⟨chk_181589, pos_181589, tr181589, n_ne, h0n_181589, hn0_181589, hm0_181589⟩

end Tor181589

#print axioms Tor181589.negQ_n
#print axioms Tor181589.e0n
#print axioms Tor181589.e0m
#print axioms Tor181589.en0
#print axioms Tor181589.enm
#print axioms Tor181589.em0
#print axioms Tor181589.emn
#print axioms Tor181589.chk_181589
#print axioms Tor181589.pos_181589
#print axioms Tor181589.tK_ne'
#print axioms Tor181589.h0n_181589
#print axioms Tor181589.hn0_181589
#print axioms Tor181589.hm0_181589
#print axioms Tor181589.tr181589
#print axioms Tor181589.n_ne
#print axioms Tor181589.H181589

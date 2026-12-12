/-
  bsd/Tor141661.lean — T39 (goal G289f-4h-5g, first piece): the torsion data StepN.TorData, the relations
  PtClsN2.TorRel and the hypotheses Rank3FinalN.Hyp for E_n, n = 141661, ps = [2, 13, 17, 641] (as bsd/TorGen,
  bsd/TorGen2 for n = 42486), all by rfl.
    td141661, tr141661, h0n_141661, hn0_141661, hm0_141661, H141661
  Lean 4 core plus bsd/TorGen, bsd/Rank3FinalN, bsd/QModelZ.
-/
import bsd.TorGen
import bsd.Rank3FinalN
import bsd.QModelZ

namespace Tor141661
open DetChain LibRing LibRat LibInt QModel QCls B5S SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN QModelZ TorGen

def n141661 : Q := nz 141661
def tK : List Bool := [false, true, true, true]
def fK : List Bool := [true, true, true, true]
def P141661 : List Nat := [2, 13, 17, 641]

theorem negQ_n : negQ n141661 = normQ (-141661) 1 one_pos' := negQ_nz 141661

theorem e0n : sub ratR zeroQ n141661 = castQ (clsL true P141661 tK * (1 * 1)) := cvalI 0 141661 _ rfl
theorem e0m : sub ratR zeroQ (negQ n141661) = castQ (clsL false P141661 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 0 (-141661) _ rfl
theorem en0 : sub ratR n141661 zeroQ = castQ (clsL false P141661 tK * (1 * 1)) := cvalI 141661 0 _ rfl
theorem enm : sub ratR n141661 (negQ n141661) = castQ (clsL false P141661 fK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 141661 (-141661) _ rfl
theorem em0 : sub ratR (negQ n141661) zeroQ = castQ (clsL true P141661 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-141661) 0 _ rfl
theorem emn : sub ratR (negQ n141661) n141661 = castQ (clsL true P141661 fK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-141661) 141661 _ rfl

/-- **The torsion data of E_141661.** -/
def td141661 : TorData n141661 P141661 where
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

theorem chk_141661 : chkL P141661 = true := rfl
theorem pos_141661 : posL P141661 = true := rfl

theorem tK_ne' (b : List Bool) (h : tK = b) (h' : b = zL P141661) : False :=
  Bool.noConfusion (congrArg (fun l => l.tail.headD false) (h.trans h'))

theorem h0n_141661 : ∀ T : Q, sub ratR zeroQ n141661 ≠ ratR.mul T T :=
  nonsq_of P141661 chk_141661 pos_141661 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ e0n

theorem hn0_141661 : ∀ T : Q, sub ratR n141661 zeroQ ≠ ratR.mul T T :=
  nonsq_of P141661 chk_141661 pos_141661 false tK rfl 1 TransStep2.one_ne (fun _ h => tK_ne' tK rfl h) _ en0

theorem hm0_141661 : ∀ T : Q, sub ratR (negQ n141661) zeroQ ≠ ratR.mul T T :=
  nonsq_of P141661 chk_141661 pos_141661 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ em0

theorem tr141661 : TorRel n141661 P141661 td141661 where
  r01a := rfl
  r01b := rfl
  r02a := rfl
  r02b := rfl
  r12a := rfl
  r12b := rfl

theorem n_ne : n141661 ≠ zeroQ :=
  normQ_ne_zero one_pos' (fun h => Nat.noConfusion (Int.ofNat.inj h))

theorem H141661 : Hyp n141661 P141661 td141661 :=
  ⟨chk_141661, pos_141661, tr141661, n_ne, h0n_141661, hn0_141661, hm0_141661⟩

end Tor141661

#print axioms Tor141661.negQ_n
#print axioms Tor141661.e0n
#print axioms Tor141661.e0m
#print axioms Tor141661.en0
#print axioms Tor141661.enm
#print axioms Tor141661.em0
#print axioms Tor141661.emn
#print axioms Tor141661.chk_141661
#print axioms Tor141661.pos_141661
#print axioms Tor141661.tK_ne'
#print axioms Tor141661.h0n_141661
#print axioms Tor141661.hn0_141661
#print axioms Tor141661.hm0_141661
#print axioms Tor141661.tr141661
#print axioms Tor141661.n_ne
#print axioms Tor141661.H141661

/-
  bsd/Tor160701.lean — T39 (goal G289f-4h-5g, first piece): the torsion data StepN.TorData, the relations
  PtClsN2.TorRel and the hypotheses Rank3FinalN.Hyp for E_n, n = 160701, ps = [2, 3, 17, 23, 137] (as bsd/TorGen,
  bsd/TorGen2 for n = 42486), all by rfl.
    td160701, tr160701, h0n_160701, hn0_160701, hm0_160701, H160701
  Lean 4 core plus bsd/TorGen, bsd/Rank3FinalN, bsd/QModelZ.
-/
import bsd.TorGen
import bsd.Rank3FinalN
import bsd.QModelZ

namespace Tor160701
open DetChain LibRing LibRat LibInt QModel QCls B5S SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN QModelZ TorGen

def n160701 : Q := nz 160701
def tK : List Bool := [false, true, true, true, true]
def fK : List Bool := [true, true, true, true, true]
def P160701 : List Nat := [2, 3, 17, 23, 137]

theorem negQ_n : negQ n160701 = normQ (-160701) 1 one_pos' := negQ_nz 160701

theorem e0n : sub ratR zeroQ n160701 = castQ (clsL true P160701 tK * (1 * 1)) := cvalI 0 160701 _ rfl
theorem e0m : sub ratR zeroQ (negQ n160701) = castQ (clsL false P160701 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 0 (-160701) _ rfl
theorem en0 : sub ratR n160701 zeroQ = castQ (clsL false P160701 tK * (1 * 1)) := cvalI 160701 0 _ rfl
theorem enm : sub ratR n160701 (negQ n160701) = castQ (clsL false P160701 fK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 160701 (-160701) _ rfl
theorem em0 : sub ratR (negQ n160701) zeroQ = castQ (clsL true P160701 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-160701) 0 _ rfl
theorem emn : sub ratR (negQ n160701) n160701 = castQ (clsL true P160701 fK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-160701) 160701 _ rfl

/-- **The torsion data of E_160701.** -/
def td160701 : TorData n160701 P160701 where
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

theorem chk_160701 : chkL P160701 = true := rfl
theorem pos_160701 : posL P160701 = true := rfl

theorem tK_ne' (b : List Bool) (h : tK = b) (h' : b = zL P160701) : False :=
  Bool.noConfusion (congrArg (fun l => l.tail.headD false) (h.trans h'))

theorem h0n_160701 : ∀ T : Q, sub ratR zeroQ n160701 ≠ ratR.mul T T :=
  nonsq_of P160701 chk_160701 pos_160701 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ e0n

theorem hn0_160701 : ∀ T : Q, sub ratR n160701 zeroQ ≠ ratR.mul T T :=
  nonsq_of P160701 chk_160701 pos_160701 false tK rfl 1 TransStep2.one_ne (fun _ h => tK_ne' tK rfl h) _ en0

theorem hm0_160701 : ∀ T : Q, sub ratR (negQ n160701) zeroQ ≠ ratR.mul T T :=
  nonsq_of P160701 chk_160701 pos_160701 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ em0

theorem tr160701 : TorRel n160701 P160701 td160701 where
  r01a := rfl
  r01b := rfl
  r02a := rfl
  r02b := rfl
  r12a := rfl
  r12b := rfl

theorem n_ne : n160701 ≠ zeroQ :=
  normQ_ne_zero one_pos' (fun h => Nat.noConfusion (Int.ofNat.inj h))

theorem H160701 : Hyp n160701 P160701 td160701 :=
  ⟨chk_160701, pos_160701, tr160701, n_ne, h0n_160701, hn0_160701, hm0_160701⟩

end Tor160701

#print axioms Tor160701.negQ_n
#print axioms Tor160701.e0n
#print axioms Tor160701.e0m
#print axioms Tor160701.en0
#print axioms Tor160701.enm
#print axioms Tor160701.em0
#print axioms Tor160701.emn
#print axioms Tor160701.chk_160701
#print axioms Tor160701.pos_160701
#print axioms Tor160701.tK_ne'
#print axioms Tor160701.h0n_160701
#print axioms Tor160701.hn0_160701
#print axioms Tor160701.hm0_160701
#print axioms Tor160701.tr160701
#print axioms Tor160701.n_ne
#print axioms Tor160701.H160701

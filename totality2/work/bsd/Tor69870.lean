/-
  bsd/Tor69870.lean — T39 (goal G289f-4h-5g, first piece): the torsion data StepN.TorData, the relations
  PtClsN2.TorRel and the hypotheses Rank3FinalN.Hyp for E_n, n = 69870, ps = [2, 3, 5, 17, 137] (as bsd/TorGen,
  bsd/TorGen2 for n = 42486), all by rfl.
    td69870, tr69870, h0n_69870, hn0_69870, hm0_69870, H69870
  Lean 4 core plus bsd/TorGen, bsd/Rank3FinalN, bsd/QModelZ.
-/
import bsd.TorGen
import bsd.Rank3FinalN
import bsd.QModelZ

namespace Tor69870
open DetChain LibRing LibRat LibInt QModel QCls B5S SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN QModelZ TorGen

def n69870 : Q := nz 69870
def tK : List Bool := [true, true, true, true, true]
def fK : List Bool := [false, true, true, true, true]
def P69870 : List Nat := [2, 3, 5, 17, 137]

theorem negQ_n : negQ n69870 = normQ (-69870) 1 one_pos' := negQ_nz 69870

theorem e0n : sub ratR zeroQ n69870 = castQ (clsL true P69870 tK * (1 * 1)) := cvalI 0 69870 _ rfl
theorem e0m : sub ratR zeroQ (negQ n69870) = castQ (clsL false P69870 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 0 (-69870) _ rfl
theorem en0 : sub ratR n69870 zeroQ = castQ (clsL false P69870 tK * (1 * 1)) := cvalI 69870 0 _ rfl
theorem enm : sub ratR n69870 (negQ n69870) = castQ (clsL false P69870 fK * (2 * 2)) := by
  rw [negQ_n]; exact cvalI 69870 (-69870) _ rfl
theorem em0 : sub ratR (negQ n69870) zeroQ = castQ (clsL true P69870 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-69870) 0 _ rfl
theorem emn : sub ratR (negQ n69870) n69870 = castQ (clsL true P69870 fK * (2 * 2)) := by
  rw [negQ_n]; exact cvalI (-69870) 69870 _ rfl

/-- **The torsion data of E_69870.** -/
def td69870 : TorData n69870 P69870 where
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

theorem chk_69870 : chkL P69870 = true := rfl
theorem pos_69870 : posL P69870 = true := rfl

theorem tK_ne' (b : List Bool) (h : tK = b) (h' : b = zL P69870) : False :=
  Bool.noConfusion (congrArg (fun l => l.headD false) (h.trans h'))

theorem h0n_69870 : ∀ T : Q, sub ratR zeroQ n69870 ≠ ratR.mul T T :=
  nonsq_of P69870 chk_69870 pos_69870 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ e0n

theorem hn0_69870 : ∀ T : Q, sub ratR n69870 zeroQ ≠ ratR.mul T T :=
  nonsq_of P69870 chk_69870 pos_69870 false tK rfl 1 TransStep2.one_ne (fun _ h => tK_ne' tK rfl h) _ en0

theorem hm0_69870 : ∀ T : Q, sub ratR (negQ n69870) zeroQ ≠ ratR.mul T T :=
  nonsq_of P69870 chk_69870 pos_69870 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ em0

theorem tr69870 : TorRel n69870 P69870 td69870 where
  r01a := rfl
  r01b := rfl
  r02a := rfl
  r02b := rfl
  r12a := rfl
  r12b := rfl

theorem n_ne : n69870 ≠ zeroQ :=
  normQ_ne_zero one_pos' (fun h => Nat.noConfusion (Int.ofNat.inj h))

theorem H69870 : Hyp n69870 P69870 td69870 :=
  ⟨chk_69870, pos_69870, tr69870, n_ne, h0n_69870, hn0_69870, hm0_69870⟩

end Tor69870

#print axioms Tor69870.negQ_n
#print axioms Tor69870.e0n
#print axioms Tor69870.e0m
#print axioms Tor69870.en0
#print axioms Tor69870.enm
#print axioms Tor69870.em0
#print axioms Tor69870.emn
#print axioms Tor69870.chk_69870
#print axioms Tor69870.pos_69870
#print axioms Tor69870.tK_ne'
#print axioms Tor69870.h0n_69870
#print axioms Tor69870.hn0_69870
#print axioms Tor69870.hm0_69870
#print axioms Tor69870.tr69870
#print axioms Tor69870.n_ne
#print axioms Tor69870.H69870

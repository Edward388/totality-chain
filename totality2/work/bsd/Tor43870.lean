/-
  bsd/Tor43870.lean — T39 (goal G289f-4h-5g, first piece): the torsion data StepN.TorData, the relations
  PtClsN2.TorRel and the hypotheses Rank3FinalN.Hyp for E_n, n = 43870, ps = [2, 5, 41, 107] (as bsd/TorGen,
  bsd/TorGen2 for n = 42486), all by rfl.
    td43870, tr43870, h0n_43870, hn0_43870, hm0_43870, H43870
  Lean 4 core plus bsd/TorGen, bsd/Rank3FinalN, bsd/QModelZ.
-/
import bsd.TorGen
import bsd.Rank3FinalN
import bsd.QModelZ

namespace Tor43870
open DetChain LibRing LibRat LibInt QModel QCls B5S SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN QModelZ TorGen

def n43870 : Q := nz 43870
def tK : List Bool := [true, true, true, true]
def fK : List Bool := [false, true, true, true]
def P43870 : List Nat := [2, 5, 41, 107]

theorem negQ_n : negQ n43870 = normQ (-43870) 1 one_pos' := negQ_nz 43870

theorem e0n : sub ratR zeroQ n43870 = castQ (clsL true P43870 tK * (1 * 1)) := cvalI 0 43870 _ rfl
theorem e0m : sub ratR zeroQ (negQ n43870) = castQ (clsL false P43870 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 0 (-43870) _ rfl
theorem en0 : sub ratR n43870 zeroQ = castQ (clsL false P43870 tK * (1 * 1)) := cvalI 43870 0 _ rfl
theorem enm : sub ratR n43870 (negQ n43870) = castQ (clsL false P43870 fK * (2 * 2)) := by
  rw [negQ_n]; exact cvalI 43870 (-43870) _ rfl
theorem em0 : sub ratR (negQ n43870) zeroQ = castQ (clsL true P43870 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-43870) 0 _ rfl
theorem emn : sub ratR (negQ n43870) n43870 = castQ (clsL true P43870 fK * (2 * 2)) := by
  rw [negQ_n]; exact cvalI (-43870) 43870 _ rfl

/-- **The torsion data of E_43870.** -/
def td43870 : TorData n43870 P43870 where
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

theorem chk_43870 : chkL P43870 = true := rfl
theorem pos_43870 : posL P43870 = true := rfl

theorem tK_ne' (b : List Bool) (h : tK = b) (h' : b = zL P43870) : False :=
  Bool.noConfusion (congrArg (fun l => l.headD false) (h.trans h'))

theorem h0n_43870 : ∀ T : Q, sub ratR zeroQ n43870 ≠ ratR.mul T T :=
  nonsq_of P43870 chk_43870 pos_43870 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ e0n

theorem hn0_43870 : ∀ T : Q, sub ratR n43870 zeroQ ≠ ratR.mul T T :=
  nonsq_of P43870 chk_43870 pos_43870 false tK rfl 1 TransStep2.one_ne (fun _ h => tK_ne' tK rfl h) _ en0

theorem hm0_43870 : ∀ T : Q, sub ratR (negQ n43870) zeroQ ≠ ratR.mul T T :=
  nonsq_of P43870 chk_43870 pos_43870 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ em0

theorem tr43870 : TorRel n43870 P43870 td43870 where
  r01a := rfl
  r01b := rfl
  r02a := rfl
  r02b := rfl
  r12a := rfl
  r12b := rfl

theorem n_ne : n43870 ≠ zeroQ :=
  normQ_ne_zero one_pos' (fun h => Nat.noConfusion (Int.ofNat.inj h))

theorem H43870 : Hyp n43870 P43870 td43870 :=
  ⟨chk_43870, pos_43870, tr43870, n_ne, h0n_43870, hn0_43870, hm0_43870⟩

end Tor43870

#print axioms Tor43870.negQ_n
#print axioms Tor43870.e0n
#print axioms Tor43870.e0m
#print axioms Tor43870.en0
#print axioms Tor43870.enm
#print axioms Tor43870.em0
#print axioms Tor43870.emn
#print axioms Tor43870.chk_43870
#print axioms Tor43870.pos_43870
#print axioms Tor43870.tK_ne'
#print axioms Tor43870.h0n_43870
#print axioms Tor43870.hn0_43870
#print axioms Tor43870.hm0_43870
#print axioms Tor43870.tr43870
#print axioms Tor43870.n_ne
#print axioms Tor43870.H43870

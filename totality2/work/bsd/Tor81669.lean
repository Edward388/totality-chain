/-
  bsd/Tor81669.lean — T39 (goal G289f-4h-5g, first piece): the torsion data StepN.TorData, the relations
  PtClsN2.TorRel and the hypotheses Rank3FinalN.Hyp for E_n, n = 81669, ps = [2, 3, 7, 3889] (as bsd/TorGen,
  bsd/TorGen2 for n = 42486), all by rfl.
    td81669, tr81669, h0n_81669, hn0_81669, hm0_81669, H81669
  Lean 4 core plus bsd/TorGen, bsd/Rank3FinalN, bsd/QModelZ.
-/
import bsd.TorGen
import bsd.Rank3FinalN
import bsd.QModelZ

namespace Tor81669
open DetChain LibRing LibRat LibInt QModel QCls B5S SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN QModelZ TorGen

def n81669 : Q := nz 81669
def tK : List Bool := [false, true, true, true]
def fK : List Bool := [true, true, true, true]
def P81669 : List Nat := [2, 3, 7, 3889]

theorem negQ_n : negQ n81669 = normQ (-81669) 1 one_pos' := negQ_nz 81669

theorem e0n : sub ratR zeroQ n81669 = castQ (clsL true P81669 tK * (1 * 1)) := cvalI 0 81669 _ rfl
theorem e0m : sub ratR zeroQ (negQ n81669) = castQ (clsL false P81669 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 0 (-81669) _ rfl
theorem en0 : sub ratR n81669 zeroQ = castQ (clsL false P81669 tK * (1 * 1)) := cvalI 81669 0 _ rfl
theorem enm : sub ratR n81669 (negQ n81669) = castQ (clsL false P81669 fK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 81669 (-81669) _ rfl
theorem em0 : sub ratR (negQ n81669) zeroQ = castQ (clsL true P81669 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-81669) 0 _ rfl
theorem emn : sub ratR (negQ n81669) n81669 = castQ (clsL true P81669 fK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-81669) 81669 _ rfl

/-- **The torsion data of E_81669.** -/
def td81669 : TorData n81669 P81669 where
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

theorem chk_81669 : chkL P81669 = true := rfl
theorem pos_81669 : posL P81669 = true := rfl

theorem tK_ne' (b : List Bool) (h : tK = b) (h' : b = zL P81669) : False :=
  Bool.noConfusion (congrArg (fun l => l.tail.headD false) (h.trans h'))

theorem h0n_81669 : ∀ T : Q, sub ratR zeroQ n81669 ≠ ratR.mul T T :=
  nonsq_of P81669 chk_81669 pos_81669 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ e0n

theorem hn0_81669 : ∀ T : Q, sub ratR n81669 zeroQ ≠ ratR.mul T T :=
  nonsq_of P81669 chk_81669 pos_81669 false tK rfl 1 TransStep2.one_ne (fun _ h => tK_ne' tK rfl h) _ en0

theorem hm0_81669 : ∀ T : Q, sub ratR (negQ n81669) zeroQ ≠ ratR.mul T T :=
  nonsq_of P81669 chk_81669 pos_81669 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ em0

theorem tr81669 : TorRel n81669 P81669 td81669 where
  r01a := rfl
  r01b := rfl
  r02a := rfl
  r02b := rfl
  r12a := rfl
  r12b := rfl

theorem n_ne : n81669 ≠ zeroQ :=
  normQ_ne_zero one_pos' (fun h => Nat.noConfusion (Int.ofNat.inj h))

theorem H81669 : Hyp n81669 P81669 td81669 :=
  ⟨chk_81669, pos_81669, tr81669, n_ne, h0n_81669, hn0_81669, hm0_81669⟩

end Tor81669

#print axioms Tor81669.negQ_n
#print axioms Tor81669.e0n
#print axioms Tor81669.e0m
#print axioms Tor81669.en0
#print axioms Tor81669.enm
#print axioms Tor81669.em0
#print axioms Tor81669.emn
#print axioms Tor81669.chk_81669
#print axioms Tor81669.pos_81669
#print axioms Tor81669.tK_ne'
#print axioms Tor81669.h0n_81669
#print axioms Tor81669.hn0_81669
#print axioms Tor81669.hm0_81669
#print axioms Tor81669.tr81669
#print axioms Tor81669.n_ne
#print axioms Tor81669.H81669

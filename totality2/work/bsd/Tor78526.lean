/-
  bsd/Tor78526.lean — T39 (goal G289f-4h-5g, first piece): the torsion data StepN.TorData, the relations
  PtClsN2.TorRel and the hypotheses Rank3FinalN.Hyp for E_n, n = 78526, ps = [2, 7, 71, 79] (as bsd/TorGen,
  bsd/TorGen2 for n = 42486), all by rfl.
    td78526, tr78526, h0n_78526, hn0_78526, hm0_78526, H78526
  Lean 4 core plus bsd/TorGen, bsd/Rank3FinalN, bsd/QModelZ.
-/
import bsd.TorGen
import bsd.Rank3FinalN
import bsd.QModelZ

namespace Tor78526
open DetChain LibRing LibRat LibInt QModel QCls B5S SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN QModelZ TorGen

def n78526 : Q := nz 78526
def tK : List Bool := [true, true, true, true]
def fK : List Bool := [false, true, true, true]
def P78526 : List Nat := [2, 7, 71, 79]

theorem negQ_n : negQ n78526 = normQ (-78526) 1 one_pos' := negQ_nz 78526

theorem e0n : sub ratR zeroQ n78526 = castQ (clsL true P78526 tK * (1 * 1)) := cvalI 0 78526 _ rfl
theorem e0m : sub ratR zeroQ (negQ n78526) = castQ (clsL false P78526 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 0 (-78526) _ rfl
theorem en0 : sub ratR n78526 zeroQ = castQ (clsL false P78526 tK * (1 * 1)) := cvalI 78526 0 _ rfl
theorem enm : sub ratR n78526 (negQ n78526) = castQ (clsL false P78526 fK * (2 * 2)) := by
  rw [negQ_n]; exact cvalI 78526 (-78526) _ rfl
theorem em0 : sub ratR (negQ n78526) zeroQ = castQ (clsL true P78526 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-78526) 0 _ rfl
theorem emn : sub ratR (negQ n78526) n78526 = castQ (clsL true P78526 fK * (2 * 2)) := by
  rw [negQ_n]; exact cvalI (-78526) 78526 _ rfl

/-- **The torsion data of E_78526.** -/
def td78526 : TorData n78526 P78526 where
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

theorem chk_78526 : chkL P78526 = true := rfl
theorem pos_78526 : posL P78526 = true := rfl

theorem tK_ne' (b : List Bool) (h : tK = b) (h' : b = zL P78526) : False :=
  Bool.noConfusion (congrArg (fun l => l.headD false) (h.trans h'))

theorem h0n_78526 : ∀ T : Q, sub ratR zeroQ n78526 ≠ ratR.mul T T :=
  nonsq_of P78526 chk_78526 pos_78526 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ e0n

theorem hn0_78526 : ∀ T : Q, sub ratR n78526 zeroQ ≠ ratR.mul T T :=
  nonsq_of P78526 chk_78526 pos_78526 false tK rfl 1 TransStep2.one_ne (fun _ h => tK_ne' tK rfl h) _ en0

theorem hm0_78526 : ∀ T : Q, sub ratR (negQ n78526) zeroQ ≠ ratR.mul T T :=
  nonsq_of P78526 chk_78526 pos_78526 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ em0

theorem tr78526 : TorRel n78526 P78526 td78526 where
  r01a := rfl
  r01b := rfl
  r02a := rfl
  r02b := rfl
  r12a := rfl
  r12b := rfl

theorem n_ne : n78526 ≠ zeroQ :=
  normQ_ne_zero one_pos' (fun h => Nat.noConfusion (Int.ofNat.inj h))

theorem H78526 : Hyp n78526 P78526 td78526 :=
  ⟨chk_78526, pos_78526, tr78526, n_ne, h0n_78526, hn0_78526, hm0_78526⟩

end Tor78526

#print axioms Tor78526.negQ_n
#print axioms Tor78526.e0n
#print axioms Tor78526.e0m
#print axioms Tor78526.en0
#print axioms Tor78526.enm
#print axioms Tor78526.em0
#print axioms Tor78526.emn
#print axioms Tor78526.chk_78526
#print axioms Tor78526.pos_78526
#print axioms Tor78526.tK_ne'
#print axioms Tor78526.h0n_78526
#print axioms Tor78526.hn0_78526
#print axioms Tor78526.hm0_78526
#print axioms Tor78526.tr78526
#print axioms Tor78526.n_ne
#print axioms Tor78526.H78526

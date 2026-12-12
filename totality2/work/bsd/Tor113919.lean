/-
  bsd/Tor113919.lean — T39 (goal G289f-4h-5g, first piece): the torsion data StepN.TorData, the relations
  PtClsN2.TorRel and the hypotheses Rank3FinalN.Hyp for E_n, n = 113919, ps = [2, 3, 13, 23, 127] (as bsd/TorGen,
  bsd/TorGen2 for n = 42486), all by rfl.
    td113919, tr113919, h0n_113919, hn0_113919, hm0_113919, H113919
  Lean 4 core plus bsd/TorGen, bsd/Rank3FinalN, bsd/QModelZ.
-/
import bsd.TorGen
import bsd.Rank3FinalN
import bsd.QModelZ

namespace Tor113919
open DetChain LibRing LibRat LibInt QModel QCls B5S SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN QModelZ TorGen

def n113919 : Q := nz 113919
def tK : List Bool := [false, true, true, true, true]
def fK : List Bool := [true, true, true, true, true]
def P113919 : List Nat := [2, 3, 13, 23, 127]

theorem negQ_n : negQ n113919 = normQ (-113919) 1 one_pos' := negQ_nz 113919

theorem e0n : sub ratR zeroQ n113919 = castQ (clsL true P113919 tK * (1 * 1)) := cvalI 0 113919 _ rfl
theorem e0m : sub ratR zeroQ (negQ n113919) = castQ (clsL false P113919 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 0 (-113919) _ rfl
theorem en0 : sub ratR n113919 zeroQ = castQ (clsL false P113919 tK * (1 * 1)) := cvalI 113919 0 _ rfl
theorem enm : sub ratR n113919 (negQ n113919) = castQ (clsL false P113919 fK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 113919 (-113919) _ rfl
theorem em0 : sub ratR (negQ n113919) zeroQ = castQ (clsL true P113919 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-113919) 0 _ rfl
theorem emn : sub ratR (negQ n113919) n113919 = castQ (clsL true P113919 fK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-113919) 113919 _ rfl

/-- **The torsion data of E_113919.** -/
def td113919 : TorData n113919 P113919 where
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

theorem chk_113919 : chkL P113919 = true := rfl
theorem pos_113919 : posL P113919 = true := rfl

theorem tK_ne' (b : List Bool) (h : tK = b) (h' : b = zL P113919) : False :=
  Bool.noConfusion (congrArg (fun l => l.tail.headD false) (h.trans h'))

theorem h0n_113919 : ∀ T : Q, sub ratR zeroQ n113919 ≠ ratR.mul T T :=
  nonsq_of P113919 chk_113919 pos_113919 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ e0n

theorem hn0_113919 : ∀ T : Q, sub ratR n113919 zeroQ ≠ ratR.mul T T :=
  nonsq_of P113919 chk_113919 pos_113919 false tK rfl 1 TransStep2.one_ne (fun _ h => tK_ne' tK rfl h) _ en0

theorem hm0_113919 : ∀ T : Q, sub ratR (negQ n113919) zeroQ ≠ ratR.mul T T :=
  nonsq_of P113919 chk_113919 pos_113919 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ em0

theorem tr113919 : TorRel n113919 P113919 td113919 where
  r01a := rfl
  r01b := rfl
  r02a := rfl
  r02b := rfl
  r12a := rfl
  r12b := rfl

theorem n_ne : n113919 ≠ zeroQ :=
  normQ_ne_zero one_pos' (fun h => Nat.noConfusion (Int.ofNat.inj h))

theorem H113919 : Hyp n113919 P113919 td113919 :=
  ⟨chk_113919, pos_113919, tr113919, n_ne, h0n_113919, hn0_113919, hm0_113919⟩

end Tor113919

#print axioms Tor113919.negQ_n
#print axioms Tor113919.e0n
#print axioms Tor113919.e0m
#print axioms Tor113919.en0
#print axioms Tor113919.enm
#print axioms Tor113919.em0
#print axioms Tor113919.emn
#print axioms Tor113919.chk_113919
#print axioms Tor113919.pos_113919
#print axioms Tor113919.tK_ne'
#print axioms Tor113919.h0n_113919
#print axioms Tor113919.hn0_113919
#print axioms Tor113919.hm0_113919
#print axioms Tor113919.tr113919
#print axioms Tor113919.n_ne
#print axioms Tor113919.H113919

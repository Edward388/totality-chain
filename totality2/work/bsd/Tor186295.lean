/-
  bsd/Tor186295.lean — T39 (goal G289f-4h-5g, first piece): the torsion data StepN.TorData, the relations
  PtClsN2.TorRel and the hypotheses Rank3FinalN.Hyp for E_n, n = 186295, ps = [2, 5, 19, 37, 53] (as bsd/TorGen,
  bsd/TorGen2 for n = 42486), all by rfl.
    td186295, tr186295, h0n_186295, hn0_186295, hm0_186295, H186295
  Lean 4 core plus bsd/TorGen, bsd/Rank3FinalN, bsd/QModelZ.
-/
import bsd.TorGen
import bsd.Rank3FinalN
import bsd.QModelZ

namespace Tor186295
open DetChain LibRing LibRat LibInt QModel QCls B5S SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN QModelZ TorGen

def n186295 : Q := nz 186295
def tK : List Bool := [false, true, true, true, true]
def fK : List Bool := [true, true, true, true, true]
def P186295 : List Nat := [2, 5, 19, 37, 53]

theorem negQ_n : negQ n186295 = normQ (-186295) 1 one_pos' := negQ_nz 186295

theorem e0n : sub ratR zeroQ n186295 = castQ (clsL true P186295 tK * (1 * 1)) := cvalI 0 186295 _ rfl
theorem e0m : sub ratR zeroQ (negQ n186295) = castQ (clsL false P186295 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 0 (-186295) _ rfl
theorem en0 : sub ratR n186295 zeroQ = castQ (clsL false P186295 tK * (1 * 1)) := cvalI 186295 0 _ rfl
theorem enm : sub ratR n186295 (negQ n186295) = castQ (clsL false P186295 fK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 186295 (-186295) _ rfl
theorem em0 : sub ratR (negQ n186295) zeroQ = castQ (clsL true P186295 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-186295) 0 _ rfl
theorem emn : sub ratR (negQ n186295) n186295 = castQ (clsL true P186295 fK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-186295) 186295 _ rfl

/-- **The torsion data of E_186295.** -/
def td186295 : TorData n186295 P186295 where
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

theorem chk_186295 : chkL P186295 = true := rfl
theorem pos_186295 : posL P186295 = true := rfl

theorem tK_ne' (b : List Bool) (h : tK = b) (h' : b = zL P186295) : False :=
  Bool.noConfusion (congrArg (fun l => l.tail.headD false) (h.trans h'))

theorem h0n_186295 : ∀ T : Q, sub ratR zeroQ n186295 ≠ ratR.mul T T :=
  nonsq_of P186295 chk_186295 pos_186295 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ e0n

theorem hn0_186295 : ∀ T : Q, sub ratR n186295 zeroQ ≠ ratR.mul T T :=
  nonsq_of P186295 chk_186295 pos_186295 false tK rfl 1 TransStep2.one_ne (fun _ h => tK_ne' tK rfl h) _ en0

theorem hm0_186295 : ∀ T : Q, sub ratR (negQ n186295) zeroQ ≠ ratR.mul T T :=
  nonsq_of P186295 chk_186295 pos_186295 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ em0

theorem tr186295 : TorRel n186295 P186295 td186295 where
  r01a := rfl
  r01b := rfl
  r02a := rfl
  r02b := rfl
  r12a := rfl
  r12b := rfl

theorem n_ne : n186295 ≠ zeroQ :=
  normQ_ne_zero one_pos' (fun h => Nat.noConfusion (Int.ofNat.inj h))

theorem H186295 : Hyp n186295 P186295 td186295 :=
  ⟨chk_186295, pos_186295, tr186295, n_ne, h0n_186295, hn0_186295, hm0_186295⟩

end Tor186295

#print axioms Tor186295.negQ_n
#print axioms Tor186295.e0n
#print axioms Tor186295.e0m
#print axioms Tor186295.en0
#print axioms Tor186295.enm
#print axioms Tor186295.em0
#print axioms Tor186295.emn
#print axioms Tor186295.chk_186295
#print axioms Tor186295.pos_186295
#print axioms Tor186295.tK_ne'
#print axioms Tor186295.h0n_186295
#print axioms Tor186295.hn0_186295
#print axioms Tor186295.hm0_186295
#print axioms Tor186295.tr186295
#print axioms Tor186295.n_ne
#print axioms Tor186295.H186295

/-
  bsd/Tor170430.lean — T39 (goal G289f-4h-5g, first piece): the torsion data StepN.TorData, the relations
  PtClsN2.TorRel and the hypotheses Rank3FinalN.Hyp for E_n, n = 170430, ps = [2, 3, 5, 13, 19, 23] (as bsd/TorGen,
  bsd/TorGen2 for n = 42486), all by rfl.
    td170430, tr170430, h0n_170430, hn0_170430, hm0_170430, H170430
  Lean 4 core plus bsd/TorGen, bsd/Rank3FinalN, bsd/QModelZ.
-/
import bsd.TorGen
import bsd.Rank3FinalN
import bsd.QModelZ

namespace Tor170430
open DetChain LibRing LibRat LibInt QModel QCls B5S SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN QModelZ TorGen

def n170430 : Q := nz 170430
def tK : List Bool := [true, true, true, true, true, true]
def fK : List Bool := [false, true, true, true, true, true]
def P170430 : List Nat := [2, 3, 5, 13, 19, 23]

theorem negQ_n : negQ n170430 = normQ (-170430) 1 one_pos' := negQ_nz 170430

theorem e0n : sub ratR zeroQ n170430 = castQ (clsL true P170430 tK * (1 * 1)) := cvalI 0 170430 _ rfl
theorem e0m : sub ratR zeroQ (negQ n170430) = castQ (clsL false P170430 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 0 (-170430) _ rfl
theorem en0 : sub ratR n170430 zeroQ = castQ (clsL false P170430 tK * (1 * 1)) := cvalI 170430 0 _ rfl
theorem enm : sub ratR n170430 (negQ n170430) = castQ (clsL false P170430 fK * (2 * 2)) := by
  rw [negQ_n]; exact cvalI 170430 (-170430) _ rfl
theorem em0 : sub ratR (negQ n170430) zeroQ = castQ (clsL true P170430 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-170430) 0 _ rfl
theorem emn : sub ratR (negQ n170430) n170430 = castQ (clsL true P170430 fK * (2 * 2)) := by
  rw [negQ_n]; exact cvalI (-170430) 170430 _ rfl

/-- **The torsion data of E_170430.** -/
def td170430 : TorData n170430 P170430 where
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

theorem chk_170430 : chkL P170430 = true := rfl
theorem pos_170430 : posL P170430 = true := rfl

theorem tK_ne' (b : List Bool) (h : tK = b) (h' : b = zL P170430) : False :=
  Bool.noConfusion (congrArg (fun l => l.headD false) (h.trans h'))

theorem h0n_170430 : ∀ T : Q, sub ratR zeroQ n170430 ≠ ratR.mul T T :=
  nonsq_of P170430 chk_170430 pos_170430 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ e0n

theorem hn0_170430 : ∀ T : Q, sub ratR n170430 zeroQ ≠ ratR.mul T T :=
  nonsq_of P170430 chk_170430 pos_170430 false tK rfl 1 TransStep2.one_ne (fun _ h => tK_ne' tK rfl h) _ en0

theorem hm0_170430 : ∀ T : Q, sub ratR (negQ n170430) zeroQ ≠ ratR.mul T T :=
  nonsq_of P170430 chk_170430 pos_170430 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ em0

theorem tr170430 : TorRel n170430 P170430 td170430 where
  r01a := rfl
  r01b := rfl
  r02a := rfl
  r02b := rfl
  r12a := rfl
  r12b := rfl

theorem n_ne : n170430 ≠ zeroQ :=
  normQ_ne_zero one_pos' (fun h => Nat.noConfusion (Int.ofNat.inj h))

theorem H170430 : Hyp n170430 P170430 td170430 :=
  ⟨chk_170430, pos_170430, tr170430, n_ne, h0n_170430, hn0_170430, hm0_170430⟩

end Tor170430

#print axioms Tor170430.negQ_n
#print axioms Tor170430.e0n
#print axioms Tor170430.e0m
#print axioms Tor170430.en0
#print axioms Tor170430.enm
#print axioms Tor170430.em0
#print axioms Tor170430.emn
#print axioms Tor170430.chk_170430
#print axioms Tor170430.pos_170430
#print axioms Tor170430.tK_ne'
#print axioms Tor170430.h0n_170430
#print axioms Tor170430.hn0_170430
#print axioms Tor170430.hm0_170430
#print axioms Tor170430.tr170430
#print axioms Tor170430.n_ne
#print axioms Tor170430.H170430

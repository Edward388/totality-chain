/-
  bsd/Tor170877.lean — T39 (goal G289f-4h-5g, first piece): the torsion data StepN.TorData, the relations
  PtClsN2.TorRel and the hypotheses Rank3FinalN.Hyp for E_n, n = 170877, ps = [2, 3, 7, 79, 103] (as bsd/TorGen,
  bsd/TorGen2 for n = 42486), all by rfl.
    td170877, tr170877, h0n_170877, hn0_170877, hm0_170877, H170877
  Lean 4 core plus bsd/TorGen, bsd/Rank3FinalN, bsd/QModelZ.
-/
import bsd.TorGen
import bsd.Rank3FinalN
import bsd.QModelZ

namespace Tor170877
open DetChain LibRing LibRat LibInt QModel QCls B5S SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN QModelZ TorGen

def n170877 : Q := nz 170877
def tK : List Bool := [false, true, true, true, true]
def fK : List Bool := [true, true, true, true, true]
def P170877 : List Nat := [2, 3, 7, 79, 103]

theorem negQ_n : negQ n170877 = normQ (-170877) 1 one_pos' := negQ_nz 170877

theorem e0n : sub ratR zeroQ n170877 = castQ (clsL true P170877 tK * (1 * 1)) := cvalI 0 170877 _ rfl
theorem e0m : sub ratR zeroQ (negQ n170877) = castQ (clsL false P170877 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 0 (-170877) _ rfl
theorem en0 : sub ratR n170877 zeroQ = castQ (clsL false P170877 tK * (1 * 1)) := cvalI 170877 0 _ rfl
theorem enm : sub ratR n170877 (negQ n170877) = castQ (clsL false P170877 fK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 170877 (-170877) _ rfl
theorem em0 : sub ratR (negQ n170877) zeroQ = castQ (clsL true P170877 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-170877) 0 _ rfl
theorem emn : sub ratR (negQ n170877) n170877 = castQ (clsL true P170877 fK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-170877) 170877 _ rfl

/-- **The torsion data of E_170877.** -/
def td170877 : TorData n170877 P170877 where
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

theorem chk_170877 : chkL P170877 = true := rfl
theorem pos_170877 : posL P170877 = true := rfl

theorem tK_ne' (b : List Bool) (h : tK = b) (h' : b = zL P170877) : False :=
  Bool.noConfusion (congrArg (fun l => l.tail.headD false) (h.trans h'))

theorem h0n_170877 : ∀ T : Q, sub ratR zeroQ n170877 ≠ ratR.mul T T :=
  nonsq_of P170877 chk_170877 pos_170877 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ e0n

theorem hn0_170877 : ∀ T : Q, sub ratR n170877 zeroQ ≠ ratR.mul T T :=
  nonsq_of P170877 chk_170877 pos_170877 false tK rfl 1 TransStep2.one_ne (fun _ h => tK_ne' tK rfl h) _ en0

theorem hm0_170877 : ∀ T : Q, sub ratR (negQ n170877) zeroQ ≠ ratR.mul T T :=
  nonsq_of P170877 chk_170877 pos_170877 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ em0

theorem tr170877 : TorRel n170877 P170877 td170877 where
  r01a := rfl
  r01b := rfl
  r02a := rfl
  r02b := rfl
  r12a := rfl
  r12b := rfl

theorem n_ne : n170877 ≠ zeroQ :=
  normQ_ne_zero one_pos' (fun h => Nat.noConfusion (Int.ofNat.inj h))

theorem H170877 : Hyp n170877 P170877 td170877 :=
  ⟨chk_170877, pos_170877, tr170877, n_ne, h0n_170877, hn0_170877, hm0_170877⟩

end Tor170877

#print axioms Tor170877.negQ_n
#print axioms Tor170877.e0n
#print axioms Tor170877.e0m
#print axioms Tor170877.en0
#print axioms Tor170877.enm
#print axioms Tor170877.em0
#print axioms Tor170877.emn
#print axioms Tor170877.chk_170877
#print axioms Tor170877.pos_170877
#print axioms Tor170877.tK_ne'
#print axioms Tor170877.h0n_170877
#print axioms Tor170877.hn0_170877
#print axioms Tor170877.hm0_170877
#print axioms Tor170877.tr170877
#print axioms Tor170877.n_ne
#print axioms Tor170877.H170877

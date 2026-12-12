/-
  bsd/Tor20366.lean — T39 (goal G289f-4h-5g, first piece): the torsion data StepN.TorData, the relations
  PtClsN2.TorRel and the hypotheses Rank3FinalN.Hyp for E_n, n = 20366, ps = [2, 17, 599] (as bsd/TorGen,
  bsd/TorGen2 for n = 42486), all by rfl.
    td20366, tr20366, h0n_20366, hn0_20366, hm0_20366, H20366
  Lean 4 core plus bsd/TorGen, bsd/Rank3FinalN, bsd/QModelZ.
-/
import bsd.TorGen
import bsd.Rank3FinalN
import bsd.QModelZ

namespace Tor20366
open DetChain LibRing LibRat LibInt QModel QCls B5S SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN QModelZ TorGen

def n20366 : Q := nz 20366
def tK : List Bool := [true, true, true]
def fK : List Bool := [false, true, true]
def P20366 : List Nat := [2, 17, 599]

theorem negQ_n : negQ n20366 = normQ (-20366) 1 one_pos' := negQ_nz 20366

theorem e0n : sub ratR zeroQ n20366 = castQ (clsL true P20366 tK * (1 * 1)) := cvalI 0 20366 _ rfl
theorem e0m : sub ratR zeroQ (negQ n20366) = castQ (clsL false P20366 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 0 (-20366) _ rfl
theorem en0 : sub ratR n20366 zeroQ = castQ (clsL false P20366 tK * (1 * 1)) := cvalI 20366 0 _ rfl
theorem enm : sub ratR n20366 (negQ n20366) = castQ (clsL false P20366 fK * (2 * 2)) := by
  rw [negQ_n]; exact cvalI 20366 (-20366) _ rfl
theorem em0 : sub ratR (negQ n20366) zeroQ = castQ (clsL true P20366 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-20366) 0 _ rfl
theorem emn : sub ratR (negQ n20366) n20366 = castQ (clsL true P20366 fK * (2 * 2)) := by
  rw [negQ_n]; exact cvalI (-20366) 20366 _ rfl

/-- **The torsion data of E_20366.** -/
def td20366 : TorData n20366 P20366 where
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

theorem chk_20366 : chkL P20366 = true := rfl
theorem pos_20366 : posL P20366 = true := rfl

theorem tK_ne' (b : List Bool) (h : tK = b) (h' : b = zL P20366) : False :=
  Bool.noConfusion (congrArg (fun l => l.headD false) (h.trans h'))

theorem h0n_20366 : ∀ T : Q, sub ratR zeroQ n20366 ≠ ratR.mul T T :=
  nonsq_of P20366 chk_20366 pos_20366 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ e0n

theorem hn0_20366 : ∀ T : Q, sub ratR n20366 zeroQ ≠ ratR.mul T T :=
  nonsq_of P20366 chk_20366 pos_20366 false tK rfl 1 TransStep2.one_ne (fun _ h => tK_ne' tK rfl h) _ en0

theorem hm0_20366 : ∀ T : Q, sub ratR (negQ n20366) zeroQ ≠ ratR.mul T T :=
  nonsq_of P20366 chk_20366 pos_20366 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ em0

theorem tr20366 : TorRel n20366 P20366 td20366 where
  r01a := rfl
  r01b := rfl
  r02a := rfl
  r02b := rfl
  r12a := rfl
  r12b := rfl

theorem n_ne : n20366 ≠ zeroQ :=
  normQ_ne_zero one_pos' (fun h => Nat.noConfusion (Int.ofNat.inj h))

theorem H20366 : Hyp n20366 P20366 td20366 :=
  ⟨chk_20366, pos_20366, tr20366, n_ne, h0n_20366, hn0_20366, hm0_20366⟩

end Tor20366

#print axioms Tor20366.negQ_n
#print axioms Tor20366.e0n
#print axioms Tor20366.e0m
#print axioms Tor20366.en0
#print axioms Tor20366.enm
#print axioms Tor20366.em0
#print axioms Tor20366.emn
#print axioms Tor20366.chk_20366
#print axioms Tor20366.pos_20366
#print axioms Tor20366.tK_ne'
#print axioms Tor20366.h0n_20366
#print axioms Tor20366.hn0_20366
#print axioms Tor20366.hm0_20366
#print axioms Tor20366.tr20366
#print axioms Tor20366.n_ne
#print axioms Tor20366.H20366

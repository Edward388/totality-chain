/-
  bsd/Tor76479.lean — T39 (goal G289f-4h-5g, first piece): the torsion data StepN.TorData, the relations
  PtClsN2.TorRel and the hypotheses Rank3FinalN.Hyp for E_n, n = 76479, ps = [2, 3, 13, 37, 53] (as bsd/TorGen,
  bsd/TorGen2 for n = 42486), all by rfl.
    td76479, tr76479, h0n_76479, hn0_76479, hm0_76479, H76479
  Lean 4 core plus bsd/TorGen, bsd/Rank3FinalN, bsd/QModelZ.
-/
import bsd.TorGen
import bsd.Rank3FinalN
import bsd.QModelZ

namespace Tor76479
open DetChain LibRing LibRat LibInt QModel QCls B5S SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN QModelZ TorGen

def n76479 : Q := nz 76479
def tK : List Bool := [false, true, true, true, true]
def fK : List Bool := [true, true, true, true, true]
def P76479 : List Nat := [2, 3, 13, 37, 53]

theorem negQ_n : negQ n76479 = normQ (-76479) 1 one_pos' := negQ_nz 76479

theorem e0n : sub ratR zeroQ n76479 = castQ (clsL true P76479 tK * (1 * 1)) := cvalI 0 76479 _ rfl
theorem e0m : sub ratR zeroQ (negQ n76479) = castQ (clsL false P76479 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 0 (-76479) _ rfl
theorem en0 : sub ratR n76479 zeroQ = castQ (clsL false P76479 tK * (1 * 1)) := cvalI 76479 0 _ rfl
theorem enm : sub ratR n76479 (negQ n76479) = castQ (clsL false P76479 fK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 76479 (-76479) _ rfl
theorem em0 : sub ratR (negQ n76479) zeroQ = castQ (clsL true P76479 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-76479) 0 _ rfl
theorem emn : sub ratR (negQ n76479) n76479 = castQ (clsL true P76479 fK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-76479) 76479 _ rfl

/-- **The torsion data of E_76479.** -/
def td76479 : TorData n76479 P76479 where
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

theorem chk_76479 : chkL P76479 = true := rfl
theorem pos_76479 : posL P76479 = true := rfl

theorem tK_ne' (b : List Bool) (h : tK = b) (h' : b = zL P76479) : False :=
  Bool.noConfusion (congrArg (fun l => l.tail.headD false) (h.trans h'))

theorem h0n_76479 : ∀ T : Q, sub ratR zeroQ n76479 ≠ ratR.mul T T :=
  nonsq_of P76479 chk_76479 pos_76479 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ e0n

theorem hn0_76479 : ∀ T : Q, sub ratR n76479 zeroQ ≠ ratR.mul T T :=
  nonsq_of P76479 chk_76479 pos_76479 false tK rfl 1 TransStep2.one_ne (fun _ h => tK_ne' tK rfl h) _ en0

theorem hm0_76479 : ∀ T : Q, sub ratR (negQ n76479) zeroQ ≠ ratR.mul T T :=
  nonsq_of P76479 chk_76479 pos_76479 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ em0

theorem tr76479 : TorRel n76479 P76479 td76479 where
  r01a := rfl
  r01b := rfl
  r02a := rfl
  r02b := rfl
  r12a := rfl
  r12b := rfl

theorem n_ne : n76479 ≠ zeroQ :=
  normQ_ne_zero one_pos' (fun h => Nat.noConfusion (Int.ofNat.inj h))

theorem H76479 : Hyp n76479 P76479 td76479 :=
  ⟨chk_76479, pos_76479, tr76479, n_ne, h0n_76479, hn0_76479, hm0_76479⟩

end Tor76479

#print axioms Tor76479.negQ_n
#print axioms Tor76479.e0n
#print axioms Tor76479.e0m
#print axioms Tor76479.en0
#print axioms Tor76479.enm
#print axioms Tor76479.em0
#print axioms Tor76479.emn
#print axioms Tor76479.chk_76479
#print axioms Tor76479.pos_76479
#print axioms Tor76479.tK_ne'
#print axioms Tor76479.h0n_76479
#print axioms Tor76479.hn0_76479
#print axioms Tor76479.hm0_76479
#print axioms Tor76479.tr76479
#print axioms Tor76479.n_ne
#print axioms Tor76479.H76479

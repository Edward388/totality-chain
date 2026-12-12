/-
  bsd/Tor76245.lean — T39 (goal G289f-4h-5g, first piece): the torsion data StepN.TorData, the relations
  PtClsN2.TorRel and the hypotheses Rank3FinalN.Hyp for E_n, n = 76245, ps = [2, 3, 5, 13, 17, 23] (as bsd/TorGen,
  bsd/TorGen2 for n = 42486), all by rfl.
    td76245, tr76245, h0n_76245, hn0_76245, hm0_76245, H76245
  Lean 4 core plus bsd/TorGen, bsd/Rank3FinalN, bsd/QModelZ.
-/
import bsd.TorGen
import bsd.Rank3FinalN
import bsd.QModelZ

namespace Tor76245
open DetChain LibRing LibRat LibInt QModel QCls B5S SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN QModelZ TorGen

def n76245 : Q := nz 76245
def tK : List Bool := [false, true, true, true, true, true]
def fK : List Bool := [true, true, true, true, true, true]
def P76245 : List Nat := [2, 3, 5, 13, 17, 23]

theorem negQ_n : negQ n76245 = normQ (-76245) 1 one_pos' := negQ_nz 76245

theorem e0n : sub ratR zeroQ n76245 = castQ (clsL true P76245 tK * (1 * 1)) := cvalI 0 76245 _ rfl
theorem e0m : sub ratR zeroQ (negQ n76245) = castQ (clsL false P76245 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 0 (-76245) _ rfl
theorem en0 : sub ratR n76245 zeroQ = castQ (clsL false P76245 tK * (1 * 1)) := cvalI 76245 0 _ rfl
theorem enm : sub ratR n76245 (negQ n76245) = castQ (clsL false P76245 fK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 76245 (-76245) _ rfl
theorem em0 : sub ratR (negQ n76245) zeroQ = castQ (clsL true P76245 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-76245) 0 _ rfl
theorem emn : sub ratR (negQ n76245) n76245 = castQ (clsL true P76245 fK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-76245) 76245 _ rfl

/-- **The torsion data of E_76245.** -/
def td76245 : TorData n76245 P76245 where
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

theorem chk_76245 : chkL P76245 = true := rfl
theorem pos_76245 : posL P76245 = true := rfl

theorem tK_ne' (b : List Bool) (h : tK = b) (h' : b = zL P76245) : False :=
  Bool.noConfusion (congrArg (fun l => l.tail.headD false) (h.trans h'))

theorem h0n_76245 : ∀ T : Q, sub ratR zeroQ n76245 ≠ ratR.mul T T :=
  nonsq_of P76245 chk_76245 pos_76245 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ e0n

theorem hn0_76245 : ∀ T : Q, sub ratR n76245 zeroQ ≠ ratR.mul T T :=
  nonsq_of P76245 chk_76245 pos_76245 false tK rfl 1 TransStep2.one_ne (fun _ h => tK_ne' tK rfl h) _ en0

theorem hm0_76245 : ∀ T : Q, sub ratR (negQ n76245) zeroQ ≠ ratR.mul T T :=
  nonsq_of P76245 chk_76245 pos_76245 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ em0

theorem tr76245 : TorRel n76245 P76245 td76245 where
  r01a := rfl
  r01b := rfl
  r02a := rfl
  r02b := rfl
  r12a := rfl
  r12b := rfl

theorem n_ne : n76245 ≠ zeroQ :=
  normQ_ne_zero one_pos' (fun h => Nat.noConfusion (Int.ofNat.inj h))

theorem H76245 : Hyp n76245 P76245 td76245 :=
  ⟨chk_76245, pos_76245, tr76245, n_ne, h0n_76245, hn0_76245, hm0_76245⟩

end Tor76245

#print axioms Tor76245.negQ_n
#print axioms Tor76245.e0n
#print axioms Tor76245.e0m
#print axioms Tor76245.en0
#print axioms Tor76245.enm
#print axioms Tor76245.em0
#print axioms Tor76245.emn
#print axioms Tor76245.chk_76245
#print axioms Tor76245.pos_76245
#print axioms Tor76245.tK_ne'
#print axioms Tor76245.h0n_76245
#print axioms Tor76245.hn0_76245
#print axioms Tor76245.hm0_76245
#print axioms Tor76245.tr76245
#print axioms Tor76245.n_ne
#print axioms Tor76245.H76245

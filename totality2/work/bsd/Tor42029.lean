/-
  bsd/Tor42029.lean — T39 (goal G289f-4h-5g, first piece): the torsion data StepN.TorData, the relations
  PtClsN2.TorRel and the hypotheses Rank3FinalN.Hyp for E_n, n = 42029, ps = [2, 13, 53, 61] (as bsd/TorGen,
  bsd/TorGen2 for n = 42486), all by rfl.
    td42029, tr42029, h0n_42029, hn0_42029, hm0_42029, H42029
  Lean 4 core plus bsd/TorGen, bsd/Rank3FinalN, bsd/QModelZ.
-/
import bsd.TorGen
import bsd.Rank3FinalN
import bsd.QModelZ

namespace Tor42029
open DetChain LibRing LibRat LibInt QModel QCls B5S SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN QModelZ TorGen

def n42029 : Q := nz 42029
def tK : List Bool := [false, true, true, true]
def fK : List Bool := [true, true, true, true]
def P42029 : List Nat := [2, 13, 53, 61]

theorem negQ_n : negQ n42029 = normQ (-42029) 1 one_pos' := negQ_nz 42029

theorem e0n : sub ratR zeroQ n42029 = castQ (clsL true P42029 tK * (1 * 1)) := cvalI 0 42029 _ rfl
theorem e0m : sub ratR zeroQ (negQ n42029) = castQ (clsL false P42029 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 0 (-42029) _ rfl
theorem en0 : sub ratR n42029 zeroQ = castQ (clsL false P42029 tK * (1 * 1)) := cvalI 42029 0 _ rfl
theorem enm : sub ratR n42029 (negQ n42029) = castQ (clsL false P42029 fK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 42029 (-42029) _ rfl
theorem em0 : sub ratR (negQ n42029) zeroQ = castQ (clsL true P42029 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-42029) 0 _ rfl
theorem emn : sub ratR (negQ n42029) n42029 = castQ (clsL true P42029 fK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-42029) 42029 _ rfl

/-- **The torsion data of E_42029.** -/
def td42029 : TorData n42029 P42029 where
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

theorem chk_42029 : chkL P42029 = true := rfl
theorem pos_42029 : posL P42029 = true := rfl

theorem tK_ne' (b : List Bool) (h : tK = b) (h' : b = zL P42029) : False :=
  Bool.noConfusion (congrArg (fun l => l.tail.headD false) (h.trans h'))

theorem h0n_42029 : ∀ T : Q, sub ratR zeroQ n42029 ≠ ratR.mul T T :=
  nonsq_of P42029 chk_42029 pos_42029 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ e0n

theorem hn0_42029 : ∀ T : Q, sub ratR n42029 zeroQ ≠ ratR.mul T T :=
  nonsq_of P42029 chk_42029 pos_42029 false tK rfl 1 TransStep2.one_ne (fun _ h => tK_ne' tK rfl h) _ en0

theorem hm0_42029 : ∀ T : Q, sub ratR (negQ n42029) zeroQ ≠ ratR.mul T T :=
  nonsq_of P42029 chk_42029 pos_42029 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ em0

theorem tr42029 : TorRel n42029 P42029 td42029 where
  r01a := rfl
  r01b := rfl
  r02a := rfl
  r02b := rfl
  r12a := rfl
  r12b := rfl

theorem n_ne : n42029 ≠ zeroQ :=
  normQ_ne_zero one_pos' (fun h => Nat.noConfusion (Int.ofNat.inj h))

theorem H42029 : Hyp n42029 P42029 td42029 :=
  ⟨chk_42029, pos_42029, tr42029, n_ne, h0n_42029, hn0_42029, hm0_42029⟩

end Tor42029

#print axioms Tor42029.negQ_n
#print axioms Tor42029.e0n
#print axioms Tor42029.e0m
#print axioms Tor42029.en0
#print axioms Tor42029.enm
#print axioms Tor42029.em0
#print axioms Tor42029.emn
#print axioms Tor42029.chk_42029
#print axioms Tor42029.pos_42029
#print axioms Tor42029.tK_ne'
#print axioms Tor42029.h0n_42029
#print axioms Tor42029.hn0_42029
#print axioms Tor42029.hm0_42029
#print axioms Tor42029.tr42029
#print axioms Tor42029.n_ne
#print axioms Tor42029.H42029

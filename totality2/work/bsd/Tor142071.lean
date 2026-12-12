/-
  bsd/Tor142071.lean — T39 (goal G289f-4h-5g, first piece): the torsion data StepN.TorData, the relations
  PtClsN2.TorRel and the hypotheses Rank3FinalN.Hyp for E_n, n = 142071, ps = [2, 3, 23, 29, 71] (as bsd/TorGen,
  bsd/TorGen2 for n = 42486), all by rfl.
    td142071, tr142071, h0n_142071, hn0_142071, hm0_142071, H142071
  Lean 4 core plus bsd/TorGen, bsd/Rank3FinalN, bsd/QModelZ.
-/
import bsd.TorGen
import bsd.Rank3FinalN
import bsd.QModelZ

namespace Tor142071
open DetChain LibRing LibRat LibInt QModel QCls B5S SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN QModelZ TorGen

def n142071 : Q := nz 142071
def tK : List Bool := [false, true, true, true, true]
def fK : List Bool := [true, true, true, true, true]
def P142071 : List Nat := [2, 3, 23, 29, 71]

theorem negQ_n : negQ n142071 = normQ (-142071) 1 one_pos' := negQ_nz 142071

theorem e0n : sub ratR zeroQ n142071 = castQ (clsL true P142071 tK * (1 * 1)) := cvalI 0 142071 _ rfl
theorem e0m : sub ratR zeroQ (negQ n142071) = castQ (clsL false P142071 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 0 (-142071) _ rfl
theorem en0 : sub ratR n142071 zeroQ = castQ (clsL false P142071 tK * (1 * 1)) := cvalI 142071 0 _ rfl
theorem enm : sub ratR n142071 (negQ n142071) = castQ (clsL false P142071 fK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 142071 (-142071) _ rfl
theorem em0 : sub ratR (negQ n142071) zeroQ = castQ (clsL true P142071 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-142071) 0 _ rfl
theorem emn : sub ratR (negQ n142071) n142071 = castQ (clsL true P142071 fK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-142071) 142071 _ rfl

/-- **The torsion data of E_142071.** -/
def td142071 : TorData n142071 P142071 where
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

theorem chk_142071 : chkL P142071 = true := rfl
theorem pos_142071 : posL P142071 = true := rfl

theorem tK_ne' (b : List Bool) (h : tK = b) (h' : b = zL P142071) : False :=
  Bool.noConfusion (congrArg (fun l => l.tail.headD false) (h.trans h'))

theorem h0n_142071 : ∀ T : Q, sub ratR zeroQ n142071 ≠ ratR.mul T T :=
  nonsq_of P142071 chk_142071 pos_142071 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ e0n

theorem hn0_142071 : ∀ T : Q, sub ratR n142071 zeroQ ≠ ratR.mul T T :=
  nonsq_of P142071 chk_142071 pos_142071 false tK rfl 1 TransStep2.one_ne (fun _ h => tK_ne' tK rfl h) _ en0

theorem hm0_142071 : ∀ T : Q, sub ratR (negQ n142071) zeroQ ≠ ratR.mul T T :=
  nonsq_of P142071 chk_142071 pos_142071 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ em0

theorem tr142071 : TorRel n142071 P142071 td142071 where
  r01a := rfl
  r01b := rfl
  r02a := rfl
  r02b := rfl
  r12a := rfl
  r12b := rfl

theorem n_ne : n142071 ≠ zeroQ :=
  normQ_ne_zero one_pos' (fun h => Nat.noConfusion (Int.ofNat.inj h))

theorem H142071 : Hyp n142071 P142071 td142071 :=
  ⟨chk_142071, pos_142071, tr142071, n_ne, h0n_142071, hn0_142071, hm0_142071⟩

end Tor142071

#print axioms Tor142071.negQ_n
#print axioms Tor142071.e0n
#print axioms Tor142071.e0m
#print axioms Tor142071.en0
#print axioms Tor142071.enm
#print axioms Tor142071.em0
#print axioms Tor142071.emn
#print axioms Tor142071.chk_142071
#print axioms Tor142071.pos_142071
#print axioms Tor142071.tK_ne'
#print axioms Tor142071.h0n_142071
#print axioms Tor142071.hn0_142071
#print axioms Tor142071.hm0_142071
#print axioms Tor142071.tr142071
#print axioms Tor142071.n_ne
#print axioms Tor142071.H142071

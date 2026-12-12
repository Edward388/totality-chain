/-
  bsd/Tor84134.lean — T39 (goal G289f-4h-5g, first piece): the torsion data StepN.TorData, the relations
  PtClsN2.TorRel and the hypotheses Rank3FinalN.Hyp for E_n, n = 84134, ps = [2, 23, 31, 59] (as bsd/TorGen,
  bsd/TorGen2 for n = 42486), all by rfl.
    td84134, tr84134, h0n_84134, hn0_84134, hm0_84134, H84134
  Lean 4 core plus bsd/TorGen, bsd/Rank3FinalN, bsd/QModelZ.
-/
import bsd.TorGen
import bsd.Rank3FinalN
import bsd.QModelZ

namespace Tor84134
open DetChain LibRing LibRat LibInt QModel QCls B5S SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN QModelZ TorGen

def n84134 : Q := nz 84134
def tK : List Bool := [true, true, true, true]
def fK : List Bool := [false, true, true, true]
def P84134 : List Nat := [2, 23, 31, 59]

theorem negQ_n : negQ n84134 = normQ (-84134) 1 one_pos' := negQ_nz 84134

theorem e0n : sub ratR zeroQ n84134 = castQ (clsL true P84134 tK * (1 * 1)) := cvalI 0 84134 _ rfl
theorem e0m : sub ratR zeroQ (negQ n84134) = castQ (clsL false P84134 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 0 (-84134) _ rfl
theorem en0 : sub ratR n84134 zeroQ = castQ (clsL false P84134 tK * (1 * 1)) := cvalI 84134 0 _ rfl
theorem enm : sub ratR n84134 (negQ n84134) = castQ (clsL false P84134 fK * (2 * 2)) := by
  rw [negQ_n]; exact cvalI 84134 (-84134) _ rfl
theorem em0 : sub ratR (negQ n84134) zeroQ = castQ (clsL true P84134 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-84134) 0 _ rfl
theorem emn : sub ratR (negQ n84134) n84134 = castQ (clsL true P84134 fK * (2 * 2)) := by
  rw [negQ_n]; exact cvalI (-84134) 84134 _ rfl

/-- **The torsion data of E_84134.** -/
def td84134 : TorData n84134 P84134 where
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

theorem chk_84134 : chkL P84134 = true := rfl
theorem pos_84134 : posL P84134 = true := rfl

theorem tK_ne' (b : List Bool) (h : tK = b) (h' : b = zL P84134) : False :=
  Bool.noConfusion (congrArg (fun l => l.headD false) (h.trans h'))

theorem h0n_84134 : ∀ T : Q, sub ratR zeroQ n84134 ≠ ratR.mul T T :=
  nonsq_of P84134 chk_84134 pos_84134 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ e0n

theorem hn0_84134 : ∀ T : Q, sub ratR n84134 zeroQ ≠ ratR.mul T T :=
  nonsq_of P84134 chk_84134 pos_84134 false tK rfl 1 TransStep2.one_ne (fun _ h => tK_ne' tK rfl h) _ en0

theorem hm0_84134 : ∀ T : Q, sub ratR (negQ n84134) zeroQ ≠ ratR.mul T T :=
  nonsq_of P84134 chk_84134 pos_84134 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ em0

theorem tr84134 : TorRel n84134 P84134 td84134 where
  r01a := rfl
  r01b := rfl
  r02a := rfl
  r02b := rfl
  r12a := rfl
  r12b := rfl

theorem n_ne : n84134 ≠ zeroQ :=
  normQ_ne_zero one_pos' (fun h => Nat.noConfusion (Int.ofNat.inj h))

theorem H84134 : Hyp n84134 P84134 td84134 :=
  ⟨chk_84134, pos_84134, tr84134, n_ne, h0n_84134, hn0_84134, hm0_84134⟩

end Tor84134

#print axioms Tor84134.negQ_n
#print axioms Tor84134.e0n
#print axioms Tor84134.e0m
#print axioms Tor84134.en0
#print axioms Tor84134.enm
#print axioms Tor84134.em0
#print axioms Tor84134.emn
#print axioms Tor84134.chk_84134
#print axioms Tor84134.pos_84134
#print axioms Tor84134.tK_ne'
#print axioms Tor84134.h0n_84134
#print axioms Tor84134.hn0_84134
#print axioms Tor84134.hm0_84134
#print axioms Tor84134.tr84134
#print axioms Tor84134.n_ne
#print axioms Tor84134.H84134

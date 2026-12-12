/-
  bsd/Tor56630.lean — T39 (goal G289f-4h-5g, first piece): the torsion data StepN.TorData, the relations
  PtClsN2.TorRel and the hypotheses Rank3FinalN.Hyp for E_n, n = 56630, ps = [2, 5, 7, 809] (as bsd/TorGen,
  bsd/TorGen2 for n = 42486), all by rfl.
    td56630, tr56630, h0n_56630, hn0_56630, hm0_56630, H56630
  Lean 4 core plus bsd/TorGen, bsd/Rank3FinalN, bsd/QModelZ.
-/
import bsd.TorGen
import bsd.Rank3FinalN
import bsd.QModelZ

namespace Tor56630
open DetChain LibRing LibRat LibInt QModel QCls B5S SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN QModelZ TorGen

def n56630 : Q := nz 56630
def tK : List Bool := [true, true, true, true]
def fK : List Bool := [false, true, true, true]
def P56630 : List Nat := [2, 5, 7, 809]

theorem negQ_n : negQ n56630 = normQ (-56630) 1 one_pos' := negQ_nz 56630

theorem e0n : sub ratR zeroQ n56630 = castQ (clsL true P56630 tK * (1 * 1)) := cvalI 0 56630 _ rfl
theorem e0m : sub ratR zeroQ (negQ n56630) = castQ (clsL false P56630 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 0 (-56630) _ rfl
theorem en0 : sub ratR n56630 zeroQ = castQ (clsL false P56630 tK * (1 * 1)) := cvalI 56630 0 _ rfl
theorem enm : sub ratR n56630 (negQ n56630) = castQ (clsL false P56630 fK * (2 * 2)) := by
  rw [negQ_n]; exact cvalI 56630 (-56630) _ rfl
theorem em0 : sub ratR (negQ n56630) zeroQ = castQ (clsL true P56630 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-56630) 0 _ rfl
theorem emn : sub ratR (negQ n56630) n56630 = castQ (clsL true P56630 fK * (2 * 2)) := by
  rw [negQ_n]; exact cvalI (-56630) 56630 _ rfl

/-- **The torsion data of E_56630.** -/
def td56630 : TorData n56630 P56630 where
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

theorem chk_56630 : chkL P56630 = true := rfl
theorem pos_56630 : posL P56630 = true := rfl

theorem tK_ne' (b : List Bool) (h : tK = b) (h' : b = zL P56630) : False :=
  Bool.noConfusion (congrArg (fun l => l.headD false) (h.trans h'))

theorem h0n_56630 : ∀ T : Q, sub ratR zeroQ n56630 ≠ ratR.mul T T :=
  nonsq_of P56630 chk_56630 pos_56630 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ e0n

theorem hn0_56630 : ∀ T : Q, sub ratR n56630 zeroQ ≠ ratR.mul T T :=
  nonsq_of P56630 chk_56630 pos_56630 false tK rfl 1 TransStep2.one_ne (fun _ h => tK_ne' tK rfl h) _ en0

theorem hm0_56630 : ∀ T : Q, sub ratR (negQ n56630) zeroQ ≠ ratR.mul T T :=
  nonsq_of P56630 chk_56630 pos_56630 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ em0

theorem tr56630 : TorRel n56630 P56630 td56630 where
  r01a := rfl
  r01b := rfl
  r02a := rfl
  r02b := rfl
  r12a := rfl
  r12b := rfl

theorem n_ne : n56630 ≠ zeroQ :=
  normQ_ne_zero one_pos' (fun h => Nat.noConfusion (Int.ofNat.inj h))

theorem H56630 : Hyp n56630 P56630 td56630 :=
  ⟨chk_56630, pos_56630, tr56630, n_ne, h0n_56630, hn0_56630, hm0_56630⟩

end Tor56630

#print axioms Tor56630.negQ_n
#print axioms Tor56630.e0n
#print axioms Tor56630.e0m
#print axioms Tor56630.en0
#print axioms Tor56630.enm
#print axioms Tor56630.em0
#print axioms Tor56630.emn
#print axioms Tor56630.chk_56630
#print axioms Tor56630.pos_56630
#print axioms Tor56630.tK_ne'
#print axioms Tor56630.h0n_56630
#print axioms Tor56630.hn0_56630
#print axioms Tor56630.hm0_56630
#print axioms Tor56630.tr56630
#print axioms Tor56630.n_ne
#print axioms Tor56630.H56630

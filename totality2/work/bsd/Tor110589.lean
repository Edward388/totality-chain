/-
  bsd/Tor110589.lean — T39 (goal G289f-4h-5g, first piece): the torsion data StepN.TorData, the relations
  PtClsN2.TorRel and the hypotheses Rank3FinalN.Hyp for E_n, n = 110589, ps = [2, 3, 191, 193] (as bsd/TorGen,
  bsd/TorGen2 for n = 42486), all by rfl.
    td110589, tr110589, h0n_110589, hn0_110589, hm0_110589, H110589
  Lean 4 core plus bsd/TorGen, bsd/Rank3FinalN, bsd/QModelZ.
-/
import bsd.TorGen
import bsd.Rank3FinalN
import bsd.QModelZ

namespace Tor110589
open DetChain LibRing LibRat LibInt QModel QCls B5S SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN QModelZ TorGen

def n110589 : Q := nz 110589
def tK : List Bool := [false, true, true, true]
def fK : List Bool := [true, true, true, true]
def P110589 : List Nat := [2, 3, 191, 193]

theorem negQ_n : negQ n110589 = normQ (-110589) 1 one_pos' := negQ_nz 110589

theorem e0n : sub ratR zeroQ n110589 = castQ (clsL true P110589 tK * (1 * 1)) := cvalI 0 110589 _ rfl
theorem e0m : sub ratR zeroQ (negQ n110589) = castQ (clsL false P110589 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 0 (-110589) _ rfl
theorem en0 : sub ratR n110589 zeroQ = castQ (clsL false P110589 tK * (1 * 1)) := cvalI 110589 0 _ rfl
theorem enm : sub ratR n110589 (negQ n110589) = castQ (clsL false P110589 fK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 110589 (-110589) _ rfl
theorem em0 : sub ratR (negQ n110589) zeroQ = castQ (clsL true P110589 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-110589) 0 _ rfl
theorem emn : sub ratR (negQ n110589) n110589 = castQ (clsL true P110589 fK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-110589) 110589 _ rfl

/-- **The torsion data of E_110589.** -/
def td110589 : TorData n110589 P110589 where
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

theorem chk_110589 : chkL P110589 = true := rfl
theorem pos_110589 : posL P110589 = true := rfl

theorem tK_ne' (b : List Bool) (h : tK = b) (h' : b = zL P110589) : False :=
  Bool.noConfusion (congrArg (fun l => l.tail.headD false) (h.trans h'))

theorem h0n_110589 : ∀ T : Q, sub ratR zeroQ n110589 ≠ ratR.mul T T :=
  nonsq_of P110589 chk_110589 pos_110589 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ e0n

theorem hn0_110589 : ∀ T : Q, sub ratR n110589 zeroQ ≠ ratR.mul T T :=
  nonsq_of P110589 chk_110589 pos_110589 false tK rfl 1 TransStep2.one_ne (fun _ h => tK_ne' tK rfl h) _ en0

theorem hm0_110589 : ∀ T : Q, sub ratR (negQ n110589) zeroQ ≠ ratR.mul T T :=
  nonsq_of P110589 chk_110589 pos_110589 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ em0

theorem tr110589 : TorRel n110589 P110589 td110589 where
  r01a := rfl
  r01b := rfl
  r02a := rfl
  r02b := rfl
  r12a := rfl
  r12b := rfl

theorem n_ne : n110589 ≠ zeroQ :=
  normQ_ne_zero one_pos' (fun h => Nat.noConfusion (Int.ofNat.inj h))

theorem H110589 : Hyp n110589 P110589 td110589 :=
  ⟨chk_110589, pos_110589, tr110589, n_ne, h0n_110589, hn0_110589, hm0_110589⟩

end Tor110589

#print axioms Tor110589.negQ_n
#print axioms Tor110589.e0n
#print axioms Tor110589.e0m
#print axioms Tor110589.en0
#print axioms Tor110589.enm
#print axioms Tor110589.em0
#print axioms Tor110589.emn
#print axioms Tor110589.chk_110589
#print axioms Tor110589.pos_110589
#print axioms Tor110589.tK_ne'
#print axioms Tor110589.h0n_110589
#print axioms Tor110589.hn0_110589
#print axioms Tor110589.hm0_110589
#print axioms Tor110589.tr110589
#print axioms Tor110589.n_ne
#print axioms Tor110589.H110589

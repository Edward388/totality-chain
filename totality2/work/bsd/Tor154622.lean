/-
  bsd/Tor154622.lean — T39 (goal G289f-4h-5g, first piece): the torsion data StepN.TorData, the relations
  PtClsN2.TorRel and the hypotheses Rank3FinalN.Hyp for E_n, n = 154622, ps = [2, 13, 19, 313] (as bsd/TorGen,
  bsd/TorGen2 for n = 42486), all by rfl.
    td154622, tr154622, h0n_154622, hn0_154622, hm0_154622, H154622
  Lean 4 core plus bsd/TorGen, bsd/Rank3FinalN, bsd/QModelZ.
-/
import bsd.TorGen
import bsd.Rank3FinalN
import bsd.QModelZ

namespace Tor154622
open DetChain LibRing LibRat LibInt QModel QCls B5S SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN QModelZ TorGen

def n154622 : Q := nz 154622
def tK : List Bool := [true, true, true, true]
def fK : List Bool := [false, true, true, true]
def P154622 : List Nat := [2, 13, 19, 313]

theorem negQ_n : negQ n154622 = normQ (-154622) 1 one_pos' := negQ_nz 154622

theorem e0n : sub ratR zeroQ n154622 = castQ (clsL true P154622 tK * (1 * 1)) := cvalI 0 154622 _ rfl
theorem e0m : sub ratR zeroQ (negQ n154622) = castQ (clsL false P154622 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 0 (-154622) _ rfl
theorem en0 : sub ratR n154622 zeroQ = castQ (clsL false P154622 tK * (1 * 1)) := cvalI 154622 0 _ rfl
theorem enm : sub ratR n154622 (negQ n154622) = castQ (clsL false P154622 fK * (2 * 2)) := by
  rw [negQ_n]; exact cvalI 154622 (-154622) _ rfl
theorem em0 : sub ratR (negQ n154622) zeroQ = castQ (clsL true P154622 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-154622) 0 _ rfl
theorem emn : sub ratR (negQ n154622) n154622 = castQ (clsL true P154622 fK * (2 * 2)) := by
  rw [negQ_n]; exact cvalI (-154622) 154622 _ rfl

/-- **The torsion data of E_154622.** -/
def td154622 : TorData n154622 P154622 where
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

theorem chk_154622 : chkL P154622 = true := rfl
theorem pos_154622 : posL P154622 = true := rfl

theorem tK_ne' (b : List Bool) (h : tK = b) (h' : b = zL P154622) : False :=
  Bool.noConfusion (congrArg (fun l => l.headD false) (h.trans h'))

theorem h0n_154622 : ∀ T : Q, sub ratR zeroQ n154622 ≠ ratR.mul T T :=
  nonsq_of P154622 chk_154622 pos_154622 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ e0n

theorem hn0_154622 : ∀ T : Q, sub ratR n154622 zeroQ ≠ ratR.mul T T :=
  nonsq_of P154622 chk_154622 pos_154622 false tK rfl 1 TransStep2.one_ne (fun _ h => tK_ne' tK rfl h) _ en0

theorem hm0_154622 : ∀ T : Q, sub ratR (negQ n154622) zeroQ ≠ ratR.mul T T :=
  nonsq_of P154622 chk_154622 pos_154622 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ em0

theorem tr154622 : TorRel n154622 P154622 td154622 where
  r01a := rfl
  r01b := rfl
  r02a := rfl
  r02b := rfl
  r12a := rfl
  r12b := rfl

theorem n_ne : n154622 ≠ zeroQ :=
  normQ_ne_zero one_pos' (fun h => Nat.noConfusion (Int.ofNat.inj h))

theorem H154622 : Hyp n154622 P154622 td154622 :=
  ⟨chk_154622, pos_154622, tr154622, n_ne, h0n_154622, hn0_154622, hm0_154622⟩

end Tor154622

#print axioms Tor154622.negQ_n
#print axioms Tor154622.e0n
#print axioms Tor154622.e0m
#print axioms Tor154622.en0
#print axioms Tor154622.enm
#print axioms Tor154622.em0
#print axioms Tor154622.emn
#print axioms Tor154622.chk_154622
#print axioms Tor154622.pos_154622
#print axioms Tor154622.tK_ne'
#print axioms Tor154622.h0n_154622
#print axioms Tor154622.hn0_154622
#print axioms Tor154622.hm0_154622
#print axioms Tor154622.tr154622
#print axioms Tor154622.n_ne
#print axioms Tor154622.H154622

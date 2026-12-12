/-
  bsd/Tor89286.lean — T39 (goal G289f-4h-5g, first piece): the torsion data StepN.TorData, the relations
  PtClsN2.TorRel and the hypotheses Rank3FinalN.Hyp for E_n, n = 89286, ps = [2, 3, 23, 647] (as bsd/TorGen,
  bsd/TorGen2 for n = 42486), all by rfl.
    td89286, tr89286, h0n_89286, hn0_89286, hm0_89286, H89286
  Lean 4 core plus bsd/TorGen, bsd/Rank3FinalN, bsd/QModelZ.
-/
import bsd.TorGen
import bsd.Rank3FinalN
import bsd.QModelZ

namespace Tor89286
open DetChain LibRing LibRat LibInt QModel QCls B5S SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN QModelZ TorGen

def n89286 : Q := nz 89286
def tK : List Bool := [true, true, true, true]
def fK : List Bool := [false, true, true, true]
def P89286 : List Nat := [2, 3, 23, 647]

theorem negQ_n : negQ n89286 = normQ (-89286) 1 one_pos' := negQ_nz 89286

theorem e0n : sub ratR zeroQ n89286 = castQ (clsL true P89286 tK * (1 * 1)) := cvalI 0 89286 _ rfl
theorem e0m : sub ratR zeroQ (negQ n89286) = castQ (clsL false P89286 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 0 (-89286) _ rfl
theorem en0 : sub ratR n89286 zeroQ = castQ (clsL false P89286 tK * (1 * 1)) := cvalI 89286 0 _ rfl
theorem enm : sub ratR n89286 (negQ n89286) = castQ (clsL false P89286 fK * (2 * 2)) := by
  rw [negQ_n]; exact cvalI 89286 (-89286) _ rfl
theorem em0 : sub ratR (negQ n89286) zeroQ = castQ (clsL true P89286 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-89286) 0 _ rfl
theorem emn : sub ratR (negQ n89286) n89286 = castQ (clsL true P89286 fK * (2 * 2)) := by
  rw [negQ_n]; exact cvalI (-89286) 89286 _ rfl

/-- **The torsion data of E_89286.** -/
def td89286 : TorData n89286 P89286 where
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

theorem chk_89286 : chkL P89286 = true := rfl
theorem pos_89286 : posL P89286 = true := rfl

theorem tK_ne' (b : List Bool) (h : tK = b) (h' : b = zL P89286) : False :=
  Bool.noConfusion (congrArg (fun l => l.headD false) (h.trans h'))

theorem h0n_89286 : ∀ T : Q, sub ratR zeroQ n89286 ≠ ratR.mul T T :=
  nonsq_of P89286 chk_89286 pos_89286 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ e0n

theorem hn0_89286 : ∀ T : Q, sub ratR n89286 zeroQ ≠ ratR.mul T T :=
  nonsq_of P89286 chk_89286 pos_89286 false tK rfl 1 TransStep2.one_ne (fun _ h => tK_ne' tK rfl h) _ en0

theorem hm0_89286 : ∀ T : Q, sub ratR (negQ n89286) zeroQ ≠ ratR.mul T T :=
  nonsq_of P89286 chk_89286 pos_89286 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ em0

theorem tr89286 : TorRel n89286 P89286 td89286 where
  r01a := rfl
  r01b := rfl
  r02a := rfl
  r02b := rfl
  r12a := rfl
  r12b := rfl

theorem n_ne : n89286 ≠ zeroQ :=
  normQ_ne_zero one_pos' (fun h => Nat.noConfusion (Int.ofNat.inj h))

theorem H89286 : Hyp n89286 P89286 td89286 :=
  ⟨chk_89286, pos_89286, tr89286, n_ne, h0n_89286, hn0_89286, hm0_89286⟩

end Tor89286

#print axioms Tor89286.negQ_n
#print axioms Tor89286.e0n
#print axioms Tor89286.e0m
#print axioms Tor89286.en0
#print axioms Tor89286.enm
#print axioms Tor89286.em0
#print axioms Tor89286.emn
#print axioms Tor89286.chk_89286
#print axioms Tor89286.pos_89286
#print axioms Tor89286.tK_ne'
#print axioms Tor89286.h0n_89286
#print axioms Tor89286.hn0_89286
#print axioms Tor89286.hm0_89286
#print axioms Tor89286.tr89286
#print axioms Tor89286.n_ne
#print axioms Tor89286.H89286

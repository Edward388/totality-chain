/-
  bsd/Tor91910.lean — T39 (goal G289f-4h-5g, first piece): the torsion data StepN.TorData, the relations
  PtClsN2.TorRel and the hypotheses Rank3FinalN.Hyp for E_n, n = 91910, ps = [2, 5, 7, 13, 101] (as bsd/TorGen,
  bsd/TorGen2 for n = 42486), all by rfl.
    td91910, tr91910, h0n_91910, hn0_91910, hm0_91910, H91910
  Lean 4 core plus bsd/TorGen, bsd/Rank3FinalN, bsd/QModelZ.
-/
import bsd.TorGen
import bsd.Rank3FinalN
import bsd.QModelZ

namespace Tor91910
open DetChain LibRing LibRat LibInt QModel QCls B5S SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN QModelZ TorGen

def n91910 : Q := nz 91910
def tK : List Bool := [true, true, true, true, true]
def fK : List Bool := [false, true, true, true, true]
def P91910 : List Nat := [2, 5, 7, 13, 101]

theorem negQ_n : negQ n91910 = normQ (-91910) 1 one_pos' := negQ_nz 91910

theorem e0n : sub ratR zeroQ n91910 = castQ (clsL true P91910 tK * (1 * 1)) := cvalI 0 91910 _ rfl
theorem e0m : sub ratR zeroQ (negQ n91910) = castQ (clsL false P91910 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 0 (-91910) _ rfl
theorem en0 : sub ratR n91910 zeroQ = castQ (clsL false P91910 tK * (1 * 1)) := cvalI 91910 0 _ rfl
theorem enm : sub ratR n91910 (negQ n91910) = castQ (clsL false P91910 fK * (2 * 2)) := by
  rw [negQ_n]; exact cvalI 91910 (-91910) _ rfl
theorem em0 : sub ratR (negQ n91910) zeroQ = castQ (clsL true P91910 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-91910) 0 _ rfl
theorem emn : sub ratR (negQ n91910) n91910 = castQ (clsL true P91910 fK * (2 * 2)) := by
  rw [negQ_n]; exact cvalI (-91910) 91910 _ rfl

/-- **The torsion data of E_91910.** -/
def td91910 : TorData n91910 P91910 where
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

theorem chk_91910 : chkL P91910 = true := rfl
theorem pos_91910 : posL P91910 = true := rfl

theorem tK_ne' (b : List Bool) (h : tK = b) (h' : b = zL P91910) : False :=
  Bool.noConfusion (congrArg (fun l => l.headD false) (h.trans h'))

theorem h0n_91910 : ∀ T : Q, sub ratR zeroQ n91910 ≠ ratR.mul T T :=
  nonsq_of P91910 chk_91910 pos_91910 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ e0n

theorem hn0_91910 : ∀ T : Q, sub ratR n91910 zeroQ ≠ ratR.mul T T :=
  nonsq_of P91910 chk_91910 pos_91910 false tK rfl 1 TransStep2.one_ne (fun _ h => tK_ne' tK rfl h) _ en0

theorem hm0_91910 : ∀ T : Q, sub ratR (negQ n91910) zeroQ ≠ ratR.mul T T :=
  nonsq_of P91910 chk_91910 pos_91910 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ em0

theorem tr91910 : TorRel n91910 P91910 td91910 where
  r01a := rfl
  r01b := rfl
  r02a := rfl
  r02b := rfl
  r12a := rfl
  r12b := rfl

theorem n_ne : n91910 ≠ zeroQ :=
  normQ_ne_zero one_pos' (fun h => Nat.noConfusion (Int.ofNat.inj h))

theorem H91910 : Hyp n91910 P91910 td91910 :=
  ⟨chk_91910, pos_91910, tr91910, n_ne, h0n_91910, hn0_91910, hm0_91910⟩

end Tor91910

#print axioms Tor91910.negQ_n
#print axioms Tor91910.e0n
#print axioms Tor91910.e0m
#print axioms Tor91910.en0
#print axioms Tor91910.enm
#print axioms Tor91910.em0
#print axioms Tor91910.emn
#print axioms Tor91910.chk_91910
#print axioms Tor91910.pos_91910
#print axioms Tor91910.tK_ne'
#print axioms Tor91910.h0n_91910
#print axioms Tor91910.hn0_91910
#print axioms Tor91910.hm0_91910
#print axioms Tor91910.tr91910
#print axioms Tor91910.n_ne
#print axioms Tor91910.H91910

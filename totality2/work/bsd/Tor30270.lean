/-
  bsd/Tor30270.lean — T39 (goal G289f-4h-5g, first piece): the torsion data StepN.TorData, the relations
  PtClsN2.TorRel and the hypotheses Rank3FinalN.Hyp for E_n, n = 30270, ps = [2, 3, 5, 1009] (as bsd/TorGen,
  bsd/TorGen2 for n = 42486), all by rfl.
    td30270, tr30270, h0n_30270, hn0_30270, hm0_30270, H30270
  Lean 4 core plus bsd/TorGen, bsd/Rank3FinalN, bsd/QModelZ.
-/
import bsd.TorGen
import bsd.Rank3FinalN
import bsd.QModelZ

namespace Tor30270
open DetChain LibRing LibRat LibInt QModel QCls B5S SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN QModelZ TorGen

def n30270 : Q := nz 30270
def tK : List Bool := [true, true, true, true]
def fK : List Bool := [false, true, true, true]
def P30270 : List Nat := [2, 3, 5, 1009]

theorem negQ_n : negQ n30270 = normQ (-30270) 1 one_pos' := negQ_nz 30270

theorem e0n : sub ratR zeroQ n30270 = castQ (clsL true P30270 tK * (1 * 1)) := cvalI 0 30270 _ rfl
theorem e0m : sub ratR zeroQ (negQ n30270) = castQ (clsL false P30270 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 0 (-30270) _ rfl
theorem en0 : sub ratR n30270 zeroQ = castQ (clsL false P30270 tK * (1 * 1)) := cvalI 30270 0 _ rfl
theorem enm : sub ratR n30270 (negQ n30270) = castQ (clsL false P30270 fK * (2 * 2)) := by
  rw [negQ_n]; exact cvalI 30270 (-30270) _ rfl
theorem em0 : sub ratR (negQ n30270) zeroQ = castQ (clsL true P30270 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-30270) 0 _ rfl
theorem emn : sub ratR (negQ n30270) n30270 = castQ (clsL true P30270 fK * (2 * 2)) := by
  rw [negQ_n]; exact cvalI (-30270) 30270 _ rfl

/-- **The torsion data of E_30270.** -/
def td30270 : TorData n30270 P30270 where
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

theorem chk_30270 : chkL P30270 = true := rfl
theorem pos_30270 : posL P30270 = true := rfl

theorem tK_ne' (b : List Bool) (h : tK = b) (h' : b = zL P30270) : False :=
  Bool.noConfusion (congrArg (fun l => l.headD false) (h.trans h'))

theorem h0n_30270 : ∀ T : Q, sub ratR zeroQ n30270 ≠ ratR.mul T T :=
  nonsq_of P30270 chk_30270 pos_30270 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ e0n

theorem hn0_30270 : ∀ T : Q, sub ratR n30270 zeroQ ≠ ratR.mul T T :=
  nonsq_of P30270 chk_30270 pos_30270 false tK rfl 1 TransStep2.one_ne (fun _ h => tK_ne' tK rfl h) _ en0

theorem hm0_30270 : ∀ T : Q, sub ratR (negQ n30270) zeroQ ≠ ratR.mul T T :=
  nonsq_of P30270 chk_30270 pos_30270 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ em0

theorem tr30270 : TorRel n30270 P30270 td30270 where
  r01a := rfl
  r01b := rfl
  r02a := rfl
  r02b := rfl
  r12a := rfl
  r12b := rfl

theorem n_ne : n30270 ≠ zeroQ :=
  normQ_ne_zero one_pos' (fun h => Nat.noConfusion (Int.ofNat.inj h))

theorem H30270 : Hyp n30270 P30270 td30270 :=
  ⟨chk_30270, pos_30270, tr30270, n_ne, h0n_30270, hn0_30270, hm0_30270⟩

end Tor30270

#print axioms Tor30270.negQ_n
#print axioms Tor30270.e0n
#print axioms Tor30270.e0m
#print axioms Tor30270.en0
#print axioms Tor30270.enm
#print axioms Tor30270.em0
#print axioms Tor30270.emn
#print axioms Tor30270.chk_30270
#print axioms Tor30270.pos_30270
#print axioms Tor30270.tK_ne'
#print axioms Tor30270.h0n_30270
#print axioms Tor30270.hn0_30270
#print axioms Tor30270.hm0_30270
#print axioms Tor30270.tr30270
#print axioms Tor30270.n_ne
#print axioms Tor30270.H30270

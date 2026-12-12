/-
  bsd/Tor80015.lean — T39 (goal G289f-4h-5g, first piece): the torsion data StepN.TorData, the relations
  PtClsN2.TorRel and the hypotheses Rank3FinalN.Hyp for E_n, n = 80015, ps = [2, 5, 13, 1231] (as bsd/TorGen,
  bsd/TorGen2 for n = 42486), all by rfl.
    td80015, tr80015, h0n_80015, hn0_80015, hm0_80015, H80015
  Lean 4 core plus bsd/TorGen, bsd/Rank3FinalN, bsd/QModelZ.
-/
import bsd.TorGen
import bsd.Rank3FinalN
import bsd.QModelZ

namespace Tor80015
open DetChain LibRing LibRat LibInt QModel QCls B5S SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN QModelZ TorGen

def n80015 : Q := nz 80015
def tK : List Bool := [false, true, true, true]
def fK : List Bool := [true, true, true, true]
def P80015 : List Nat := [2, 5, 13, 1231]

theorem negQ_n : negQ n80015 = normQ (-80015) 1 one_pos' := negQ_nz 80015

theorem e0n : sub ratR zeroQ n80015 = castQ (clsL true P80015 tK * (1 * 1)) := cvalI 0 80015 _ rfl
theorem e0m : sub ratR zeroQ (negQ n80015) = castQ (clsL false P80015 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 0 (-80015) _ rfl
theorem en0 : sub ratR n80015 zeroQ = castQ (clsL false P80015 tK * (1 * 1)) := cvalI 80015 0 _ rfl
theorem enm : sub ratR n80015 (negQ n80015) = castQ (clsL false P80015 fK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 80015 (-80015) _ rfl
theorem em0 : sub ratR (negQ n80015) zeroQ = castQ (clsL true P80015 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-80015) 0 _ rfl
theorem emn : sub ratR (negQ n80015) n80015 = castQ (clsL true P80015 fK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-80015) 80015 _ rfl

/-- **The torsion data of E_80015.** -/
def td80015 : TorData n80015 P80015 where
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

theorem chk_80015 : chkL P80015 = true := rfl
theorem pos_80015 : posL P80015 = true := rfl

theorem tK_ne' (b : List Bool) (h : tK = b) (h' : b = zL P80015) : False :=
  Bool.noConfusion (congrArg (fun l => l.tail.headD false) (h.trans h'))

theorem h0n_80015 : ∀ T : Q, sub ratR zeroQ n80015 ≠ ratR.mul T T :=
  nonsq_of P80015 chk_80015 pos_80015 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ e0n

theorem hn0_80015 : ∀ T : Q, sub ratR n80015 zeroQ ≠ ratR.mul T T :=
  nonsq_of P80015 chk_80015 pos_80015 false tK rfl 1 TransStep2.one_ne (fun _ h => tK_ne' tK rfl h) _ en0

theorem hm0_80015 : ∀ T : Q, sub ratR (negQ n80015) zeroQ ≠ ratR.mul T T :=
  nonsq_of P80015 chk_80015 pos_80015 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ em0

theorem tr80015 : TorRel n80015 P80015 td80015 where
  r01a := rfl
  r01b := rfl
  r02a := rfl
  r02b := rfl
  r12a := rfl
  r12b := rfl

theorem n_ne : n80015 ≠ zeroQ :=
  normQ_ne_zero one_pos' (fun h => Nat.noConfusion (Int.ofNat.inj h))

theorem H80015 : Hyp n80015 P80015 td80015 :=
  ⟨chk_80015, pos_80015, tr80015, n_ne, h0n_80015, hn0_80015, hm0_80015⟩

end Tor80015

#print axioms Tor80015.negQ_n
#print axioms Tor80015.e0n
#print axioms Tor80015.e0m
#print axioms Tor80015.en0
#print axioms Tor80015.enm
#print axioms Tor80015.em0
#print axioms Tor80015.emn
#print axioms Tor80015.chk_80015
#print axioms Tor80015.pos_80015
#print axioms Tor80015.tK_ne'
#print axioms Tor80015.h0n_80015
#print axioms Tor80015.hn0_80015
#print axioms Tor80015.hm0_80015
#print axioms Tor80015.tr80015
#print axioms Tor80015.n_ne
#print axioms Tor80015.H80015

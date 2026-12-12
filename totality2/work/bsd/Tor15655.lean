/-
  bsd/Tor15655.lean — T39 (goal G289f-4h-5g, first piece): the torsion data StepN.TorData, the relations
  PtClsN2.TorRel and the hypotheses Rank3FinalN.Hyp for E_n, n = 15655, ps = [2, 5, 31, 101] (as bsd/TorGen,
  bsd/TorGen2 for n = 42486), all by rfl.
    td15655, tr15655, h0n_15655, hn0_15655, hm0_15655, H15655
  Lean 4 core plus bsd/TorGen, bsd/Rank3FinalN, bsd/QModelZ.
-/
import bsd.TorGen
import bsd.Rank3FinalN
import bsd.QModelZ

namespace Tor15655
open DetChain LibRing LibRat LibInt QModel QCls B5S SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN QModelZ TorGen

def n15655 : Q := nz 15655
def tK : List Bool := [false, true, true, true]
def fK : List Bool := [true, true, true, true]
def P15655 : List Nat := [2, 5, 31, 101]

theorem negQ_n : negQ n15655 = normQ (-15655) 1 one_pos' := negQ_nz 15655

theorem e0n : sub ratR zeroQ n15655 = castQ (clsL true P15655 tK * (1 * 1)) := cvalI 0 15655 _ rfl
theorem e0m : sub ratR zeroQ (negQ n15655) = castQ (clsL false P15655 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 0 (-15655) _ rfl
theorem en0 : sub ratR n15655 zeroQ = castQ (clsL false P15655 tK * (1 * 1)) := cvalI 15655 0 _ rfl
theorem enm : sub ratR n15655 (negQ n15655) = castQ (clsL false P15655 fK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 15655 (-15655) _ rfl
theorem em0 : sub ratR (negQ n15655) zeroQ = castQ (clsL true P15655 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-15655) 0 _ rfl
theorem emn : sub ratR (negQ n15655) n15655 = castQ (clsL true P15655 fK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-15655) 15655 _ rfl

/-- **The torsion data of E_15655.** -/
def td15655 : TorData n15655 P15655 where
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

theorem chk_15655 : chkL P15655 = true := rfl
theorem pos_15655 : posL P15655 = true := rfl

theorem tK_ne' (b : List Bool) (h : tK = b) (h' : b = zL P15655) : False :=
  Bool.noConfusion (congrArg (fun l => l.tail.headD false) (h.trans h'))

theorem h0n_15655 : ∀ T : Q, sub ratR zeroQ n15655 ≠ ratR.mul T T :=
  nonsq_of P15655 chk_15655 pos_15655 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ e0n

theorem hn0_15655 : ∀ T : Q, sub ratR n15655 zeroQ ≠ ratR.mul T T :=
  nonsq_of P15655 chk_15655 pos_15655 false tK rfl 1 TransStep2.one_ne (fun _ h => tK_ne' tK rfl h) _ en0

theorem hm0_15655 : ∀ T : Q, sub ratR (negQ n15655) zeroQ ≠ ratR.mul T T :=
  nonsq_of P15655 chk_15655 pos_15655 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ em0

theorem tr15655 : TorRel n15655 P15655 td15655 where
  r01a := rfl
  r01b := rfl
  r02a := rfl
  r02b := rfl
  r12a := rfl
  r12b := rfl

theorem n_ne : n15655 ≠ zeroQ :=
  normQ_ne_zero one_pos' (fun h => Nat.noConfusion (Int.ofNat.inj h))

theorem H15655 : Hyp n15655 P15655 td15655 :=
  ⟨chk_15655, pos_15655, tr15655, n_ne, h0n_15655, hn0_15655, hm0_15655⟩

end Tor15655

#print axioms Tor15655.negQ_n
#print axioms Tor15655.e0n
#print axioms Tor15655.e0m
#print axioms Tor15655.en0
#print axioms Tor15655.enm
#print axioms Tor15655.em0
#print axioms Tor15655.emn
#print axioms Tor15655.chk_15655
#print axioms Tor15655.pos_15655
#print axioms Tor15655.tK_ne'
#print axioms Tor15655.h0n_15655
#print axioms Tor15655.hn0_15655
#print axioms Tor15655.hm0_15655
#print axioms Tor15655.tr15655
#print axioms Tor15655.n_ne
#print axioms Tor15655.H15655

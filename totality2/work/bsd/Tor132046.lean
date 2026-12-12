/-
  bsd/Tor132046.lean — T39 (goal G289f-4h-5g, first piece): the torsion data StepN.TorData, the relations
  PtClsN2.TorRel and the hypotheses Rank3FinalN.Hyp for E_n, n = 132046, ps = [2, 103, 641] (as bsd/TorGen,
  bsd/TorGen2 for n = 42486), all by rfl.
    td132046, tr132046, h0n_132046, hn0_132046, hm0_132046, H132046
  Lean 4 core plus bsd/TorGen, bsd/Rank3FinalN, bsd/QModelZ.
-/
import bsd.TorGen
import bsd.Rank3FinalN
import bsd.QModelZ

namespace Tor132046
open DetChain LibRing LibRat LibInt QModel QCls B5S SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN QModelZ TorGen

def n132046 : Q := nz 132046
def tK : List Bool := [true, true, true]
def fK : List Bool := [false, true, true]
def P132046 : List Nat := [2, 103, 641]

theorem negQ_n : negQ n132046 = normQ (-132046) 1 one_pos' := negQ_nz 132046

theorem e0n : sub ratR zeroQ n132046 = castQ (clsL true P132046 tK * (1 * 1)) := cvalI 0 132046 _ rfl
theorem e0m : sub ratR zeroQ (negQ n132046) = castQ (clsL false P132046 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 0 (-132046) _ rfl
theorem en0 : sub ratR n132046 zeroQ = castQ (clsL false P132046 tK * (1 * 1)) := cvalI 132046 0 _ rfl
theorem enm : sub ratR n132046 (negQ n132046) = castQ (clsL false P132046 fK * (2 * 2)) := by
  rw [negQ_n]; exact cvalI 132046 (-132046) _ rfl
theorem em0 : sub ratR (negQ n132046) zeroQ = castQ (clsL true P132046 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-132046) 0 _ rfl
theorem emn : sub ratR (negQ n132046) n132046 = castQ (clsL true P132046 fK * (2 * 2)) := by
  rw [negQ_n]; exact cvalI (-132046) 132046 _ rfl

/-- **The torsion data of E_132046.** -/
def td132046 : TorData n132046 P132046 where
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

theorem chk_132046 : chkL P132046 = true := rfl
theorem pos_132046 : posL P132046 = true := rfl

theorem tK_ne' (b : List Bool) (h : tK = b) (h' : b = zL P132046) : False :=
  Bool.noConfusion (congrArg (fun l => l.headD false) (h.trans h'))

theorem h0n_132046 : ∀ T : Q, sub ratR zeroQ n132046 ≠ ratR.mul T T :=
  nonsq_of P132046 chk_132046 pos_132046 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ e0n

theorem hn0_132046 : ∀ T : Q, sub ratR n132046 zeroQ ≠ ratR.mul T T :=
  nonsq_of P132046 chk_132046 pos_132046 false tK rfl 1 TransStep2.one_ne (fun _ h => tK_ne' tK rfl h) _ en0

theorem hm0_132046 : ∀ T : Q, sub ratR (negQ n132046) zeroQ ≠ ratR.mul T T :=
  nonsq_of P132046 chk_132046 pos_132046 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ em0

theorem tr132046 : TorRel n132046 P132046 td132046 where
  r01a := rfl
  r01b := rfl
  r02a := rfl
  r02b := rfl
  r12a := rfl
  r12b := rfl

theorem n_ne : n132046 ≠ zeroQ :=
  normQ_ne_zero one_pos' (fun h => Nat.noConfusion (Int.ofNat.inj h))

theorem H132046 : Hyp n132046 P132046 td132046 :=
  ⟨chk_132046, pos_132046, tr132046, n_ne, h0n_132046, hn0_132046, hm0_132046⟩

end Tor132046

#print axioms Tor132046.negQ_n
#print axioms Tor132046.e0n
#print axioms Tor132046.e0m
#print axioms Tor132046.en0
#print axioms Tor132046.enm
#print axioms Tor132046.em0
#print axioms Tor132046.emn
#print axioms Tor132046.chk_132046
#print axioms Tor132046.pos_132046
#print axioms Tor132046.tK_ne'
#print axioms Tor132046.h0n_132046
#print axioms Tor132046.hn0_132046
#print axioms Tor132046.hm0_132046
#print axioms Tor132046.tr132046
#print axioms Tor132046.n_ne
#print axioms Tor132046.H132046

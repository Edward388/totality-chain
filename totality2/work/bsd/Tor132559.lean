/-
  bsd/Tor132559.lean — T39 (goal G289f-4h-5g, first piece): the torsion data StepN.TorData, the relations
  PtClsN2.TorRel and the hypotheses Rank3FinalN.Hyp for E_n, n = 132559, ps = [2, 7, 29, 653] (as bsd/TorGen,
  bsd/TorGen2 for n = 42486), all by rfl.
    td132559, tr132559, h0n_132559, hn0_132559, hm0_132559, H132559
  Lean 4 core plus bsd/TorGen, bsd/Rank3FinalN, bsd/QModelZ.
-/
import bsd.TorGen
import bsd.Rank3FinalN
import bsd.QModelZ

namespace Tor132559
open DetChain LibRing LibRat LibInt QModel QCls B5S SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN QModelZ TorGen

def n132559 : Q := nz 132559
def tK : List Bool := [false, true, true, true]
def fK : List Bool := [true, true, true, true]
def P132559 : List Nat := [2, 7, 29, 653]

theorem negQ_n : negQ n132559 = normQ (-132559) 1 one_pos' := negQ_nz 132559

theorem e0n : sub ratR zeroQ n132559 = castQ (clsL true P132559 tK * (1 * 1)) := cvalI 0 132559 _ rfl
theorem e0m : sub ratR zeroQ (negQ n132559) = castQ (clsL false P132559 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 0 (-132559) _ rfl
theorem en0 : sub ratR n132559 zeroQ = castQ (clsL false P132559 tK * (1 * 1)) := cvalI 132559 0 _ rfl
theorem enm : sub ratR n132559 (negQ n132559) = castQ (clsL false P132559 fK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 132559 (-132559) _ rfl
theorem em0 : sub ratR (negQ n132559) zeroQ = castQ (clsL true P132559 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-132559) 0 _ rfl
theorem emn : sub ratR (negQ n132559) n132559 = castQ (clsL true P132559 fK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-132559) 132559 _ rfl

/-- **The torsion data of E_132559.** -/
def td132559 : TorData n132559 P132559 where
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

theorem chk_132559 : chkL P132559 = true := rfl
theorem pos_132559 : posL P132559 = true := rfl

theorem tK_ne' (b : List Bool) (h : tK = b) (h' : b = zL P132559) : False :=
  Bool.noConfusion (congrArg (fun l => l.tail.headD false) (h.trans h'))

theorem h0n_132559 : ∀ T : Q, sub ratR zeroQ n132559 ≠ ratR.mul T T :=
  nonsq_of P132559 chk_132559 pos_132559 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ e0n

theorem hn0_132559 : ∀ T : Q, sub ratR n132559 zeroQ ≠ ratR.mul T T :=
  nonsq_of P132559 chk_132559 pos_132559 false tK rfl 1 TransStep2.one_ne (fun _ h => tK_ne' tK rfl h) _ en0

theorem hm0_132559 : ∀ T : Q, sub ratR (negQ n132559) zeroQ ≠ ratR.mul T T :=
  nonsq_of P132559 chk_132559 pos_132559 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ em0

theorem tr132559 : TorRel n132559 P132559 td132559 where
  r01a := rfl
  r01b := rfl
  r02a := rfl
  r02b := rfl
  r12a := rfl
  r12b := rfl

theorem n_ne : n132559 ≠ zeroQ :=
  normQ_ne_zero one_pos' (fun h => Nat.noConfusion (Int.ofNat.inj h))

theorem H132559 : Hyp n132559 P132559 td132559 :=
  ⟨chk_132559, pos_132559, tr132559, n_ne, h0n_132559, hn0_132559, hm0_132559⟩

end Tor132559

#print axioms Tor132559.negQ_n
#print axioms Tor132559.e0n
#print axioms Tor132559.e0m
#print axioms Tor132559.en0
#print axioms Tor132559.enm
#print axioms Tor132559.em0
#print axioms Tor132559.emn
#print axioms Tor132559.chk_132559
#print axioms Tor132559.pos_132559
#print axioms Tor132559.tK_ne'
#print axioms Tor132559.h0n_132559
#print axioms Tor132559.hn0_132559
#print axioms Tor132559.hm0_132559
#print axioms Tor132559.tr132559
#print axioms Tor132559.n_ne
#print axioms Tor132559.H132559

/-
  bsd/Tor100711.lean — T39 (goal G289f-4h-5g, first piece): the torsion data StepN.TorData, the relations
  PtClsN2.TorRel and the hypotheses Rank3FinalN.Hyp for E_n, n = 100711, ps = [2, 13, 61, 127] (as bsd/TorGen,
  bsd/TorGen2 for n = 42486), all by rfl.
    td100711, tr100711, h0n_100711, hn0_100711, hm0_100711, H100711
  Lean 4 core plus bsd/TorGen, bsd/Rank3FinalN, bsd/QModelZ.
-/
import bsd.TorGen
import bsd.Rank3FinalN
import bsd.QModelZ

namespace Tor100711
open DetChain LibRing LibRat LibInt QModel QCls B5S SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN QModelZ TorGen

def n100711 : Q := nz 100711
def tK : List Bool := [false, true, true, true]
def fK : List Bool := [true, true, true, true]
def P100711 : List Nat := [2, 13, 61, 127]

theorem negQ_n : negQ n100711 = normQ (-100711) 1 one_pos' := negQ_nz 100711

theorem e0n : sub ratR zeroQ n100711 = castQ (clsL true P100711 tK * (1 * 1)) := cvalI 0 100711 _ rfl
theorem e0m : sub ratR zeroQ (negQ n100711) = castQ (clsL false P100711 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 0 (-100711) _ rfl
theorem en0 : sub ratR n100711 zeroQ = castQ (clsL false P100711 tK * (1 * 1)) := cvalI 100711 0 _ rfl
theorem enm : sub ratR n100711 (negQ n100711) = castQ (clsL false P100711 fK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 100711 (-100711) _ rfl
theorem em0 : sub ratR (negQ n100711) zeroQ = castQ (clsL true P100711 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-100711) 0 _ rfl
theorem emn : sub ratR (negQ n100711) n100711 = castQ (clsL true P100711 fK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-100711) 100711 _ rfl

/-- **The torsion data of E_100711.** -/
def td100711 : TorData n100711 P100711 where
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

theorem chk_100711 : chkL P100711 = true := rfl
theorem pos_100711 : posL P100711 = true := rfl

theorem tK_ne' (b : List Bool) (h : tK = b) (h' : b = zL P100711) : False :=
  Bool.noConfusion (congrArg (fun l => l.tail.headD false) (h.trans h'))

theorem h0n_100711 : ∀ T : Q, sub ratR zeroQ n100711 ≠ ratR.mul T T :=
  nonsq_of P100711 chk_100711 pos_100711 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ e0n

theorem hn0_100711 : ∀ T : Q, sub ratR n100711 zeroQ ≠ ratR.mul T T :=
  nonsq_of P100711 chk_100711 pos_100711 false tK rfl 1 TransStep2.one_ne (fun _ h => tK_ne' tK rfl h) _ en0

theorem hm0_100711 : ∀ T : Q, sub ratR (negQ n100711) zeroQ ≠ ratR.mul T T :=
  nonsq_of P100711 chk_100711 pos_100711 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ em0

theorem tr100711 : TorRel n100711 P100711 td100711 where
  r01a := rfl
  r01b := rfl
  r02a := rfl
  r02b := rfl
  r12a := rfl
  r12b := rfl

theorem n_ne : n100711 ≠ zeroQ :=
  normQ_ne_zero one_pos' (fun h => Nat.noConfusion (Int.ofNat.inj h))

theorem H100711 : Hyp n100711 P100711 td100711 :=
  ⟨chk_100711, pos_100711, tr100711, n_ne, h0n_100711, hn0_100711, hm0_100711⟩

end Tor100711

#print axioms Tor100711.negQ_n
#print axioms Tor100711.e0n
#print axioms Tor100711.e0m
#print axioms Tor100711.en0
#print axioms Tor100711.enm
#print axioms Tor100711.em0
#print axioms Tor100711.emn
#print axioms Tor100711.chk_100711
#print axioms Tor100711.pos_100711
#print axioms Tor100711.tK_ne'
#print axioms Tor100711.h0n_100711
#print axioms Tor100711.hn0_100711
#print axioms Tor100711.hm0_100711
#print axioms Tor100711.tr100711
#print axioms Tor100711.n_ne
#print axioms Tor100711.H100711

/-
  bsd/Tor37862.lean — T39 (goal G289f-4h-5g, first piece): the torsion data StepN.TorData, the relations
  PtClsN2.TorRel and the hypotheses Rank3FinalN.Hyp for E_n, n = 37862, ps = [2, 11, 1721] (as bsd/TorGen,
  bsd/TorGen2 for n = 42486), all by rfl.
    td37862, tr37862, h0n_37862, hn0_37862, hm0_37862, H37862
  Lean 4 core plus bsd/TorGen, bsd/Rank3FinalN, bsd/QModelZ.
-/
import bsd.TorGen
import bsd.Rank3FinalN
import bsd.QModelZ

namespace Tor37862
open DetChain LibRing LibRat LibInt QModel QCls B5S SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN QModelZ TorGen

def n37862 : Q := nz 37862
def tK : List Bool := [true, true, true]
def fK : List Bool := [false, true, true]
def P37862 : List Nat := [2, 11, 1721]

theorem negQ_n : negQ n37862 = normQ (-37862) 1 one_pos' := negQ_nz 37862

theorem e0n : sub ratR zeroQ n37862 = castQ (clsL true P37862 tK * (1 * 1)) := cvalI 0 37862 _ rfl
theorem e0m : sub ratR zeroQ (negQ n37862) = castQ (clsL false P37862 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 0 (-37862) _ rfl
theorem en0 : sub ratR n37862 zeroQ = castQ (clsL false P37862 tK * (1 * 1)) := cvalI 37862 0 _ rfl
theorem enm : sub ratR n37862 (negQ n37862) = castQ (clsL false P37862 fK * (2 * 2)) := by
  rw [negQ_n]; exact cvalI 37862 (-37862) _ rfl
theorem em0 : sub ratR (negQ n37862) zeroQ = castQ (clsL true P37862 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-37862) 0 _ rfl
theorem emn : sub ratR (negQ n37862) n37862 = castQ (clsL true P37862 fK * (2 * 2)) := by
  rw [negQ_n]; exact cvalI (-37862) 37862 _ rfl

/-- **The torsion data of E_37862.** -/
def td37862 : TorData n37862 P37862 where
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

theorem chk_37862 : chkL P37862 = true := rfl
theorem pos_37862 : posL P37862 = true := rfl

theorem tK_ne' (b : List Bool) (h : tK = b) (h' : b = zL P37862) : False :=
  Bool.noConfusion (congrArg (fun l => l.headD false) (h.trans h'))

theorem h0n_37862 : ∀ T : Q, sub ratR zeroQ n37862 ≠ ratR.mul T T :=
  nonsq_of P37862 chk_37862 pos_37862 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ e0n

theorem hn0_37862 : ∀ T : Q, sub ratR n37862 zeroQ ≠ ratR.mul T T :=
  nonsq_of P37862 chk_37862 pos_37862 false tK rfl 1 TransStep2.one_ne (fun _ h => tK_ne' tK rfl h) _ en0

theorem hm0_37862 : ∀ T : Q, sub ratR (negQ n37862) zeroQ ≠ ratR.mul T T :=
  nonsq_of P37862 chk_37862 pos_37862 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ em0

theorem tr37862 : TorRel n37862 P37862 td37862 where
  r01a := rfl
  r01b := rfl
  r02a := rfl
  r02b := rfl
  r12a := rfl
  r12b := rfl

theorem n_ne : n37862 ≠ zeroQ :=
  normQ_ne_zero one_pos' (fun h => Nat.noConfusion (Int.ofNat.inj h))

theorem H37862 : Hyp n37862 P37862 td37862 :=
  ⟨chk_37862, pos_37862, tr37862, n_ne, h0n_37862, hn0_37862, hm0_37862⟩

end Tor37862

#print axioms Tor37862.negQ_n
#print axioms Tor37862.e0n
#print axioms Tor37862.e0m
#print axioms Tor37862.en0
#print axioms Tor37862.enm
#print axioms Tor37862.em0
#print axioms Tor37862.emn
#print axioms Tor37862.chk_37862
#print axioms Tor37862.pos_37862
#print axioms Tor37862.tK_ne'
#print axioms Tor37862.h0n_37862
#print axioms Tor37862.hn0_37862
#print axioms Tor37862.hm0_37862
#print axioms Tor37862.tr37862
#print axioms Tor37862.n_ne
#print axioms Tor37862.H37862

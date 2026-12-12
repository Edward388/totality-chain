/-
  bsd/Tor29614.lean — T39 (goal G289f-4h-5g, first piece): the torsion data StepN.TorData, the relations
  PtClsN2.TorRel and the hypotheses Rank3FinalN.Hyp for E_n, n = 29614, ps = [2, 13, 17, 67] (as bsd/TorGen,
  bsd/TorGen2 for n = 42486), all by rfl.
    td29614, tr29614, h0n_29614, hn0_29614, hm0_29614, H29614
  Lean 4 core plus bsd/TorGen, bsd/Rank3FinalN, bsd/QModelZ.
-/
import bsd.TorGen
import bsd.Rank3FinalN
import bsd.QModelZ

namespace Tor29614
open DetChain LibRing LibRat LibInt QModel QCls B5S SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN QModelZ TorGen

def n29614 : Q := nz 29614
def tK : List Bool := [true, true, true, true]
def fK : List Bool := [false, true, true, true]
def P29614 : List Nat := [2, 13, 17, 67]

theorem negQ_n : negQ n29614 = normQ (-29614) 1 one_pos' := negQ_nz 29614

theorem e0n : sub ratR zeroQ n29614 = castQ (clsL true P29614 tK * (1 * 1)) := cvalI 0 29614 _ rfl
theorem e0m : sub ratR zeroQ (negQ n29614) = castQ (clsL false P29614 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 0 (-29614) _ rfl
theorem en0 : sub ratR n29614 zeroQ = castQ (clsL false P29614 tK * (1 * 1)) := cvalI 29614 0 _ rfl
theorem enm : sub ratR n29614 (negQ n29614) = castQ (clsL false P29614 fK * (2 * 2)) := by
  rw [negQ_n]; exact cvalI 29614 (-29614) _ rfl
theorem em0 : sub ratR (negQ n29614) zeroQ = castQ (clsL true P29614 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-29614) 0 _ rfl
theorem emn : sub ratR (negQ n29614) n29614 = castQ (clsL true P29614 fK * (2 * 2)) := by
  rw [negQ_n]; exact cvalI (-29614) 29614 _ rfl

/-- **The torsion data of E_29614.** -/
def td29614 : TorData n29614 P29614 where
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

theorem chk_29614 : chkL P29614 = true := rfl
theorem pos_29614 : posL P29614 = true := rfl

theorem tK_ne' (b : List Bool) (h : tK = b) (h' : b = zL P29614) : False :=
  Bool.noConfusion (congrArg (fun l => l.headD false) (h.trans h'))

theorem h0n_29614 : ∀ T : Q, sub ratR zeroQ n29614 ≠ ratR.mul T T :=
  nonsq_of P29614 chk_29614 pos_29614 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ e0n

theorem hn0_29614 : ∀ T : Q, sub ratR n29614 zeroQ ≠ ratR.mul T T :=
  nonsq_of P29614 chk_29614 pos_29614 false tK rfl 1 TransStep2.one_ne (fun _ h => tK_ne' tK rfl h) _ en0

theorem hm0_29614 : ∀ T : Q, sub ratR (negQ n29614) zeroQ ≠ ratR.mul T T :=
  nonsq_of P29614 chk_29614 pos_29614 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ em0

theorem tr29614 : TorRel n29614 P29614 td29614 where
  r01a := rfl
  r01b := rfl
  r02a := rfl
  r02b := rfl
  r12a := rfl
  r12b := rfl

theorem n_ne : n29614 ≠ zeroQ :=
  normQ_ne_zero one_pos' (fun h => Nat.noConfusion (Int.ofNat.inj h))

theorem H29614 : Hyp n29614 P29614 td29614 :=
  ⟨chk_29614, pos_29614, tr29614, n_ne, h0n_29614, hn0_29614, hm0_29614⟩

end Tor29614

#print axioms Tor29614.negQ_n
#print axioms Tor29614.e0n
#print axioms Tor29614.e0m
#print axioms Tor29614.en0
#print axioms Tor29614.enm
#print axioms Tor29614.em0
#print axioms Tor29614.emn
#print axioms Tor29614.chk_29614
#print axioms Tor29614.pos_29614
#print axioms Tor29614.tK_ne'
#print axioms Tor29614.h0n_29614
#print axioms Tor29614.hn0_29614
#print axioms Tor29614.hm0_29614
#print axioms Tor29614.tr29614
#print axioms Tor29614.n_ne
#print axioms Tor29614.H29614

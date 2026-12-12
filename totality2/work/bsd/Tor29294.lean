/-
  bsd/Tor29294.lean — T39 (goal G289f-4h-5g, first piece): the torsion data StepN.TorData, the relations
  PtClsN2.TorRel and the hypotheses Rank3FinalN.Hyp for E_n, n = 29294, ps = [2, 97, 151] (as bsd/TorGen,
  bsd/TorGen2 for n = 42486), all by rfl.
    td29294, tr29294, h0n_29294, hn0_29294, hm0_29294, H29294
  Lean 4 core plus bsd/TorGen, bsd/Rank3FinalN, bsd/QModelZ.
-/
import bsd.TorGen
import bsd.Rank3FinalN
import bsd.QModelZ

namespace Tor29294
open DetChain LibRing LibRat LibInt QModel QCls B5S SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN QModelZ TorGen

def n29294 : Q := nz 29294
def tK : List Bool := [true, true, true]
def fK : List Bool := [false, true, true]
def P29294 : List Nat := [2, 97, 151]

theorem negQ_n : negQ n29294 = normQ (-29294) 1 one_pos' := negQ_nz 29294

theorem e0n : sub ratR zeroQ n29294 = castQ (clsL true P29294 tK * (1 * 1)) := cvalI 0 29294 _ rfl
theorem e0m : sub ratR zeroQ (negQ n29294) = castQ (clsL false P29294 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 0 (-29294) _ rfl
theorem en0 : sub ratR n29294 zeroQ = castQ (clsL false P29294 tK * (1 * 1)) := cvalI 29294 0 _ rfl
theorem enm : sub ratR n29294 (negQ n29294) = castQ (clsL false P29294 fK * (2 * 2)) := by
  rw [negQ_n]; exact cvalI 29294 (-29294) _ rfl
theorem em0 : sub ratR (negQ n29294) zeroQ = castQ (clsL true P29294 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-29294) 0 _ rfl
theorem emn : sub ratR (negQ n29294) n29294 = castQ (clsL true P29294 fK * (2 * 2)) := by
  rw [negQ_n]; exact cvalI (-29294) 29294 _ rfl

/-- **The torsion data of E_29294.** -/
def td29294 : TorData n29294 P29294 where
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

theorem chk_29294 : chkL P29294 = true := rfl
theorem pos_29294 : posL P29294 = true := rfl

theorem tK_ne' (b : List Bool) (h : tK = b) (h' : b = zL P29294) : False :=
  Bool.noConfusion (congrArg (fun l => l.headD false) (h.trans h'))

theorem h0n_29294 : ∀ T : Q, sub ratR zeroQ n29294 ≠ ratR.mul T T :=
  nonsq_of P29294 chk_29294 pos_29294 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ e0n

theorem hn0_29294 : ∀ T : Q, sub ratR n29294 zeroQ ≠ ratR.mul T T :=
  nonsq_of P29294 chk_29294 pos_29294 false tK rfl 1 TransStep2.one_ne (fun _ h => tK_ne' tK rfl h) _ en0

theorem hm0_29294 : ∀ T : Q, sub ratR (negQ n29294) zeroQ ≠ ratR.mul T T :=
  nonsq_of P29294 chk_29294 pos_29294 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ em0

theorem tr29294 : TorRel n29294 P29294 td29294 where
  r01a := rfl
  r01b := rfl
  r02a := rfl
  r02b := rfl
  r12a := rfl
  r12b := rfl

theorem n_ne : n29294 ≠ zeroQ :=
  normQ_ne_zero one_pos' (fun h => Nat.noConfusion (Int.ofNat.inj h))

theorem H29294 : Hyp n29294 P29294 td29294 :=
  ⟨chk_29294, pos_29294, tr29294, n_ne, h0n_29294, hn0_29294, hm0_29294⟩

end Tor29294

#print axioms Tor29294.negQ_n
#print axioms Tor29294.e0n
#print axioms Tor29294.e0m
#print axioms Tor29294.en0
#print axioms Tor29294.enm
#print axioms Tor29294.em0
#print axioms Tor29294.emn
#print axioms Tor29294.chk_29294
#print axioms Tor29294.pos_29294
#print axioms Tor29294.tK_ne'
#print axioms Tor29294.h0n_29294
#print axioms Tor29294.hn0_29294
#print axioms Tor29294.hm0_29294
#print axioms Tor29294.tr29294
#print axioms Tor29294.n_ne
#print axioms Tor29294.H29294

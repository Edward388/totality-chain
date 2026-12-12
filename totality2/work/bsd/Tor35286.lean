/-
  bsd/Tor35286.lean — T39 (goal G289f-4h-5g, first piece): the torsion data StepN.TorData, the relations
  PtClsN2.TorRel and the hypotheses Rank3FinalN.Hyp for E_n, n = 35286, ps = [2, 3, 5881] (as bsd/TorGen,
  bsd/TorGen2 for n = 42486), all by rfl.
    td35286, tr35286, h0n_35286, hn0_35286, hm0_35286, H35286
  Lean 4 core plus bsd/TorGen, bsd/Rank3FinalN, bsd/QModelZ.
-/
import bsd.TorGen
import bsd.Rank3FinalN
import bsd.QModelZ

namespace Tor35286
open DetChain LibRing LibRat LibInt QModel QCls B5S SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN QModelZ TorGen

def n35286 : Q := nz 35286
def tK : List Bool := [true, true, true]
def fK : List Bool := [false, true, true]
def P35286 : List Nat := [2, 3, 5881]

theorem negQ_n : negQ n35286 = normQ (-35286) 1 one_pos' := negQ_nz 35286

theorem e0n : sub ratR zeroQ n35286 = castQ (clsL true P35286 tK * (1 * 1)) := cvalI 0 35286 _ rfl
theorem e0m : sub ratR zeroQ (negQ n35286) = castQ (clsL false P35286 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 0 (-35286) _ rfl
theorem en0 : sub ratR n35286 zeroQ = castQ (clsL false P35286 tK * (1 * 1)) := cvalI 35286 0 _ rfl
theorem enm : sub ratR n35286 (negQ n35286) = castQ (clsL false P35286 fK * (2 * 2)) := by
  rw [negQ_n]; exact cvalI 35286 (-35286) _ rfl
theorem em0 : sub ratR (negQ n35286) zeroQ = castQ (clsL true P35286 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-35286) 0 _ rfl
theorem emn : sub ratR (negQ n35286) n35286 = castQ (clsL true P35286 fK * (2 * 2)) := by
  rw [negQ_n]; exact cvalI (-35286) 35286 _ rfl

/-- **The torsion data of E_35286.** -/
def td35286 : TorData n35286 P35286 where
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

theorem chk_35286 : chkL P35286 = true := rfl
theorem pos_35286 : posL P35286 = true := rfl

theorem tK_ne' (b : List Bool) (h : tK = b) (h' : b = zL P35286) : False :=
  Bool.noConfusion (congrArg (fun l => l.headD false) (h.trans h'))

theorem h0n_35286 : ∀ T : Q, sub ratR zeroQ n35286 ≠ ratR.mul T T :=
  nonsq_of P35286 chk_35286 pos_35286 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ e0n

theorem hn0_35286 : ∀ T : Q, sub ratR n35286 zeroQ ≠ ratR.mul T T :=
  nonsq_of P35286 chk_35286 pos_35286 false tK rfl 1 TransStep2.one_ne (fun _ h => tK_ne' tK rfl h) _ en0

theorem hm0_35286 : ∀ T : Q, sub ratR (negQ n35286) zeroQ ≠ ratR.mul T T :=
  nonsq_of P35286 chk_35286 pos_35286 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ em0

theorem tr35286 : TorRel n35286 P35286 td35286 where
  r01a := rfl
  r01b := rfl
  r02a := rfl
  r02b := rfl
  r12a := rfl
  r12b := rfl

theorem n_ne : n35286 ≠ zeroQ :=
  normQ_ne_zero one_pos' (fun h => Nat.noConfusion (Int.ofNat.inj h))

theorem H35286 : Hyp n35286 P35286 td35286 :=
  ⟨chk_35286, pos_35286, tr35286, n_ne, h0n_35286, hn0_35286, hm0_35286⟩

end Tor35286

#print axioms Tor35286.negQ_n
#print axioms Tor35286.e0n
#print axioms Tor35286.e0m
#print axioms Tor35286.en0
#print axioms Tor35286.enm
#print axioms Tor35286.em0
#print axioms Tor35286.emn
#print axioms Tor35286.chk_35286
#print axioms Tor35286.pos_35286
#print axioms Tor35286.tK_ne'
#print axioms Tor35286.h0n_35286
#print axioms Tor35286.hn0_35286
#print axioms Tor35286.hm0_35286
#print axioms Tor35286.tr35286
#print axioms Tor35286.n_ne
#print axioms Tor35286.H35286

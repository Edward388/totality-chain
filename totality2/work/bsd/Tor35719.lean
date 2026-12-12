/-
  bsd/Tor35719.lean — T39 (goal G289f-4h-5g, first piece): the torsion data StepN.TorData, the relations
  PtClsN2.TorRel and the hypotheses Rank3FinalN.Hyp for E_n, n = 35719, ps = [2, 23, 1553] (as bsd/TorGen,
  bsd/TorGen2 for n = 42486), all by rfl.
    td35719, tr35719, h0n_35719, hn0_35719, hm0_35719, H35719
  Lean 4 core plus bsd/TorGen, bsd/Rank3FinalN, bsd/QModelZ.
-/
import bsd.TorGen
import bsd.Rank3FinalN
import bsd.QModelZ

namespace Tor35719
open DetChain LibRing LibRat LibInt QModel QCls B5S SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN QModelZ TorGen

def n35719 : Q := nz 35719
def tK : List Bool := [false, true, true]
def fK : List Bool := [true, true, true]
def P35719 : List Nat := [2, 23, 1553]

theorem negQ_n : negQ n35719 = normQ (-35719) 1 one_pos' := negQ_nz 35719

theorem e0n : sub ratR zeroQ n35719 = castQ (clsL true P35719 tK * (1 * 1)) := cvalI 0 35719 _ rfl
theorem e0m : sub ratR zeroQ (negQ n35719) = castQ (clsL false P35719 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 0 (-35719) _ rfl
theorem en0 : sub ratR n35719 zeroQ = castQ (clsL false P35719 tK * (1 * 1)) := cvalI 35719 0 _ rfl
theorem enm : sub ratR n35719 (negQ n35719) = castQ (clsL false P35719 fK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 35719 (-35719) _ rfl
theorem em0 : sub ratR (negQ n35719) zeroQ = castQ (clsL true P35719 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-35719) 0 _ rfl
theorem emn : sub ratR (negQ n35719) n35719 = castQ (clsL true P35719 fK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-35719) 35719 _ rfl

/-- **The torsion data of E_35719.** -/
def td35719 : TorData n35719 P35719 where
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

theorem chk_35719 : chkL P35719 = true := rfl
theorem pos_35719 : posL P35719 = true := rfl

theorem tK_ne' (b : List Bool) (h : tK = b) (h' : b = zL P35719) : False :=
  Bool.noConfusion (congrArg (fun l => l.tail.headD false) (h.trans h'))

theorem h0n_35719 : ∀ T : Q, sub ratR zeroQ n35719 ≠ ratR.mul T T :=
  nonsq_of P35719 chk_35719 pos_35719 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ e0n

theorem hn0_35719 : ∀ T : Q, sub ratR n35719 zeroQ ≠ ratR.mul T T :=
  nonsq_of P35719 chk_35719 pos_35719 false tK rfl 1 TransStep2.one_ne (fun _ h => tK_ne' tK rfl h) _ en0

theorem hm0_35719 : ∀ T : Q, sub ratR (negQ n35719) zeroQ ≠ ratR.mul T T :=
  nonsq_of P35719 chk_35719 pos_35719 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ em0

theorem tr35719 : TorRel n35719 P35719 td35719 where
  r01a := rfl
  r01b := rfl
  r02a := rfl
  r02b := rfl
  r12a := rfl
  r12b := rfl

theorem n_ne : n35719 ≠ zeroQ :=
  normQ_ne_zero one_pos' (fun h => Nat.noConfusion (Int.ofNat.inj h))

theorem H35719 : Hyp n35719 P35719 td35719 :=
  ⟨chk_35719, pos_35719, tr35719, n_ne, h0n_35719, hn0_35719, hm0_35719⟩

end Tor35719

#print axioms Tor35719.negQ_n
#print axioms Tor35719.e0n
#print axioms Tor35719.e0m
#print axioms Tor35719.en0
#print axioms Tor35719.enm
#print axioms Tor35719.em0
#print axioms Tor35719.emn
#print axioms Tor35719.chk_35719
#print axioms Tor35719.pos_35719
#print axioms Tor35719.tK_ne'
#print axioms Tor35719.h0n_35719
#print axioms Tor35719.hn0_35719
#print axioms Tor35719.hm0_35719
#print axioms Tor35719.tr35719
#print axioms Tor35719.n_ne
#print axioms Tor35719.H35719

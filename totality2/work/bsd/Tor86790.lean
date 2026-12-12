/-
  bsd/Tor86790.lean — T39 (goal G289f-4h-5g, first piece): the torsion data StepN.TorData, the relations
  PtClsN2.TorRel and the hypotheses Rank3FinalN.Hyp for E_n, n = 86790, ps = [2, 3, 5, 11, 263] (as bsd/TorGen,
  bsd/TorGen2 for n = 42486), all by rfl.
    td86790, tr86790, h0n_86790, hn0_86790, hm0_86790, H86790
  Lean 4 core plus bsd/TorGen, bsd/Rank3FinalN, bsd/QModelZ.
-/
import bsd.TorGen
import bsd.Rank3FinalN
import bsd.QModelZ

namespace Tor86790
open DetChain LibRing LibRat LibInt QModel QCls B5S SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN QModelZ TorGen

def n86790 : Q := nz 86790
def tK : List Bool := [true, true, true, true, true]
def fK : List Bool := [false, true, true, true, true]
def P86790 : List Nat := [2, 3, 5, 11, 263]

theorem negQ_n : negQ n86790 = normQ (-86790) 1 one_pos' := negQ_nz 86790

theorem e0n : sub ratR zeroQ n86790 = castQ (clsL true P86790 tK * (1 * 1)) := cvalI 0 86790 _ rfl
theorem e0m : sub ratR zeroQ (negQ n86790) = castQ (clsL false P86790 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 0 (-86790) _ rfl
theorem en0 : sub ratR n86790 zeroQ = castQ (clsL false P86790 tK * (1 * 1)) := cvalI 86790 0 _ rfl
theorem enm : sub ratR n86790 (negQ n86790) = castQ (clsL false P86790 fK * (2 * 2)) := by
  rw [negQ_n]; exact cvalI 86790 (-86790) _ rfl
theorem em0 : sub ratR (negQ n86790) zeroQ = castQ (clsL true P86790 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-86790) 0 _ rfl
theorem emn : sub ratR (negQ n86790) n86790 = castQ (clsL true P86790 fK * (2 * 2)) := by
  rw [negQ_n]; exact cvalI (-86790) 86790 _ rfl

/-- **The torsion data of E_86790.** -/
def td86790 : TorData n86790 P86790 where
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

theorem chk_86790 : chkL P86790 = true := rfl
theorem pos_86790 : posL P86790 = true := rfl

theorem tK_ne' (b : List Bool) (h : tK = b) (h' : b = zL P86790) : False :=
  Bool.noConfusion (congrArg (fun l => l.headD false) (h.trans h'))

theorem h0n_86790 : ∀ T : Q, sub ratR zeroQ n86790 ≠ ratR.mul T T :=
  nonsq_of P86790 chk_86790 pos_86790 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ e0n

theorem hn0_86790 : ∀ T : Q, sub ratR n86790 zeroQ ≠ ratR.mul T T :=
  nonsq_of P86790 chk_86790 pos_86790 false tK rfl 1 TransStep2.one_ne (fun _ h => tK_ne' tK rfl h) _ en0

theorem hm0_86790 : ∀ T : Q, sub ratR (negQ n86790) zeroQ ≠ ratR.mul T T :=
  nonsq_of P86790 chk_86790 pos_86790 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ em0

theorem tr86790 : TorRel n86790 P86790 td86790 where
  r01a := rfl
  r01b := rfl
  r02a := rfl
  r02b := rfl
  r12a := rfl
  r12b := rfl

theorem n_ne : n86790 ≠ zeroQ :=
  normQ_ne_zero one_pos' (fun h => Nat.noConfusion (Int.ofNat.inj h))

theorem H86790 : Hyp n86790 P86790 td86790 :=
  ⟨chk_86790, pos_86790, tr86790, n_ne, h0n_86790, hn0_86790, hm0_86790⟩

end Tor86790

#print axioms Tor86790.negQ_n
#print axioms Tor86790.e0n
#print axioms Tor86790.e0m
#print axioms Tor86790.en0
#print axioms Tor86790.enm
#print axioms Tor86790.em0
#print axioms Tor86790.emn
#print axioms Tor86790.chk_86790
#print axioms Tor86790.pos_86790
#print axioms Tor86790.tK_ne'
#print axioms Tor86790.h0n_86790
#print axioms Tor86790.hn0_86790
#print axioms Tor86790.hm0_86790
#print axioms Tor86790.tr86790
#print axioms Tor86790.n_ne
#print axioms Tor86790.H86790

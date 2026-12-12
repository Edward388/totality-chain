/-
  bsd/Tor128030.lean — T39 (goal G289f-4h-5g, first piece): the torsion data StepN.TorData, the relations
  PtClsN2.TorRel and the hypotheses Rank3FinalN.Hyp for E_n, n = 128030, ps = [2, 5, 7, 31, 59] (as bsd/TorGen,
  bsd/TorGen2 for n = 42486), all by rfl.
    td128030, tr128030, h0n_128030, hn0_128030, hm0_128030, H128030
  Lean 4 core plus bsd/TorGen, bsd/Rank3FinalN, bsd/QModelZ.
-/
import bsd.TorGen
import bsd.Rank3FinalN
import bsd.QModelZ

namespace Tor128030
open DetChain LibRing LibRat LibInt QModel QCls B5S SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN QModelZ TorGen

def n128030 : Q := nz 128030
def tK : List Bool := [true, true, true, true, true]
def fK : List Bool := [false, true, true, true, true]
def P128030 : List Nat := [2, 5, 7, 31, 59]

theorem negQ_n : negQ n128030 = normQ (-128030) 1 one_pos' := negQ_nz 128030

theorem e0n : sub ratR zeroQ n128030 = castQ (clsL true P128030 tK * (1 * 1)) := cvalI 0 128030 _ rfl
theorem e0m : sub ratR zeroQ (negQ n128030) = castQ (clsL false P128030 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 0 (-128030) _ rfl
theorem en0 : sub ratR n128030 zeroQ = castQ (clsL false P128030 tK * (1 * 1)) := cvalI 128030 0 _ rfl
theorem enm : sub ratR n128030 (negQ n128030) = castQ (clsL false P128030 fK * (2 * 2)) := by
  rw [negQ_n]; exact cvalI 128030 (-128030) _ rfl
theorem em0 : sub ratR (negQ n128030) zeroQ = castQ (clsL true P128030 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-128030) 0 _ rfl
theorem emn : sub ratR (negQ n128030) n128030 = castQ (clsL true P128030 fK * (2 * 2)) := by
  rw [negQ_n]; exact cvalI (-128030) 128030 _ rfl

/-- **The torsion data of E_128030.** -/
def td128030 : TorData n128030 P128030 where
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

theorem chk_128030 : chkL P128030 = true := rfl
theorem pos_128030 : posL P128030 = true := rfl

theorem tK_ne' (b : List Bool) (h : tK = b) (h' : b = zL P128030) : False :=
  Bool.noConfusion (congrArg (fun l => l.headD false) (h.trans h'))

theorem h0n_128030 : ∀ T : Q, sub ratR zeroQ n128030 ≠ ratR.mul T T :=
  nonsq_of P128030 chk_128030 pos_128030 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ e0n

theorem hn0_128030 : ∀ T : Q, sub ratR n128030 zeroQ ≠ ratR.mul T T :=
  nonsq_of P128030 chk_128030 pos_128030 false tK rfl 1 TransStep2.one_ne (fun _ h => tK_ne' tK rfl h) _ en0

theorem hm0_128030 : ∀ T : Q, sub ratR (negQ n128030) zeroQ ≠ ratR.mul T T :=
  nonsq_of P128030 chk_128030 pos_128030 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ em0

theorem tr128030 : TorRel n128030 P128030 td128030 where
  r01a := rfl
  r01b := rfl
  r02a := rfl
  r02b := rfl
  r12a := rfl
  r12b := rfl

theorem n_ne : n128030 ≠ zeroQ :=
  normQ_ne_zero one_pos' (fun h => Nat.noConfusion (Int.ofNat.inj h))

theorem H128030 : Hyp n128030 P128030 td128030 :=
  ⟨chk_128030, pos_128030, tr128030, n_ne, h0n_128030, hn0_128030, hm0_128030⟩

end Tor128030

#print axioms Tor128030.negQ_n
#print axioms Tor128030.e0n
#print axioms Tor128030.e0m
#print axioms Tor128030.en0
#print axioms Tor128030.enm
#print axioms Tor128030.em0
#print axioms Tor128030.emn
#print axioms Tor128030.chk_128030
#print axioms Tor128030.pos_128030
#print axioms Tor128030.tK_ne'
#print axioms Tor128030.h0n_128030
#print axioms Tor128030.hn0_128030
#print axioms Tor128030.hm0_128030
#print axioms Tor128030.tr128030
#print axioms Tor128030.n_ne
#print axioms Tor128030.H128030

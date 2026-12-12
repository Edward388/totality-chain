/-
  bsd/Tor6286.lean — T39 (goal G289f-4h-5g, first piece): the torsion data StepN.TorData, the relations
  PtClsN2.TorRel and the hypotheses Rank3FinalN.Hyp for E_n, n = 6286, ps = [2, 7, 449] (as bsd/TorGen,
  bsd/TorGen2 for n = 42486), all by rfl.
    td6286, tr6286, h0n_6286, hn0_6286, hm0_6286, H6286
  Lean 4 core plus bsd/TorGen, bsd/Rank3FinalN, bsd/QModelZ.
-/
import bsd.TorGen
import bsd.Rank3FinalN
import bsd.QModelZ

namespace Tor6286
open DetChain LibRing LibRat LibInt QModel QCls B5S SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN QModelZ TorGen

def n6286 : Q := nz 6286
def tK : List Bool := [true, true, true]
def fK : List Bool := [false, true, true]
def P6286 : List Nat := [2, 7, 449]

theorem negQ_n : negQ n6286 = normQ (-6286) 1 one_pos' := negQ_nz 6286

theorem e0n : sub ratR zeroQ n6286 = castQ (clsL true P6286 tK * (1 * 1)) := cvalI 0 6286 _ rfl
theorem e0m : sub ratR zeroQ (negQ n6286) = castQ (clsL false P6286 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 0 (-6286) _ rfl
theorem en0 : sub ratR n6286 zeroQ = castQ (clsL false P6286 tK * (1 * 1)) := cvalI 6286 0 _ rfl
theorem enm : sub ratR n6286 (negQ n6286) = castQ (clsL false P6286 fK * (2 * 2)) := by
  rw [negQ_n]; exact cvalI 6286 (-6286) _ rfl
theorem em0 : sub ratR (negQ n6286) zeroQ = castQ (clsL true P6286 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-6286) 0 _ rfl
theorem emn : sub ratR (negQ n6286) n6286 = castQ (clsL true P6286 fK * (2 * 2)) := by
  rw [negQ_n]; exact cvalI (-6286) 6286 _ rfl

/-- **The torsion data of E_6286.** -/
def td6286 : TorData n6286 P6286 where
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

theorem chk_6286 : chkL P6286 = true := rfl
theorem pos_6286 : posL P6286 = true := rfl

theorem tK_ne' (b : List Bool) (h : tK = b) (h' : b = zL P6286) : False :=
  Bool.noConfusion (congrArg (fun l => l.headD false) (h.trans h'))

theorem h0n_6286 : ∀ T : Q, sub ratR zeroQ n6286 ≠ ratR.mul T T :=
  nonsq_of P6286 chk_6286 pos_6286 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ e0n

theorem hn0_6286 : ∀ T : Q, sub ratR n6286 zeroQ ≠ ratR.mul T T :=
  nonsq_of P6286 chk_6286 pos_6286 false tK rfl 1 TransStep2.one_ne (fun _ h => tK_ne' tK rfl h) _ en0

theorem hm0_6286 : ∀ T : Q, sub ratR (negQ n6286) zeroQ ≠ ratR.mul T T :=
  nonsq_of P6286 chk_6286 pos_6286 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ em0

theorem tr6286 : TorRel n6286 P6286 td6286 where
  r01a := rfl
  r01b := rfl
  r02a := rfl
  r02b := rfl
  r12a := rfl
  r12b := rfl

theorem n_ne : n6286 ≠ zeroQ :=
  normQ_ne_zero one_pos' (fun h => Nat.noConfusion (Int.ofNat.inj h))

theorem H6286 : Hyp n6286 P6286 td6286 :=
  ⟨chk_6286, pos_6286, tr6286, n_ne, h0n_6286, hn0_6286, hm0_6286⟩

end Tor6286

#print axioms Tor6286.negQ_n
#print axioms Tor6286.e0n
#print axioms Tor6286.e0m
#print axioms Tor6286.en0
#print axioms Tor6286.enm
#print axioms Tor6286.em0
#print axioms Tor6286.emn
#print axioms Tor6286.chk_6286
#print axioms Tor6286.pos_6286
#print axioms Tor6286.tK_ne'
#print axioms Tor6286.h0n_6286
#print axioms Tor6286.hn0_6286
#print axioms Tor6286.hm0_6286
#print axioms Tor6286.tr6286
#print axioms Tor6286.n_ne
#print axioms Tor6286.H6286

/-
  bsd/Tor68295.lean — T39 (goal G289f-4h-5g, first piece): the torsion data StepN.TorData, the relations
  PtClsN2.TorRel and the hypotheses Rank3FinalN.Hyp for E_n, n = 68295, ps = [2, 3, 5, 29, 157] (as bsd/TorGen,
  bsd/TorGen2 for n = 42486), all by rfl.
    td68295, tr68295, h0n_68295, hn0_68295, hm0_68295, H68295
  Lean 4 core plus bsd/TorGen, bsd/Rank3FinalN, bsd/QModelZ.
-/
import bsd.TorGen
import bsd.Rank3FinalN
import bsd.QModelZ

namespace Tor68295
open DetChain LibRing LibRat LibInt QModel QCls B5S SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN QModelZ TorGen

def n68295 : Q := nz 68295
def tK : List Bool := [false, true, true, true, true]
def fK : List Bool := [true, true, true, true, true]
def P68295 : List Nat := [2, 3, 5, 29, 157]

theorem negQ_n : negQ n68295 = normQ (-68295) 1 one_pos' := negQ_nz 68295

theorem e0n : sub ratR zeroQ n68295 = castQ (clsL true P68295 tK * (1 * 1)) := cvalI 0 68295 _ rfl
theorem e0m : sub ratR zeroQ (negQ n68295) = castQ (clsL false P68295 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 0 (-68295) _ rfl
theorem en0 : sub ratR n68295 zeroQ = castQ (clsL false P68295 tK * (1 * 1)) := cvalI 68295 0 _ rfl
theorem enm : sub ratR n68295 (negQ n68295) = castQ (clsL false P68295 fK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 68295 (-68295) _ rfl
theorem em0 : sub ratR (negQ n68295) zeroQ = castQ (clsL true P68295 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-68295) 0 _ rfl
theorem emn : sub ratR (negQ n68295) n68295 = castQ (clsL true P68295 fK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-68295) 68295 _ rfl

/-- **The torsion data of E_68295.** -/
def td68295 : TorData n68295 P68295 where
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

theorem chk_68295 : chkL P68295 = true := rfl
theorem pos_68295 : posL P68295 = true := rfl

theorem tK_ne' (b : List Bool) (h : tK = b) (h' : b = zL P68295) : False :=
  Bool.noConfusion (congrArg (fun l => l.tail.headD false) (h.trans h'))

theorem h0n_68295 : ∀ T : Q, sub ratR zeroQ n68295 ≠ ratR.mul T T :=
  nonsq_of P68295 chk_68295 pos_68295 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ e0n

theorem hn0_68295 : ∀ T : Q, sub ratR n68295 zeroQ ≠ ratR.mul T T :=
  nonsq_of P68295 chk_68295 pos_68295 false tK rfl 1 TransStep2.one_ne (fun _ h => tK_ne' tK rfl h) _ en0

theorem hm0_68295 : ∀ T : Q, sub ratR (negQ n68295) zeroQ ≠ ratR.mul T T :=
  nonsq_of P68295 chk_68295 pos_68295 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ em0

theorem tr68295 : TorRel n68295 P68295 td68295 where
  r01a := rfl
  r01b := rfl
  r02a := rfl
  r02b := rfl
  r12a := rfl
  r12b := rfl

theorem n_ne : n68295 ≠ zeroQ :=
  normQ_ne_zero one_pos' (fun h => Nat.noConfusion (Int.ofNat.inj h))

theorem H68295 : Hyp n68295 P68295 td68295 :=
  ⟨chk_68295, pos_68295, tr68295, n_ne, h0n_68295, hn0_68295, hm0_68295⟩

end Tor68295

#print axioms Tor68295.negQ_n
#print axioms Tor68295.e0n
#print axioms Tor68295.e0m
#print axioms Tor68295.en0
#print axioms Tor68295.enm
#print axioms Tor68295.em0
#print axioms Tor68295.emn
#print axioms Tor68295.chk_68295
#print axioms Tor68295.pos_68295
#print axioms Tor68295.tK_ne'
#print axioms Tor68295.h0n_68295
#print axioms Tor68295.hn0_68295
#print axioms Tor68295.hm0_68295
#print axioms Tor68295.tr68295
#print axioms Tor68295.n_ne
#print axioms Tor68295.H68295

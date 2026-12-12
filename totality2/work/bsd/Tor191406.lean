/-
  bsd/Tor191406.lean — T39 (goal G289f-4h-5g, first piece): the torsion data StepN.TorData, the relations
  PtClsN2.TorRel and the hypotheses Rank3FinalN.Hyp for E_n, n = 191406, ps = [2, 3, 19, 23, 73] (as bsd/TorGen,
  bsd/TorGen2 for n = 42486), all by rfl.
    td191406, tr191406, h0n_191406, hn0_191406, hm0_191406, H191406
  Lean 4 core plus bsd/TorGen, bsd/Rank3FinalN, bsd/QModelZ.
-/
import bsd.TorGen
import bsd.Rank3FinalN
import bsd.QModelZ

namespace Tor191406
open DetChain LibRing LibRat LibInt QModel QCls B5S SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN QModelZ TorGen

def n191406 : Q := nz 191406
def tK : List Bool := [true, true, true, true, true]
def fK : List Bool := [false, true, true, true, true]
def P191406 : List Nat := [2, 3, 19, 23, 73]

theorem negQ_n : negQ n191406 = normQ (-191406) 1 one_pos' := negQ_nz 191406

theorem e0n : sub ratR zeroQ n191406 = castQ (clsL true P191406 tK * (1 * 1)) := cvalI 0 191406 _ rfl
theorem e0m : sub ratR zeroQ (negQ n191406) = castQ (clsL false P191406 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 0 (-191406) _ rfl
theorem en0 : sub ratR n191406 zeroQ = castQ (clsL false P191406 tK * (1 * 1)) := cvalI 191406 0 _ rfl
theorem enm : sub ratR n191406 (negQ n191406) = castQ (clsL false P191406 fK * (2 * 2)) := by
  rw [negQ_n]; exact cvalI 191406 (-191406) _ rfl
theorem em0 : sub ratR (negQ n191406) zeroQ = castQ (clsL true P191406 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-191406) 0 _ rfl
theorem emn : sub ratR (negQ n191406) n191406 = castQ (clsL true P191406 fK * (2 * 2)) := by
  rw [negQ_n]; exact cvalI (-191406) 191406 _ rfl

/-- **The torsion data of E_191406.** -/
def td191406 : TorData n191406 P191406 where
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

theorem chk_191406 : chkL P191406 = true := rfl
theorem pos_191406 : posL P191406 = true := rfl

theorem tK_ne' (b : List Bool) (h : tK = b) (h' : b = zL P191406) : False :=
  Bool.noConfusion (congrArg (fun l => l.headD false) (h.trans h'))

theorem h0n_191406 : ∀ T : Q, sub ratR zeroQ n191406 ≠ ratR.mul T T :=
  nonsq_of P191406 chk_191406 pos_191406 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ e0n

theorem hn0_191406 : ∀ T : Q, sub ratR n191406 zeroQ ≠ ratR.mul T T :=
  nonsq_of P191406 chk_191406 pos_191406 false tK rfl 1 TransStep2.one_ne (fun _ h => tK_ne' tK rfl h) _ en0

theorem hm0_191406 : ∀ T : Q, sub ratR (negQ n191406) zeroQ ≠ ratR.mul T T :=
  nonsq_of P191406 chk_191406 pos_191406 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ em0

theorem tr191406 : TorRel n191406 P191406 td191406 where
  r01a := rfl
  r01b := rfl
  r02a := rfl
  r02b := rfl
  r12a := rfl
  r12b := rfl

theorem n_ne : n191406 ≠ zeroQ :=
  normQ_ne_zero one_pos' (fun h => Nat.noConfusion (Int.ofNat.inj h))

theorem H191406 : Hyp n191406 P191406 td191406 :=
  ⟨chk_191406, pos_191406, tr191406, n_ne, h0n_191406, hn0_191406, hm0_191406⟩

end Tor191406

#print axioms Tor191406.negQ_n
#print axioms Tor191406.e0n
#print axioms Tor191406.e0m
#print axioms Tor191406.en0
#print axioms Tor191406.enm
#print axioms Tor191406.em0
#print axioms Tor191406.emn
#print axioms Tor191406.chk_191406
#print axioms Tor191406.pos_191406
#print axioms Tor191406.tK_ne'
#print axioms Tor191406.h0n_191406
#print axioms Tor191406.hn0_191406
#print axioms Tor191406.hm0_191406
#print axioms Tor191406.tr191406
#print axioms Tor191406.n_ne
#print axioms Tor191406.H191406

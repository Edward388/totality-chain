/-
  bsd/Tor36366.lean — T39 (goal G289f-4h-5g, first piece): the torsion data StepN.TorData, the relations
  PtClsN2.TorRel and the hypotheses Rank3FinalN.Hyp for E_n, n = 36366, ps = [2, 3, 11, 19, 29] (as bsd/TorGen,
  bsd/TorGen2 for n = 42486), all by rfl.
    td36366, tr36366, h0n_36366, hn0_36366, hm0_36366, H36366
  Lean 4 core plus bsd/TorGen, bsd/Rank3FinalN, bsd/QModelZ.
-/
import bsd.TorGen
import bsd.Rank3FinalN
import bsd.QModelZ

namespace Tor36366
open DetChain LibRing LibRat LibInt QModel QCls B5S SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN QModelZ TorGen

def n36366 : Q := nz 36366
def tK : List Bool := [true, true, true, true, true]
def fK : List Bool := [false, true, true, true, true]
def P36366 : List Nat := [2, 3, 11, 19, 29]

theorem negQ_n : negQ n36366 = normQ (-36366) 1 one_pos' := negQ_nz 36366

theorem e0n : sub ratR zeroQ n36366 = castQ (clsL true P36366 tK * (1 * 1)) := cvalI 0 36366 _ rfl
theorem e0m : sub ratR zeroQ (negQ n36366) = castQ (clsL false P36366 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 0 (-36366) _ rfl
theorem en0 : sub ratR n36366 zeroQ = castQ (clsL false P36366 tK * (1 * 1)) := cvalI 36366 0 _ rfl
theorem enm : sub ratR n36366 (negQ n36366) = castQ (clsL false P36366 fK * (2 * 2)) := by
  rw [negQ_n]; exact cvalI 36366 (-36366) _ rfl
theorem em0 : sub ratR (negQ n36366) zeroQ = castQ (clsL true P36366 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-36366) 0 _ rfl
theorem emn : sub ratR (negQ n36366) n36366 = castQ (clsL true P36366 fK * (2 * 2)) := by
  rw [negQ_n]; exact cvalI (-36366) 36366 _ rfl

/-- **The torsion data of E_36366.** -/
def td36366 : TorData n36366 P36366 where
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

theorem chk_36366 : chkL P36366 = true := rfl
theorem pos_36366 : posL P36366 = true := rfl

theorem tK_ne' (b : List Bool) (h : tK = b) (h' : b = zL P36366) : False :=
  Bool.noConfusion (congrArg (fun l => l.headD false) (h.trans h'))

theorem h0n_36366 : ∀ T : Q, sub ratR zeroQ n36366 ≠ ratR.mul T T :=
  nonsq_of P36366 chk_36366 pos_36366 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ e0n

theorem hn0_36366 : ∀ T : Q, sub ratR n36366 zeroQ ≠ ratR.mul T T :=
  nonsq_of P36366 chk_36366 pos_36366 false tK rfl 1 TransStep2.one_ne (fun _ h => tK_ne' tK rfl h) _ en0

theorem hm0_36366 : ∀ T : Q, sub ratR (negQ n36366) zeroQ ≠ ratR.mul T T :=
  nonsq_of P36366 chk_36366 pos_36366 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ em0

theorem tr36366 : TorRel n36366 P36366 td36366 where
  r01a := rfl
  r01b := rfl
  r02a := rfl
  r02b := rfl
  r12a := rfl
  r12b := rfl

theorem n_ne : n36366 ≠ zeroQ :=
  normQ_ne_zero one_pos' (fun h => Nat.noConfusion (Int.ofNat.inj h))

theorem H36366 : Hyp n36366 P36366 td36366 :=
  ⟨chk_36366, pos_36366, tr36366, n_ne, h0n_36366, hn0_36366, hm0_36366⟩

end Tor36366

#print axioms Tor36366.negQ_n
#print axioms Tor36366.e0n
#print axioms Tor36366.e0m
#print axioms Tor36366.en0
#print axioms Tor36366.enm
#print axioms Tor36366.em0
#print axioms Tor36366.emn
#print axioms Tor36366.chk_36366
#print axioms Tor36366.pos_36366
#print axioms Tor36366.tK_ne'
#print axioms Tor36366.h0n_36366
#print axioms Tor36366.hn0_36366
#print axioms Tor36366.hm0_36366
#print axioms Tor36366.tr36366
#print axioms Tor36366.n_ne
#print axioms Tor36366.H36366

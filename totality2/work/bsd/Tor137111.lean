/-
  bsd/Tor137111.lean — T39 (goal G289f-4h-5g, first piece): the torsion data StepN.TorData, the relations
  PtClsN2.TorRel and the hypotheses Rank3FinalN.Hyp for E_n, n = 137111, ps = [2, 13, 53, 199] (as bsd/TorGen,
  bsd/TorGen2 for n = 42486), all by rfl.
    td137111, tr137111, h0n_137111, hn0_137111, hm0_137111, H137111
  Lean 4 core plus bsd/TorGen, bsd/Rank3FinalN, bsd/QModelZ.
-/
import bsd.TorGen
import bsd.Rank3FinalN
import bsd.QModelZ

namespace Tor137111
open DetChain LibRing LibRat LibInt QModel QCls B5S SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN QModelZ TorGen

def n137111 : Q := nz 137111
def tK : List Bool := [false, true, true, true]
def fK : List Bool := [true, true, true, true]
def P137111 : List Nat := [2, 13, 53, 199]

theorem negQ_n : negQ n137111 = normQ (-137111) 1 one_pos' := negQ_nz 137111

theorem e0n : sub ratR zeroQ n137111 = castQ (clsL true P137111 tK * (1 * 1)) := cvalI 0 137111 _ rfl
theorem e0m : sub ratR zeroQ (negQ n137111) = castQ (clsL false P137111 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 0 (-137111) _ rfl
theorem en0 : sub ratR n137111 zeroQ = castQ (clsL false P137111 tK * (1 * 1)) := cvalI 137111 0 _ rfl
theorem enm : sub ratR n137111 (negQ n137111) = castQ (clsL false P137111 fK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 137111 (-137111) _ rfl
theorem em0 : sub ratR (negQ n137111) zeroQ = castQ (clsL true P137111 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-137111) 0 _ rfl
theorem emn : sub ratR (negQ n137111) n137111 = castQ (clsL true P137111 fK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-137111) 137111 _ rfl

/-- **The torsion data of E_137111.** -/
def td137111 : TorData n137111 P137111 where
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

theorem chk_137111 : chkL P137111 = true := rfl
theorem pos_137111 : posL P137111 = true := rfl

theorem tK_ne' (b : List Bool) (h : tK = b) (h' : b = zL P137111) : False :=
  Bool.noConfusion (congrArg (fun l => l.tail.headD false) (h.trans h'))

theorem h0n_137111 : ∀ T : Q, sub ratR zeroQ n137111 ≠ ratR.mul T T :=
  nonsq_of P137111 chk_137111 pos_137111 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ e0n

theorem hn0_137111 : ∀ T : Q, sub ratR n137111 zeroQ ≠ ratR.mul T T :=
  nonsq_of P137111 chk_137111 pos_137111 false tK rfl 1 TransStep2.one_ne (fun _ h => tK_ne' tK rfl h) _ en0

theorem hm0_137111 : ∀ T : Q, sub ratR (negQ n137111) zeroQ ≠ ratR.mul T T :=
  nonsq_of P137111 chk_137111 pos_137111 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ em0

theorem tr137111 : TorRel n137111 P137111 td137111 where
  r01a := rfl
  r01b := rfl
  r02a := rfl
  r02b := rfl
  r12a := rfl
  r12b := rfl

theorem n_ne : n137111 ≠ zeroQ :=
  normQ_ne_zero one_pos' (fun h => Nat.noConfusion (Int.ofNat.inj h))

theorem H137111 : Hyp n137111 P137111 td137111 :=
  ⟨chk_137111, pos_137111, tr137111, n_ne, h0n_137111, hn0_137111, hm0_137111⟩

end Tor137111

#print axioms Tor137111.negQ_n
#print axioms Tor137111.e0n
#print axioms Tor137111.e0m
#print axioms Tor137111.en0
#print axioms Tor137111.enm
#print axioms Tor137111.em0
#print axioms Tor137111.emn
#print axioms Tor137111.chk_137111
#print axioms Tor137111.pos_137111
#print axioms Tor137111.tK_ne'
#print axioms Tor137111.h0n_137111
#print axioms Tor137111.hn0_137111
#print axioms Tor137111.hm0_137111
#print axioms Tor137111.tr137111
#print axioms Tor137111.n_ne
#print axioms Tor137111.H137111

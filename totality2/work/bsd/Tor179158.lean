/-
  bsd/Tor179158.lean — T39 (goal G289f-4h-5g, first piece): the torsion data StepN.TorData, the relations
  PtClsN2.TorRel and the hypotheses Rank3FinalN.Hyp for E_n, n = 179158, ps = [2, 7, 67, 191] (as bsd/TorGen,
  bsd/TorGen2 for n = 42486), all by rfl.
    td179158, tr179158, h0n_179158, hn0_179158, hm0_179158, H179158
  Lean 4 core plus bsd/TorGen, bsd/Rank3FinalN, bsd/QModelZ.
-/
import bsd.TorGen
import bsd.Rank3FinalN
import bsd.QModelZ

namespace Tor179158
open DetChain LibRing LibRat LibInt QModel QCls B5S SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN QModelZ TorGen

def n179158 : Q := nz 179158
def tK : List Bool := [true, true, true, true]
def fK : List Bool := [false, true, true, true]
def P179158 : List Nat := [2, 7, 67, 191]

theorem negQ_n : negQ n179158 = normQ (-179158) 1 one_pos' := negQ_nz 179158

theorem e0n : sub ratR zeroQ n179158 = castQ (clsL true P179158 tK * (1 * 1)) := cvalI 0 179158 _ rfl
theorem e0m : sub ratR zeroQ (negQ n179158) = castQ (clsL false P179158 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 0 (-179158) _ rfl
theorem en0 : sub ratR n179158 zeroQ = castQ (clsL false P179158 tK * (1 * 1)) := cvalI 179158 0 _ rfl
theorem enm : sub ratR n179158 (negQ n179158) = castQ (clsL false P179158 fK * (2 * 2)) := by
  rw [negQ_n]; exact cvalI 179158 (-179158) _ rfl
theorem em0 : sub ratR (negQ n179158) zeroQ = castQ (clsL true P179158 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-179158) 0 _ rfl
theorem emn : sub ratR (negQ n179158) n179158 = castQ (clsL true P179158 fK * (2 * 2)) := by
  rw [negQ_n]; exact cvalI (-179158) 179158 _ rfl

/-- **The torsion data of E_179158.** -/
def td179158 : TorData n179158 P179158 where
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

theorem chk_179158 : chkL P179158 = true := rfl
theorem pos_179158 : posL P179158 = true := rfl

theorem tK_ne' (b : List Bool) (h : tK = b) (h' : b = zL P179158) : False :=
  Bool.noConfusion (congrArg (fun l => l.headD false) (h.trans h'))

theorem h0n_179158 : ∀ T : Q, sub ratR zeroQ n179158 ≠ ratR.mul T T :=
  nonsq_of P179158 chk_179158 pos_179158 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ e0n

theorem hn0_179158 : ∀ T : Q, sub ratR n179158 zeroQ ≠ ratR.mul T T :=
  nonsq_of P179158 chk_179158 pos_179158 false tK rfl 1 TransStep2.one_ne (fun _ h => tK_ne' tK rfl h) _ en0

theorem hm0_179158 : ∀ T : Q, sub ratR (negQ n179158) zeroQ ≠ ratR.mul T T :=
  nonsq_of P179158 chk_179158 pos_179158 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ em0

theorem tr179158 : TorRel n179158 P179158 td179158 where
  r01a := rfl
  r01b := rfl
  r02a := rfl
  r02b := rfl
  r12a := rfl
  r12b := rfl

theorem n_ne : n179158 ≠ zeroQ :=
  normQ_ne_zero one_pos' (fun h => Nat.noConfusion (Int.ofNat.inj h))

theorem H179158 : Hyp n179158 P179158 td179158 :=
  ⟨chk_179158, pos_179158, tr179158, n_ne, h0n_179158, hn0_179158, hm0_179158⟩

end Tor179158

#print axioms Tor179158.negQ_n
#print axioms Tor179158.e0n
#print axioms Tor179158.e0m
#print axioms Tor179158.en0
#print axioms Tor179158.enm
#print axioms Tor179158.em0
#print axioms Tor179158.emn
#print axioms Tor179158.chk_179158
#print axioms Tor179158.pos_179158
#print axioms Tor179158.tK_ne'
#print axioms Tor179158.h0n_179158
#print axioms Tor179158.hn0_179158
#print axioms Tor179158.hm0_179158
#print axioms Tor179158.tr179158
#print axioms Tor179158.n_ne
#print axioms Tor179158.H179158

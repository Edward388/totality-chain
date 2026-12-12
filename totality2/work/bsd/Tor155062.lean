/-
  bsd/Tor155062.lean — T39 (goal G289f-4h-5g, first piece): the torsion data StepN.TorData, the relations
  PtClsN2.TorRel and the hypotheses Rank3FinalN.Hyp for E_n, n = 155062, ps = [2, 31, 41, 61] (as bsd/TorGen,
  bsd/TorGen2 for n = 42486), all by rfl.
    td155062, tr155062, h0n_155062, hn0_155062, hm0_155062, H155062
  Lean 4 core plus bsd/TorGen, bsd/Rank3FinalN, bsd/QModelZ.
-/
import bsd.TorGen
import bsd.Rank3FinalN
import bsd.QModelZ

namespace Tor155062
open DetChain LibRing LibRat LibInt QModel QCls B5S SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN QModelZ TorGen

def n155062 : Q := nz 155062
def tK : List Bool := [true, true, true, true]
def fK : List Bool := [false, true, true, true]
def P155062 : List Nat := [2, 31, 41, 61]

theorem negQ_n : negQ n155062 = normQ (-155062) 1 one_pos' := negQ_nz 155062

theorem e0n : sub ratR zeroQ n155062 = castQ (clsL true P155062 tK * (1 * 1)) := cvalI 0 155062 _ rfl
theorem e0m : sub ratR zeroQ (negQ n155062) = castQ (clsL false P155062 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 0 (-155062) _ rfl
theorem en0 : sub ratR n155062 zeroQ = castQ (clsL false P155062 tK * (1 * 1)) := cvalI 155062 0 _ rfl
theorem enm : sub ratR n155062 (negQ n155062) = castQ (clsL false P155062 fK * (2 * 2)) := by
  rw [negQ_n]; exact cvalI 155062 (-155062) _ rfl
theorem em0 : sub ratR (negQ n155062) zeroQ = castQ (clsL true P155062 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-155062) 0 _ rfl
theorem emn : sub ratR (negQ n155062) n155062 = castQ (clsL true P155062 fK * (2 * 2)) := by
  rw [negQ_n]; exact cvalI (-155062) 155062 _ rfl

/-- **The torsion data of E_155062.** -/
def td155062 : TorData n155062 P155062 where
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

theorem chk_155062 : chkL P155062 = true := rfl
theorem pos_155062 : posL P155062 = true := rfl

theorem tK_ne' (b : List Bool) (h : tK = b) (h' : b = zL P155062) : False :=
  Bool.noConfusion (congrArg (fun l => l.headD false) (h.trans h'))

theorem h0n_155062 : ∀ T : Q, sub ratR zeroQ n155062 ≠ ratR.mul T T :=
  nonsq_of P155062 chk_155062 pos_155062 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ e0n

theorem hn0_155062 : ∀ T : Q, sub ratR n155062 zeroQ ≠ ratR.mul T T :=
  nonsq_of P155062 chk_155062 pos_155062 false tK rfl 1 TransStep2.one_ne (fun _ h => tK_ne' tK rfl h) _ en0

theorem hm0_155062 : ∀ T : Q, sub ratR (negQ n155062) zeroQ ≠ ratR.mul T T :=
  nonsq_of P155062 chk_155062 pos_155062 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ em0

theorem tr155062 : TorRel n155062 P155062 td155062 where
  r01a := rfl
  r01b := rfl
  r02a := rfl
  r02b := rfl
  r12a := rfl
  r12b := rfl

theorem n_ne : n155062 ≠ zeroQ :=
  normQ_ne_zero one_pos' (fun h => Nat.noConfusion (Int.ofNat.inj h))

theorem H155062 : Hyp n155062 P155062 td155062 :=
  ⟨chk_155062, pos_155062, tr155062, n_ne, h0n_155062, hn0_155062, hm0_155062⟩

end Tor155062

#print axioms Tor155062.negQ_n
#print axioms Tor155062.e0n
#print axioms Tor155062.e0m
#print axioms Tor155062.en0
#print axioms Tor155062.enm
#print axioms Tor155062.em0
#print axioms Tor155062.emn
#print axioms Tor155062.chk_155062
#print axioms Tor155062.pos_155062
#print axioms Tor155062.tK_ne'
#print axioms Tor155062.h0n_155062
#print axioms Tor155062.hn0_155062
#print axioms Tor155062.hm0_155062
#print axioms Tor155062.tr155062
#print axioms Tor155062.n_ne
#print axioms Tor155062.H155062

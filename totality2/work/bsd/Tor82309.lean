/-
  bsd/Tor82309.lean — T39 (goal G289f-4h-5g, first piece): the torsion data StepN.TorData, the relations
  PtClsN2.TorRel and the hypotheses Rank3FinalN.Hyp for E_n, n = 82309, ps = [2, 53, 1553] (as bsd/TorGen,
  bsd/TorGen2 for n = 42486), all by rfl.
    td82309, tr82309, h0n_82309, hn0_82309, hm0_82309, H82309
  Lean 4 core plus bsd/TorGen, bsd/Rank3FinalN, bsd/QModelZ.
-/
import bsd.TorGen
import bsd.Rank3FinalN
import bsd.QModelZ

namespace Tor82309
open DetChain LibRing LibRat LibInt QModel QCls B5S SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN QModelZ TorGen

def n82309 : Q := nz 82309
def tK : List Bool := [false, true, true]
def fK : List Bool := [true, true, true]
def P82309 : List Nat := [2, 53, 1553]

theorem negQ_n : negQ n82309 = normQ (-82309) 1 one_pos' := negQ_nz 82309

theorem e0n : sub ratR zeroQ n82309 = castQ (clsL true P82309 tK * (1 * 1)) := cvalI 0 82309 _ rfl
theorem e0m : sub ratR zeroQ (negQ n82309) = castQ (clsL false P82309 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 0 (-82309) _ rfl
theorem en0 : sub ratR n82309 zeroQ = castQ (clsL false P82309 tK * (1 * 1)) := cvalI 82309 0 _ rfl
theorem enm : sub ratR n82309 (negQ n82309) = castQ (clsL false P82309 fK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 82309 (-82309) _ rfl
theorem em0 : sub ratR (negQ n82309) zeroQ = castQ (clsL true P82309 tK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-82309) 0 _ rfl
theorem emn : sub ratR (negQ n82309) n82309 = castQ (clsL true P82309 fK * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-82309) 82309 _ rfl

/-- **The torsion data of E_82309.** -/
def td82309 : TorData n82309 P82309 where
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

theorem chk_82309 : chkL P82309 = true := rfl
theorem pos_82309 : posL P82309 = true := rfl

theorem tK_ne' (b : List Bool) (h : tK = b) (h' : b = zL P82309) : False :=
  Bool.noConfusion (congrArg (fun l => l.tail.headD false) (h.trans h'))

theorem h0n_82309 : ∀ T : Q, sub ratR zeroQ n82309 ≠ ratR.mul T T :=
  nonsq_of P82309 chk_82309 pos_82309 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ e0n

theorem hn0_82309 : ∀ T : Q, sub ratR n82309 zeroQ ≠ ratR.mul T T :=
  nonsq_of P82309 chk_82309 pos_82309 false tK rfl 1 TransStep2.one_ne (fun _ h => tK_ne' tK rfl h) _ en0

theorem hm0_82309 : ∀ T : Q, sub ratR (negQ n82309) zeroQ ≠ ratR.mul T T :=
  nonsq_of P82309 chk_82309 pos_82309 true tK rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ em0

theorem tr82309 : TorRel n82309 P82309 td82309 where
  r01a := rfl
  r01b := rfl
  r02a := rfl
  r02b := rfl
  r12a := rfl
  r12b := rfl

theorem n_ne : n82309 ≠ zeroQ :=
  normQ_ne_zero one_pos' (fun h => Nat.noConfusion (Int.ofNat.inj h))

theorem H82309 : Hyp n82309 P82309 td82309 :=
  ⟨chk_82309, pos_82309, tr82309, n_ne, h0n_82309, hn0_82309, hm0_82309⟩

end Tor82309

#print axioms Tor82309.negQ_n
#print axioms Tor82309.e0n
#print axioms Tor82309.e0m
#print axioms Tor82309.en0
#print axioms Tor82309.enm
#print axioms Tor82309.em0
#print axioms Tor82309.emn
#print axioms Tor82309.chk_82309
#print axioms Tor82309.pos_82309
#print axioms Tor82309.tK_ne'
#print axioms Tor82309.h0n_82309
#print axioms Tor82309.hn0_82309
#print axioms Tor82309.hm0_82309
#print axioms Tor82309.tr82309
#print axioms Tor82309.n_ne
#print axioms Tor82309.H82309

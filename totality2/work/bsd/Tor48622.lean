/-
  bsd/Tor48622.lean — T39 (goal G289f-4h-5e, first piece): the torsion data StepN.TorData, the relations
  PtClsN2.TorRel and the hypotheses Rank3FinalN.Hyp for E_n, n = 48622, ps = [2, 7, 23, 151] (as bsd/TorGen,
  bsd/TorGen2 for n = 42486), all by rfl.
    td48622, tr48622, h0n_48622, hn0_48622, hm0_48622, H48622
  Lean 4 core plus bsd/TorGen, bsd/Rank3FinalN, bsd/QModelZ.
-/
import bsd.TorGen
import bsd.Rank3FinalN
import bsd.QModelZ

namespace Tor48622
open DetChain LibRing LibRat LibInt QModel QCls B5S SqUniqueL SqClassL TransStepL StepN DblClsN PtClsN PtClsN2 Rank3FinalN QModelZ TorGen

def n48622 : Q := nz 48622
def P48622 : List Nat := [2, 7, 23, 151]

theorem negQ_n : negQ n48622 = normQ (-48622) 1 one_pos' := negQ_nz 48622

theorem e0n : sub ratR zeroQ n48622 = castQ (clsL true P48622 tttt * (1 * 1)) := cvalI 0 48622 _ rfl
theorem e0m : sub ratR zeroQ (negQ n48622) = castQ (clsL false P48622 tttt * (1 * 1)) := by
  rw [negQ_n]; exact cvalI 0 (-48622) _ rfl
theorem en0 : sub ratR n48622 zeroQ = castQ (clsL false P48622 tttt * (1 * 1)) := cvalI 48622 0 _ rfl
theorem enm : sub ratR n48622 (negQ n48622) = castQ (clsL false P48622 fttt * (2 * 2)) := by
  rw [negQ_n]; exact cvalI 48622 (-48622) _ rfl
theorem em0 : sub ratR (negQ n48622) zeroQ = castQ (clsL true P48622 tttt * (1 * 1)) := by
  rw [negQ_n]; exact cvalI (-48622) 0 _ rfl
theorem emn : sub ratR (negQ n48622) n48622 = castQ (clsL true P48622 fttt * (2 * 2)) := by
  rw [negQ_n]; exact cvalI (-48622) 48622 _ rfl

/-- **The torsion data of E_48622.** -/
def td48622 : TorData n48622 P48622 where
  k0n := true
  b0n := tttt
  m0n := 1
  k0m := false
  b0m := tttt
  m0m := 1
  kn0 := false
  bn0 := tttt
  mn0 := 1
  knm := false
  bnm := fttt
  mnm := 2
  km0 := true
  bm0 := tttt
  mm0 := 1
  kmn := true
  bmn := fttt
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

theorem chk_48622 : chkL P48622 = true := rfl
theorem pos_48622 : posL P48622 = true := rfl

theorem tttt_ne' (b : List Bool) (h : tttt = b) (h' : b = zL P48622) : False :=
  Bool.noConfusion (congrArg (fun l => l.headD false) (h.trans h'))

theorem h0n_48622 : ∀ T : Q, sub ratR zeroQ n48622 ≠ ratR.mul T T :=
  nonsq_of P48622 chk_48622 pos_48622 true tttt rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ e0n

theorem hn0_48622 : ∀ T : Q, sub ratR n48622 zeroQ ≠ ratR.mul T T :=
  nonsq_of P48622 chk_48622 pos_48622 false tttt rfl 1 TransStep2.one_ne (fun _ h => tttt_ne' tttt rfl h) _ en0

theorem hm0_48622 : ∀ T : Q, sub ratR (negQ n48622) zeroQ ≠ ratR.mul T T :=
  nonsq_of P48622 chk_48622 pos_48622 true tttt rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ em0

theorem tr48622 : TorRel n48622 P48622 td48622 where
  r01a := rfl
  r01b := rfl
  r02a := rfl
  r02b := rfl
  r12a := rfl
  r12b := rfl

theorem n_ne : n48622 ≠ zeroQ :=
  normQ_ne_zero one_pos' (fun h => Nat.noConfusion (Int.ofNat.inj h))

theorem H48622 : Hyp n48622 P48622 td48622 :=
  ⟨chk_48622, pos_48622, tr48622, n_ne, h0n_48622, hn0_48622, hm0_48622⟩

end Tor48622

#print axioms Tor48622.negQ_n
#print axioms Tor48622.e0n
#print axioms Tor48622.e0m
#print axioms Tor48622.en0
#print axioms Tor48622.enm
#print axioms Tor48622.em0
#print axioms Tor48622.emn
#print axioms Tor48622.chk_48622
#print axioms Tor48622.pos_48622
#print axioms Tor48622.tttt_ne'
#print axioms Tor48622.h0n_48622
#print axioms Tor48622.hn0_48622
#print axioms Tor48622.hm0_48622
#print axioms Tor48622.tr48622
#print axioms Tor48622.n_ne
#print axioms Tor48622.H48622

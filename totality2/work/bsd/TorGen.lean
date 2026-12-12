/-
  bsd/TorGen.lean — T39 (goal G289f-4g): building the torsion data StepN.TorData and the non-square hypotheses of
  bsd/DblClsN for an integer n from integer identities checked by rfl; the instance n = 42486, ps = [2, 3, 73, 97].
    cvalI          (a/1) − (b/1) = castQ c   from   (a·1 + (−b)·1)·1 = c·(1·1)
    nonsq_of       x = castQ (clsL κ·m²) with κ nontrivial  ⇒  x is not a rational square
    td42486        the torsion data of E_42486
    h0n_42486, hn0_42486, hm0_42486    −n, n, −n are not rational squares
  Lean 4 core plus bsd/DblClsN, bsd/TransStep2.
-/
import bsd.DblClsN
import bsd.TransStep2

namespace TorGen
open DetChain LibRing LibRat LibInt QModel QCls B5S SqUniqueL SqClassL TransStepL StepN DblClsN

theorem cvalI (a b c : Int) (h : (a * Int.ofNat 1 + -b * Int.ofNat 1) * Int.ofNat 1 = c * Int.ofNat (1 * 1)) :
    sub ratR (normQ a 1 one_pos') (normQ b 1 one_pos') = castQ c :=
  (TransStep2.const_sub a b).trans ((normQ_eq_iff _ _ _ _ _ _).2 h)

/-- a class times a square that is not the trivial class is not a rational square -/
theorem nonsq_of (ps : List Nat) (hc : chkL ps = true) (hp : posL ps = true) (k : Bool) (b : List Bool)
    (hl : b.length = ps.length) (m : Int) (hm : m ≠ 0) (hk : k = false → b = zL ps → False) (x : Q)
    (hx : x = castQ (clsL k ps b * (m * m))) : ∀ T : Q, x ≠ ratR.mul T T := fun T h => by
  obtain ⟨d1, d2⟩ := bits_of_eqL ps hc hp k false b (zL ps) hl (zL_len ps) m hm T
    (hx.symm.trans (h.trans (one_mulQ ps _).symm))
  exact hk d1.symm d2.symm

def P4 : List Nat := [2, 3, 73, 97]
def tttt : List Bool := [true, true, true, true]
def fttt : List Bool := [false, true, true, true]

theorem two_ne' : (2 : Int) ≠ 0 := TransStep2.two_ne

theorem e0n : sub ratR zeroQ nQ = castQ (clsL true P4 tttt * (1 * 1)) := cvalI 0 42486 _ rfl
theorem e0m : sub ratR zeroQ (negQ nQ) = castQ (clsL false P4 tttt * (1 * 1)) := by
  rw [negQ_nQ]; exact cvalI 0 (-42486) _ rfl
theorem en0 : sub ratR nQ zeroQ = castQ (clsL false P4 tttt * (1 * 1)) := cvalI 42486 0 _ rfl
theorem enm : sub ratR nQ (negQ nQ) = castQ (clsL false P4 fttt * (2 * 2)) := by
  rw [negQ_nQ]; exact cvalI 42486 (-42486) _ rfl
theorem em0 : sub ratR (negQ nQ) zeroQ = castQ (clsL true P4 tttt * (1 * 1)) := by
  rw [negQ_nQ]; exact cvalI (-42486) 0 _ rfl
theorem emn : sub ratR (negQ nQ) nQ = castQ (clsL true P4 fttt * (2 * 2)) := by
  rw [negQ_nQ]; exact cvalI (-42486) 42486 _ rfl

/-- **The torsion data of E_42486.** -/
def td42486 : TorData nQ P4 where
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

theorem chk_P4 : chkL P4 = true := SqUniqueL.chk_42486
theorem pos_P4 : posL P4 = true := rfl

theorem tttt_ne (b : List Bool) (h : tttt = b) (h' : b = zL P4) : False :=
  Bool.noConfusion (congrArg (fun l => l.headD false) (h.trans h'))

theorem h0n_42486 : ∀ T : Q, sub ratR zeroQ nQ ≠ ratR.mul T T :=
  nonsq_of P4 chk_P4 pos_P4 true tttt rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ e0n

theorem hn0_42486 : ∀ T : Q, sub ratR nQ zeroQ ≠ ratR.mul T T :=
  nonsq_of P4 chk_P4 pos_P4 false tttt rfl 1 TransStep2.one_ne (fun _ h => tttt_ne tttt rfl h) _ en0

theorem hm0_42486 : ∀ T : Q, sub ratR (negQ nQ) zeroQ ≠ ratR.mul T T :=
  nonsq_of P4 chk_P4 pos_P4 true tttt rfl 1 TransStep2.one_ne (fun h _ => Bool.noConfusion h) _ em0

end TorGen

#print axioms TorGen.cvalI
#print axioms TorGen.nonsq_of
#print axioms TorGen.two_ne'
#print axioms TorGen.e0n
#print axioms TorGen.e0m
#print axioms TorGen.en0
#print axioms TorGen.enm
#print axioms TorGen.em0
#print axioms TorGen.emn
#print axioms TorGen.td42486
#print axioms TorGen.chk_P4
#print axioms TorGen.pos_P4
#print axioms TorGen.tttt_ne
#print axioms TorGen.h0n_42486
#print axioms TorGen.hn0_42486
#print axioms TorGen.hm0_42486

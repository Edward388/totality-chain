/-
  bsd/DblClsN.lean — T39 (goal G289f-4d): the doubled point 2P of a rational point P of E_n (n a rational parameter,
  2y ≠ 0) lies away from E[2] and has the trivial class over any prime list (bsd/DblCls fixes n = 42486).
  Hypotheses: 0 − n, n − 0 and −n − 0 are not rational squares (n and −n are not squares).
    zL, prodL_zL, cqL_zL      the trivial class has value 1
    dbl_nd_clsN               NDn n x₂ and class (0, 0)
  Lean 4 core plus bsd/StepN, bsd/DblCls.
-/
import bsd.StepN
import bsd.DblCls

namespace DblClsN
open DetChain LibRing LibRat LibInt QModel QCls B5S SqClass SqUniqueL TransStepL QModelN TrianglePoint

def zL : List Nat → List Bool
  | [] => []
  | _ :: ps => false :: zL ps

theorem zL_len : ∀ ps : List Nat, (zL ps).length = ps.length
  | [] => rfl
  | _ :: ps => congrArg Nat.succ (zL_len ps)

theorem one_mul' (a : Int) : 1 * a = a := by lib_int

theorem prodL_zL : ∀ ps : List Nat, prodL ps (zL ps) = 1
  | [] => rfl
  | _ :: ps => (one_mul' _).trans (prodL_zL ps)

theorem cqL_zL (ps : List Nat) : cqL ps false (zL ps) = ratR.one := by
  unfold cqL clsL
  rw [prodL_zL ps]
  rfl

theorem one_mulQ (ps : List Nat) (a : Q) : ratR.mul (cqL ps false (zL ps)) a = a := by
  rw [cqL_zL]; lib_ring

/-- **2P is away from E[2] with the trivial class (general n).** -/
theorem dbl_nd_clsN (n : Q) (ps : List Nat) (x y w : Q) (o : OnEn n x y) (hw : ratR.mul (two ratR y) w = ratR.one)
    (h0n : ∀ T : Q, sub ratR zeroQ n ≠ ratR.mul T T) (hn0 : ∀ T : Q, sub ratR n zeroQ ≠ ratR.mul T T)
    (hm0 : ∀ T : Q, sub ratR (negQ n) zeroQ ≠ ratR.mul T T) :
    NDn n (DoublingGen.x2 ratR zeroQ n (negQ n) x w) ∧
      HCn n ps (DoublingGen.x2 ratR zeroQ n (negQ n) x w) false (zL ps) false (zL ps) := by
  have h0 := DblCls.dbl_sq1 ratR zeroQ n (negQ n) x y w o hw
  have hn := DblCls.dbl_sq2 ratR zeroQ n (negQ n) x y w o hw
  have hm := DblCls.dbl_sq3 ratR zeroQ n (negQ n) x y w o hw
  generalize DoublingGen.x2 ratR zeroQ n (negQ n) x w = X at h0 hn hm ⊢
  have nx : X ≠ zeroQ := fun h => by
    rw [h] at hn
    exact h0n _ hn
  have nxn : sub ratR X n ≠ zeroQ := fun h => by
    have e := LibVieta.sub_zero_eq ratR _ _ h
    rw [e] at h0
    exact hn0 _ h0
  have nxm : sub ratR X (negQ n) ≠ zeroQ := fun h => by
    have e := LibVieta.sub_zero_eq ratR _ _ h
    rw [e] at h0
    exact hm0 _ h0
  refine ⟨⟨nx, nxn, nxm⟩, ?_⟩
  have h0' : sub ratR X zeroQ ≠ zeroQ := fun h => nx ((TransStep.sub0 X).symm.trans h)
  exact ⟨ratR.mul (DoublingGen.g ratR zeroQ n (negQ n) x) w, ratR.mul (DoublingGen.g ratR n zeroQ (negQ n) x) w,
    StepN.T_neQ _ _ _ h0' (h0.trans (one_mulQ ps _).symm), StepN.T_neQ _ _ _ nxn (hn.trans (one_mulQ ps _).symm),
    (TransStep.sub0 X).symm.trans (h0.trans (one_mulQ ps _).symm), hn.trans (one_mulQ ps _).symm⟩

end DblClsN

#print axioms DblClsN.zL_len
#print axioms DblClsN.one_mul'
#print axioms DblClsN.prodL_zL
#print axioms DblClsN.cqL_zL
#print axioms DblClsN.one_mulQ
#print axioms DblClsN.dbl_nd_clsN

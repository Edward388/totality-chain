/-
  ym/R2aCellT — T45, G56e-4b5 [T1] (R2a-5): finer staging of the cell certificate check (after R2aCellS).
  Besides the stage polynomials P_m, the inner coefficients I_m = cE2(t_m) and the powers V_k = VB^k are explicit dense
  polynomials, so every kernel check is one product of two dense polynomials:
      I_m = cE2(t_m),   V_{k+1} = V_k·VB,   P_m = I_m·V_{d−m} + VA·P_{m+1}.
  Lean 4 core only, no axioms.
-/
import ym.R2aCellS

namespace R2aCellT

open DetChain LibRing

variable {R : Type} (K : CRing R)

theorem coef (ρ : Nat → R) (A I : E) (hs : RingD.check I A = true) : eval K ρ A = eval K ρ I :=
  (RingD.sound K ρ _ _ hs).symm

theorem pow0 (ρ : Nat → R) (W V : E) (hs : RingD.check V (.pow W 0) = true) : eval K ρ (.pow W 0) = eval K ρ V :=
  (RingD.sound K ρ _ _ hs).symm

theorem powS (ρ : Nat → R) (W V V' : E) (n : Nat) (hV : eval K ρ (.pow W n) = eval K ρ V)
    (hs : RingD.check V' (.mul V W) = true) : eval K ρ (.pow W (n + 1)) = eval K ρ V' := by
  rw [RingD.sound K ρ _ _ hs]
  show K.mul (pw K (eval K ρ W) n) (eval K ρ W) = K.mul (eval K ρ V) (eval K ρ W)
  exact congrArg (fun t => K.mul t (eval K ρ W)) hV

theorem stepE (ρ : Nat → R) {C : Type} (cE : C → E) (X W : E) (c : C) (r : List C) (n : Nat) (Q P I V : E)
    (h : eval K ρ (RingD.toEB cE X W r n) = eval K ρ Q)
    (hI : eval K ρ (cE c) = eval K ρ I) (hV : eval K ρ (.pow W (n + 1)) = eval K ρ V)
    (hs : RingD.check P (.add (.mul I V) (.mul X Q)) = true) :
    eval K ρ (RingD.toEB cE X W (c :: r) (n + 1)) = eval K ρ P := by
  rw [RingD.sound K ρ _ _ hs]
  show K.add (K.mul (eval K ρ (cE c)) (eval K ρ (.pow W (n + 1)))) (K.mul (eval K ρ X) (eval K ρ (RingD.toEB cE X W r n))) =
    K.add (K.mul (eval K ρ I) (eval K ρ V)) (K.mul (eval K ρ X) (eval K ρ Q))
  rw [hI, hV, h]

theorem baseE (ρ : Nat → R) {C : Type} (cE : C → E) (X W : E) (c : C) (P I V : E)
    (hI : eval K ρ (cE c) = eval K ρ I) (hV : eval K ρ (.pow W 0) = eval K ρ V)
    (hs : RingD.check P (.add (.mul I V) (.mul X .zero)) = true) :
    eval K ρ (RingD.toEB cE X W [c] 0) = eval K ρ P := by
  rw [RingD.sound K ρ _ _ hs]
  show K.add (K.mul (eval K ρ (cE c)) (eval K ρ (.pow W 0))) (K.mul (eval K ρ X) K.zero) =
    K.add (K.mul (eval K ρ I) (eval K ρ V)) (K.mul (eval K ρ X) K.zero)
  rw [hI, hV]

/-- test -/
example (ρ : Nat → R) : eval K ρ (RingD.toEB (fun (c : Int) => E.const c) (.var 0) (.var 1) [1, 2] 1) =
    eval K ρ (.add (.var 1) (.mul (.var 0) (.const 2))) :=
  stepE K ρ _ _ _ 1 [2] 0 (.const 2) _ (.const 1) (.var 1)
    (baseE K ρ _ _ _ 2 (.const 2) (.const 2) .one (coef K ρ _ _ (by decide)) (pow0 K ρ _ _ (by decide)) (by decide))
    (coef K ρ _ _ (by decide)) (powS K ρ _ .one _ 0 (pow0 K ρ _ _ (by decide)) (by decide)) (by decide)

end R2aCellT

#print axioms R2aCellT.coef
#print axioms R2aCellT.pow0
#print axioms R2aCellT.powS
#print axioms R2aCellT.stepE
#print axioms R2aCellT.baseE

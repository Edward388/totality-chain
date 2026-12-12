/-
  ym/R2aCellS — T45, G56e-4b5 [T1] (R2a-5): staged form of the cell certificate check.  The identity
      (C+1)·u^N·D^d·Φ = toE3(VA, VB, X2, W2, X1, W1, d, n2, n1, T)
  is split along the outer Horner scheme in (VA : VB): with explicit dense polynomials P₀, …, P_d
      P_m = cE(T_m)·VB^{d−m} + VA·P_{m+1}   (P_{d+1} = 0),     (C+1)·u^N·D^d·Φ = P₀,
  each a separate small kernel check (one module per stage), so no single check holds the whole expansion.
  Lean 4 core only, no axioms.
-/
import ym.R2aCell

namespace R2aCellS

open DetChain LibRing YMChain

/-- the middle/inner coefficient map of RingD.toE3 -/
def cE2 (X2 W2 X1 W1 : E) (n2 n1 : Nat) (t2 : List (List (Nat × Nat))) : E :=
  RingD.toEB (fun t3 => RingD.toEB RingD.c0E X1 W1 t3 n1) X2 W2 t2 n2

/-- a dense polynomial in var 0, var 1, var 2 (outer index = power of var 0) -/
def ofC (P : List (List (List (Nat × Nat)))) : E :=
  RingD.toE3 (.var 0) .one (.var 1) .one (.var 2) .one 0 0 0 P

variable {R : Type} (K : CRing R)

theorem toE3_eq (X1 W1 X2 W2 X3 W3 : E) (n1 n2 n3 : Nat) (T : List (List (List (Nat × Nat)))) :
    RingD.toE3 X1 W1 X2 W2 X3 W3 n1 n2 n3 T = RingD.toEB (cE2 X2 W2 X3 W3 n2 n3) X1 W1 T n1 := rfl

theorem step (ρ : Nat → R) {C : Type} (cE : C → E) (X W : E) (c : C) (r : List C) (n : Nat) (Q P : E)
    (h : eval K ρ (RingD.toEB cE X W r n) = eval K ρ Q)
    (hs : RingD.check P (.add (.mul (cE c) (.pow W (n + 1))) (.mul X Q)) = true) :
    eval K ρ (RingD.toEB cE X W (c :: r) (n + 1)) = eval K ρ P := by
  rw [RingD.sound K ρ _ _ hs]
  exact congrArg (K.add (K.mul (eval K ρ (cE c)) (pw K (eval K ρ W) (n + 1)))) (congrArg (K.mul (eval K ρ X)) h)

theorem base (ρ : Nat → R) {C : Type} (cE : C → E) (X W : E) (c : C) (P : E)
    (hs : RingD.check P (.add (.mul (cE c) (.pow W 0)) (.mul X .zero)) = true) :
    eval K ρ (RingD.toEB cE X W [c] 0) = eval K ρ P := by
  rw [RingD.sound K ρ _ _ hs]; rfl

theorem head (ρ : Nat → R) (A B P : E) (hh : RingD.check A P = true) (hP : eval K ρ B = eval K ρ P) :
    eval K ρ A = eval K ρ B := by
  rw [RingD.sound K ρ _ _ hh, hP]

variable (O : ORing K)

/-- cell_nn with the identity given as an evaluated equality (from the staged checks) -/
theorem cell_nnE (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (u x Q : R) (hu : YMChain.Pos K O u)
    (hx : O.le K.zero x) (C N d n1 n2 : Nat) (Φ X1 W1 X2 W2 : LibRing.E) (T : List (List (List (Nat × Nat))))
    (e : LibRing.eval K (LibRing.asg K [u, x, Q]) (R2aCell.lhs C N d Φ) =
      LibRing.eval K (LibRing.asg K [u, x, Q]) (RingD.toE3 R2aCell.VAE R2aCell.VBE X2 W2 X1 W1 d n2 n1 T))
    (hT : PolyMono2.nn3 T = true)
    (hX1 : O.le K.zero (LibRing.eval K (LibRing.asg K [u, x, Q]) X1))
    (hW1 : O.le K.zero (LibRing.eval K (LibRing.asg K [u, x, Q]) W1))
    (hX2 : O.le K.zero (LibRing.eval K (LibRing.asg K [u, x, Q]) X2))
    (hW2 : O.le K.zero (LibRing.eval K (LibRing.asg K [u, x, Q]) W2))
    (hVA : O.le K.zero (LibRing.eval K (LibRing.asg K [u, x, Q]) R2aCell.VAE))
    (hVB : O.le K.zero (LibRing.eval K (LibRing.asg K [u, x, Q]) R2aCell.VBE)) :
    O.le K.zero (LibRing.eval K (LibRing.asg K [u, x, Q]) Φ) := by
  rw [RingD.eval_toE3] at e
  have nn := PolyMono2.nest_nn K O h1 _ _ _ _ _ _ hVA hVB hX2 hW2 hX1 hW1 d n2 n1 T hT
  rw [← e] at nn
  have nn2 : O.le K.zero (K.mul (K.mul (K.mul (SU2Char.cN K (C + 1)) (LibRing.pw K u N)) (LibRing.pw K (R2aPos.D K u x) d))
      (LibRing.eval K (LibRing.asg K [u, x, Q]) Φ)) := nn
  rw [PHead.pw_pwR K u N, PHead.pw_pwR K (R2aPos.D K u x) d] at nn2
  exact R2aPos.nn_link K O h1 h10 u x _ hu hx C N d nn2

/-- test: a two-stage chain -/
example (ρ : Nat → R) : eval K ρ (RingD.toEB (fun (c : Int) => E.const c) (.var 0) .one [1, 2] 1) =
    eval K ρ (.add (.const 1) (.mul (.var 0) (.const 2))) :=
  step K ρ _ _ _ 1 [2] 0 (.const 2) _ (base K ρ _ _ _ 2 (.const 2) (by decide)) (by decide)

end R2aCellS

#print axioms R2aCellS.toE3_eq
#print axioms R2aCellS.step
#print axioms R2aCellS.base
#print axioms R2aCellS.head
#print axioms R2aCellS.cell_nnE

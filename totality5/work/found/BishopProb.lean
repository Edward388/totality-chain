/-
  T174, line real-valued probability ↔ Bishop's analysis. found/BishopProb —
  finite probability spaces with weights in Bishop's reals (found/Bishop2):
  the measure of an event is the sum of the weights of its outcomes; up to
  equality of reals, inclusion–exclusion μ(A ∨ B) + μ(A ∧ B) = μ(A) + μ(B)
  and complementation μ(A) + μ(¬A) = μ(Ω) hold, as for the counting
  measure of found/ProbLogic.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Bishop2

namespace Found

namespace BProb

open Bishop Bishop2

def zero : R := ⟨fun _ => 0, fun _ => 0, 0, fun m n => bnd_eq2 (by lib_int)
  (show Int.ofNat (0 * ((m + 1) + (n + 1)) * (0 + 1) * (0 + 1)) = _ from rfl) (bnd_zero _)⟩

/-- equality from an exact identity of cross products -/
theorem eqC_of (x y : R) (h : ∀ n, x.a n * D y.b n - y.a n * D x.b n = 0) : EqC x y := fun _ => ⟨0, fun n _ =>
  bnd_eq2 (by rw [h n]; lib_int) (show Int.ofNat ((x.b n + 1) * (y.b n + 1)) = _ from rfl) (bnd_zero _)⟩

theorem add_comm' (x y : R) : EqC (add x y) (add y x) := eqC_of _ _ (fun n => by
  show (x.a n * D y.b n + y.a n * D x.b n) * D (add y x).b n - (y.a n * D x.b n + x.a n * D y.b n) * D (add x y).b n = 0
  rw [D_add, D_add]
  show (x.a n * D y.b n + y.a n * D x.b n) * (D y.b n * D x.b n) - (y.a n * D x.b n + x.a n * D y.b n) * (D x.b n * D y.b n) = 0
  lib_int)

theorem add_assoc' (x y z : R) : EqC (add (add x y) z) (add x (add y z)) := eqC_of _ _ (fun n => by
  show ((x.a n * D y.b n + y.a n * D x.b n) * D z.b n + z.a n * D (add x y).b n) * D (add x (add y z)).b n -
      (x.a n * D (add y z).b n + (y.a n * D z.b n + z.a n * D y.b n) * D x.b n) * D (add (add x y) z).b n = 0
  rw [D_add x (add y z), D_add (add x y) z, D_add x y, D_add y z]
  lib_int)

theorem zero_add' (x : R) : EqC (add zero x) x := eqC_of _ _ (fun n => by
  show (zero.a n * D x.b n + x.a n * D zero.b n) * D x.b n - x.a n * D (add zero x).b n = 0
  rw [D_add]
  show (0 * D x.b n + x.a n * Int.ofNat (0 + 1)) * D x.b n - x.a n * (Int.ofNat (0 + 1) * D x.b n) = 0
  lib_int)

/-- (p + X) + (q + Y) = (p + q) + (X + Y) -/
theorem rearr (p q X Y : R) : EqC (add (add p X) (add q Y)) (add (add p q) (add X Y)) :=
  eqC_trans (add_assoc' p X (add q Y))
    (eqC_trans (add_resp (eqC_refl p) (eqC_trans (eqC_symm (add_assoc' X q Y))
        (eqC_trans (add_resp (add_comm' X q) (eqC_refl Y)) (add_assoc' q X Y))))
      (eqC_symm (add_assoc' p q (add X Y))))

variable {Ω : Type}

/-- the measure of an event: the sum of the weights of its outcomes in the list -/
def muR (w : Ω → R) (A : Ω → Bool) : List Ω → R
  | [] => zero
  | o :: l => add (cond (A o) (w o) zero) (muR w A l)

theorem incl_excl (w : Ω → R) (A B : Ω → Bool) : (l : List Ω) →
    EqC (add (muR w (fun o => A o || B o) l) (muR w (fun o => A o && B o) l)) (add (muR w A l) (muR w B l))
  | [] => eqC_refl _
  | o :: l => by
    have ih := incl_excl w A B l
    have loc : EqC (add (cond (A o || B o) (w o) zero) (cond (A o && B o) (w o) zero))
        (add (cond (A o) (w o) zero) (cond (B o) (w o) zero)) := by
      cases A o <;> cases B o
      · exact eqC_refl _
      · exact add_comm' _ _
      · exact eqC_refl _
      · exact eqC_refl _
    exact eqC_trans (rearr _ _ _ _) (eqC_trans (add_resp loc ih) (eqC_symm (rearr _ _ _ _)))

theorem complement (w : Ω → R) (A : Ω → Bool) : (l : List Ω) →
    EqC (add (muR w A l) (muR w (fun o => !A o) l)) (muR w (fun _ => true) l)
  | [] => zero_add' _
  | o :: l => by
    have ih := complement w A l
    have loc : EqC (add (cond (A o) (w o) zero) (cond (!A o) (w o) zero)) (w o) := by
      cases A o
      · exact zero_add' _
      · exact eqC_trans (add_comm' _ _) (zero_add' _)
    exact eqC_trans (rearr _ _ _ _) (add_resp loc ih)

end BProb

end Found

#print axioms Found.BProb.zero
#print axioms Found.BProb.add_assoc'
#print axioms Found.BProb.rearr
#print axioms Found.BProb.incl_excl
#print axioms Found.BProb.complement
#print axioms Found.BProb.eqC_of
#print axioms Found.BProb.add_comm'
#print axioms Found.BProb.zero_add'

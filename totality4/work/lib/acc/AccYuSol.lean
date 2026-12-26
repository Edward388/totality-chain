/-
  lib/acc/AccYuSol.lean — T46 shared library, P vs NP cell 5' (round 608, Yu ladder Y7a). Solving a system of linear
  equations over F_3 by a 0/1 point: if U = [u_0, ..., u_m] are independent linear forms in N variables over F_3 and
  every i-dimensional subspace of span(U) has support at least 4i - 2, then for every right-hand side b there is a
  0/1 point p with u_j(p) = b_j for all j (yu_sol). This joins Yu's Theorem 7 over F_3 (yu_f3) with the cube
  Nullstellensatz step alm_f3: the product of the -u_j^2 equals the product of the u_j^2 up to sign (neg_prod), and
  the latter is PS U (ps_prod).
    nthF, prod_shift, ps_prod, neg_prod, neg_zero_of, yu_sol
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccYuF3
namespace LibAccYuSol
set_option autoImplicit false
open DetChain
open LibMod (ZN znR)
open LibAccSqZero (Sq sqR)
open LibAccTopDeg (zero_eq)
open LibAccCube1 (isZ isZ_zero)
open LibAccALMTop (lin prod0)
open LibAccALMSol (dz3 dz3_t linEv alm_f3)
open LibAccEch2 (Indep)
open LibAccQG (PS)
open LibAccMS (MS)
open LibAccTower (fld3)
open LibAccYuF3 (yu_f3)

variable {R : Type}

/-- The j-th form of a list (zero past the end). -/
def nthF (K : CRing R) : List (Nat → R) → Nat → (Nat → R)
  | [] => fun _ _ => K.zero
  | u :: U => fun j => Nat.casesOn (motive := fun _ => Nat → R) j u (fun j' => nthF K U j')

theorem prod_shift (K : CRing R) (n : Nat) (G : Nat → Sq R n) : ∀ B,
    prod0 K n G (B + 1) = (sqR K n).mul (G 0) (prod0 K n (fun j => G (j + 1)) B)
  | 0 => by
    show (sqR K n).mul (sqR K n).one (G 0) = (sqR K n).mul (G 0) (sqR K n).one
    let A := sqR K n; show A.mul A.one (G 0) = A.mul (G 0) A.one; lib_ring
  | B + 1 => by
    show (sqR K n).mul (prod0 K n G (B + 1)) (G (B + 1)) = (sqR K n).mul (G 0) ((sqR K n).mul (prod0 K n (fun j => G (j + 1)) B) (G (B + 1)))
    rw [prod_shift K n G B]
    let A := sqR K n
    show A.mul (A.mul (G 0) (prod0 K n (fun j => G (j + 1)) B)) (G (B + 1)) = A.mul (G 0) (A.mul (prod0 K n (fun j => G (j + 1)) B) (G (B + 1)))
    lib_ring

theorem ps_prod (K : CRing R) (n : Nat) : ∀ U : List (Nat → R),
    prod0 K n (fun j => (sqR K n).mul (lin K (nthF K U j) n) (lin K (nthF K U j) n)) U.length = PS K n U
  | [] => rfl
  | u :: U => by
    show prod0 K n (fun j => (sqR K n).mul (lin K (nthF K (u :: U) j) n) (lin K (nthF K (u :: U) j) n)) (U.length + 1) = PS K n (u :: U)
    rw [prod_shift]
    show (sqR K n).mul ((sqR K n).mul (lin K u n) (lin K u n))
      (prod0 K n (fun j => (sqR K n).mul (lin K (nthF K U j) n) (lin K (nthF K U j) n)) U.length) = PS K n (u :: U)
    rw [ps_prod K n U]
    rfl

theorem neg_prod (K : CRing R) (n : Nat) (G : Nat → Sq R n) : ∀ B,
    prod0 K n (fun j => (sqR K n).neg (G j)) B = prod0 K n G B ∨ prod0 K n (fun j => (sqR K n).neg (G j)) B = (sqR K n).neg (prod0 K n G B)
  | 0 => Or.inl rfl
  | B + 1 => by
    let A := sqR K n
    show A.mul (prod0 K n (fun j => A.neg (G j)) B) (A.neg (G B)) = A.mul (prod0 K n G B) (G B) ∨
      A.mul (prod0 K n (fun j => A.neg (G j)) B) (A.neg (G B)) = A.neg (A.mul (prod0 K n G B) (G B))
    cases neg_prod K n G B with
    | inl h => rw [h]; exact Or.inr (by lib_ring)
    | inr h => rw [h]; exact Or.inl (by lib_ring)

theorem neg_zero_of (K : CRing R) (n : Nat) (x : Sq R n) (h : (sqR K n).neg x = (sqR K n).zero) : x = (sqR K n).zero := by
  let A := sqR K n
  have e : x = A.neg (A.neg x) := by lib_ring
  rw [e]; show A.neg (A.neg x) = A.zero; rw [h]; lib_ring

/-- **Every right-hand side has a 0/1 solution.** -/
theorem yu_sol (N m : Nat) (U : List (Nat → ZN 2)) (hl : U.length = m + 1) (hi : Indep (znR 2) N U)
    (hm : MS fld3 N (fun i => 4 * i - 2) U) (b : Nat → ZN 2) :
    ∃ p : Nat → Bool, ∀ j, j < m + 1 → linEv (znR 2) (nthF (znR 2) U j) p N = b j := by
  apply alm_f3 N (m + 1) (nthF (znR 2) U) b
  cases e : isZ (znR 2) dz3 N (prod0 (znR 2) N (fun j => (sqR (znR 2) N).neg ((sqR (znR 2) N).mul
      (lin (znR 2) (nthF (znR 2) U j) N) (lin (znR 2) (nthF (znR 2) U j) N))) (m + 1)) with
  | false => rfl
  | true =>
    exfalso
    have z := isZ_zero (znR 2) dz3 dz3_t N _ e
    rw [zero_eq] at z
    apply yu_f3 N m U hl hi hm
    rw [← ps_prod (znR 2) N U, hl]
    cases neg_prod (znR 2) N (fun j => (sqR (znR 2) N).mul (lin (znR 2) (nthF (znR 2) U j) N) (lin (znR 2) (nthF (znR 2) U j) N)) (m + 1) with
    | inl h => rw [← h]; exact z
    | inr h => rw [h] at z; exact neg_zero_of (znR 2) N _ z

end LibAccYuSol

#print axioms LibAccYuSol.nthF
#print axioms LibAccYuSol.prod_shift
#print axioms LibAccYuSol.ps_prod
#print axioms LibAccYuSol.neg_prod
#print axioms LibAccYuSol.neg_zero_of
#print axioms LibAccYuSol.yu_sol

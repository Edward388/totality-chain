/-
  ns/QuadBound.lean — T37 cycle 865 (goal G574): any quadratic nonlinearity N_n(a) = Σ_{p,q<N} T_{npq} a_p a_q (every
  Galerkin truncation, 3D Fourier–Galerkin included, after flattening modes and components to n < N) is controlled by
  the energy, over any ordered ring (ℚ included), by Cauchy–Schwarz (lib/CauchySchwarz):
    N_n(a)² ≤ (Σ_{p,q} T_{npq}²) · E(a)²,     Σ_n (x_n + 2) N_n(a)² ≤ C · E(a)²,   C = Σ_n (x_n + 2) Σ_{p,q} T_{npq}².
  With energy neutrality this is exactly SemiGeneral's hypothesis: the semi-implicit Galerkin scheme over ℚ has an
  explicit solution with E_t ≤ 2E_0 for 4T·h²·C·E_0 ≤ 1.

  Lean 4 core plus lib/CauchySchwarz (sA, sB, sC, cauchy_schwarz), ns/SemiGeneral, ns/DyadicLarge, lib/RingTac.
    row, grid     the list of pairs (T_{npq}, a_p a_q)
    sB_grid       Σ (a_p a_q)² = E²
    sA_indep      Σ T² does not depend on the state
    quad_sq       N_n² ≤ (ΣT²)·E²
    quad_nb       the weighted bound
    quad_semi     the semi-implicit Galerkin scheme: E_t ≤ 2E_0
-/
import lib.CauchySchwarz
import ns.SemiGeneral

namespace QuadBound
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge LibCS

section Gen
variable {R : Type} (K : CRing R)

def row (T : Nat → Nat → Nat → R) (a : Nat → R) (n p : Nat) : Nat → List (R × R)
  | 0 => []
  | q + 1 => (T n p q, K.mul (a p) (a q)) :: row T a n p q

def grid (T : Nat → Nat → Nat → R) (a : Nat → R) (n N : Nat) : Nat → List (R × R)
  | 0 => []
  | p + 1 => row K T a n p N ++ grid T a n N p

def Nq (T : Nat → Nat → Nat → R) (N : Nat) (a : Nat → R) (n : Nat) : R := sC K (grid K T a n N N)

theorem sB_app : ∀ l1 l2 : List (R × R), sB K (l1 ++ l2) = K.add (sB K l1) (sB K l2)
  | [], l2 => by show sB K l2 = K.add K.zero (sB K l2); lib_ring
  | p :: l1, l2 => by
    show K.add (K.mul p.2 p.2) (sB K (l1 ++ l2)) = K.add (K.add (K.mul p.2 p.2) (sB K l1)) (sB K l2)
    rw [sB_app l1 l2]; lib_ring

theorem sA_app : ∀ l1 l2 : List (R × R), sA K (l1 ++ l2) = K.add (sA K l1) (sA K l2)
  | [], l2 => by show sA K l2 = K.add K.zero (sA K l2); lib_ring
  | p :: l1, l2 => by
    show K.add (K.mul p.1 p.1) (sA K (l1 ++ l2)) = K.add (K.add (K.mul p.1 p.1) (sA K l1)) (sA K l2)
    rw [sA_app l1 l2]; lib_ring

theorem sB_row (T : Nat → Nat → Nat → R) (a : Nat → R) (n p : Nat) :
    ∀ M, sB K (row K T a n p M) = K.mul (K.mul (a p) (a p)) (sumN K (fun q => K.mul (a q) (a q)) M)
  | 0 => by show K.zero = K.mul _ K.zero; lib_ring
  | M + 1 => by
    show K.add (K.mul (K.mul (a p) (a M)) (K.mul (a p) (a M))) (sB K (row K T a n p M))
      = K.mul (K.mul (a p) (a p)) (K.add (sumN K (fun q => K.mul (a q) (a q)) M) (K.mul (a M) (a M)))
    rw [sB_row T a n p M]; lib_ring

theorem sB_grid (T : Nat → Nat → Nat → R) (a : Nat → R) (n N : Nat) :
    ∀ P, sB K (grid K T a n N P) = K.mul (sumN K (fun p => K.mul (a p) (a p)) P) (sumN K (fun q => K.mul (a q) (a q)) N)
  | 0 => by show K.zero = K.mul K.zero _; lib_ring
  | P + 1 => by
    show sB K (row K T a n P N ++ grid K T a n N P) = _
    rw [sB_app, sB_row, sB_grid T a n N P]
    show _ = K.mul (K.add (sumN K (fun p => K.mul (a p) (a p)) P) (K.mul (a P) (a P))) _
    lib_ring

theorem sA_row (T : Nat → Nat → Nat → R) (a b : Nat → R) (n p : Nat) : ∀ M, sA K (row K T a n p M) = sA K (row K T b n p M)
  | 0 => rfl
  | M + 1 => by
    show K.add (K.mul (T n p M) (T n p M)) (sA K (row K T a n p M)) = K.add (K.mul (T n p M) (T n p M)) (sA K (row K T b n p M))
    rw [sA_row T a b n p M]

theorem sA_indep (T : Nat → Nat → Nat → R) (a b : Nat → R) (n N : Nat) : ∀ P, sA K (grid K T a n N P) = sA K (grid K T b n N P)
  | 0 => rfl
  | P + 1 => by
    show sA K (row K T a n P N ++ grid K T a n N P) = sA K (row K T b n P N ++ grid K T b n N P)
    rw [sA_app, sA_app, sA_row K T a b, sA_indep T a b n N P]

variable (O : OrdR K)
include O

def posO : Pos K := ⟨O.nn, O.nn_sq, O.nn_add, O.nn_mul, O.nn_zero⟩

theorem quad_sq (T : Nat → Nat → Nat → R) (a : Nat → R) (n N : Nat) :
    Le K O.toCone (K.mul (Nq K T N a n) (Nq K T N a n))
      (K.mul (sA K (grid K T a n N N)) (K.mul (sumN K (fun p => K.mul (a p) (a p)) N) (sumN K (fun p => K.mul (a p) (a p)) N))) := by
  have cs := cauchy_schwarz K (posO K O) (grid K T a n N N)
  rw [sB_grid] at cs
  exact ⟨_, cs, by unfold Nq sub; lib_ring⟩

theorem quad_nb (T : Nat → Nat → Nat → R) (x : Nat → R) (hx : ∀ n, O.nn (x n)) (N : Nat) (a : Nat → R) :
    Le K O.toCone (sumN K (fun n => K.mul (K.add (x n) (K.add K.one K.one)) (K.mul (Nq K T N a n) (Nq K T N a n))) N)
      (K.mul (sumN K (fun n => K.mul (K.add (x n) (K.add K.one K.one)) (sA K (grid K T (fun _ => K.zero) n N N))) N)
        (K.mul (sumN K (fun p => K.mul (a p) (a p)) N) (sumN K (fun p => K.mul (a p) (a p)) N))) := by
  have pt : ∀ n, Le K O.toCone (K.mul (K.add (x n) (K.add K.one K.one)) (K.mul (Nq K T N a n) (Nq K T N a n)))
      (K.mul (K.mul (K.add (x n) (K.add K.one K.one)) (sA K (grid K T (fun _ => K.zero) n N N)))
        (K.mul (sumN K (fun p => K.mul (a p) (a p)) N) (sumN K (fun p => K.mul (a p) (a p)) N))) := by
    intro n
    have q := quad_sq K O T a n N
    rw [sA_indep K T a (fun _ => K.zero)] at q
    have l := le_mul_nn K O.toCone (K.add (x n) (K.add K.one K.one)) _ _
      (O.nn_add _ _ (hx n) (O.nn_add _ _ (RatModel.nn_one' K O.toCone) (RatModel.nn_one' K O.toCone))) q
    cases l with
    | intro d hd => exact ⟨d, hd.1, hd.2.trans (by lib_ring)⟩
  generalize hE : sumN K (fun p => K.mul (a p) (a p)) N = E at pt ⊢
  have sm := sum_le K O.toCone _ _ pt N
  cases sm with
  | intro d hd =>
    refine ⟨d, hd.1, hd.2.trans ?_⟩
    rw [K.mul_comm (sumN K (fun n => K.mul (K.add (x n) (K.add K.one K.one)) (sA K (grid K T (fun _ => K.zero) n N N))) N) (K.mul E E),
      ← sumN_mul_left]
    apply DyUnique.sumN_ext_g; intro n _; lib_ring

end Gen

theorem quad_semi {R : Type} (K : CRing R) (O : OrdR K) (inv : R → R)
    (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one) (h10 : K.one ≠ K.zero)
    (T : Nat → Nat → Nat → R) (x : Nat → R) (h : R) (N S : Nat) (b : Nat → R) (hx : ∀ n, O.nn (x n))
    (neutral : ∀ a : Nat → R, sumN K (fun n => K.mul (a n) (Nq K T N a n)) N = K.zero)
    (small : Le K O.toCone (K.mul (castN K (4 * S)) (K.mul (K.mul (K.mul h h)
      (sumN K (fun n => K.mul (K.add (x n) (K.add K.one K.one)) (sA K (grid K T (fun _ => K.zero) n N N))) N))
      (sumN K (fun n => K.mul (b n) (b n)) N))) K.one) :
    ∀ t, t ≤ S → Le K O.toCone (sumN K (fun n => K.mul (SemiGeneral.sq K inv (Nq K T N) x h N b t n) (SemiGeneral.sq K inv (Nq K T N) x h N b t n)) N)
      (K.add (sumN K (fun n => K.mul (b n) (b n)) N) (sumN K (fun n => K.mul (b n) (b n)) N)) :=
  SemiGeneral.semi_general K O inv mul_inv h10 (Nq K T N) x h _ N S b hx
    (sumN_nn K O.toCone _ (fun n => O.nn_mul _ _ (O.nn_add _ _ (hx n) (O.nn_add _ _ (RatModel.nn_one' K O.toCone) (RatModel.nn_one' K O.toCone)))
      (by
        clear neutral small
        induction N with
        | zero => exact O.nn_zero
        | succ N _ => exact (show O.nn (sA K (grid K T (fun _ => K.zero) n (N + 1) (N + 1))) from nn_sA (grid K T (fun _ => K.zero) n (N + 1) (N + 1)))) ) N)
    neutral (quad_nb K O T x hx N) small
where
  nn_sA : ∀ l : List (R × R), O.nn (sA K l)
    | [] => O.nn_zero
    | p :: l => O.nn_add _ _ (O.nn_sq _) (nn_sA l)

end QuadBound

#print axioms QuadBound.sB_app
#print axioms QuadBound.sA_app
#print axioms QuadBound.sB_row
#print axioms QuadBound.sB_grid
#print axioms QuadBound.sA_row
#print axioms QuadBound.sA_indep
#print axioms QuadBound.quad_sq
#print axioms QuadBound.quad_nb
#print axioms QuadBound.quad_semi

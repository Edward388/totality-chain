/-
  ns/AgmonHalves3.lean — T37 cycle 227 (goal G2, step 3): the hypotheses hL, hH of LocalContSobolev from the lattice.

  Lean 4 core plus ns/AgmonHalves2, ns/LocalContSobolev (c26), ns/LocalContAgmon (toCone, le_of_Le, Le_of_le). For a
  positivity cone P on R (so that both orders apply), cut K with k = cN K, w = u_K ((k + 1)w = 1), and
  Σ_low β_Z ≤ Z, Σ_high β_P ≤ P (the low/high parts of the enstrophy and of ‖Δu‖²):
    hL_of_lattice   (Σ_low x y)² ≤ 26 k Z          (x = |k|^{-1}, y = |k||û|)
    hH_of_lattice   (Σ_high x y)² ≤ 26 w P         (x = |k|^{-2}, y = |k|²|û|)
  exactly the per-step inputs hL, hH of local_cont_sobolev (with X_L, X_H the two partial Wiener sums).
-/
import ns.AgmonHalves2
import ns.LocalContSobolev

namespace AgmonHalves3
open DetChain NSChain LibRing LibCS LibGron Basel AgmonHalves2 LocalContAgmon LocalContSobolev

variable {R : Type} (K : CRing R) {I : Type}

theorem c26_eq : c26 K = cN K 26 := by
  unfold c26
  have h : ∀ n, castN K n = cN K n := by
    intro n; induction n with
    | zero => rfl
    | succ n ih => show K.add K.one (castN K n) = K.add (cN K n) K.one; rw [ih]; lib_ring
  exact h 26

theorem hL_of_lattice (P : Pos K) (u : Nat → R) (hu : ∀ n, K.mul (cN K (n + 1)) (u n) = K.one)
    (shell : Nat → List I) (x y ω β : I → R) (Kk : Nat) (Z : R)
    (hlen : ∀ n, (shell n).length ≤ 26 * ((n + 1) * (n + 1)))
    (hw : ∀ n i, List.Mem i (shell n) → Le K (toCone K P) (ω i) (K.mul (u n) (u n)))
    (hx : ∀ i, le K P (K.mul (x i) (x i)) (ω i)) (hy : ∀ i, le K P (K.mul (y i) (y i)) (β i)) (hβ : ∀ i, P.nn (β i))
    (hZ : le K P (lsum K β (lowL shell Kk)) Z) :
    le K P (K.mul (lsum K (fun i => K.mul (x i) (y i)) (lowL shell Kk)) (lsum K (fun i => K.mul (x i) (y i)) (lowL shell Kk)))
      (K.mul (K.mul (c26 K) (cN K Kk)) Z) := by
  have l := le_of_Le K P _ _ (low_half K (toCone K P) u hu shell x y ω β Kk hlen hw
    (fun i => Le_of_le K P _ _ (hx i)) (fun i => Le_of_le K P _ _ (hy i)) hβ)
  have m := le_mul_left K P (P.nn_mul _ _ (Basel.cN_nn K (toCone K P) (Basel.one_nn K (toCone K P)) 26)
    (Basel.cN_nn K (toCone K P) (Basel.one_nn K (toCone K P)) Kk)) hZ
  rw [c26_eq]
  exact le_trans K P l m

theorem hH_of_lattice (P : Pos K) (u : Nat → R) (hu : ∀ n, K.mul (cN K (n + 1)) (u n) = K.one)
    (shell : Nat → List I) (x y ω β : I → R) (Kk M : Nat) (Pp : R)
    (hlen : ∀ n, (shell n).length ≤ 26 * ((n + 1) * (n + 1)))
    (hw : ∀ n i, List.Mem i (shell n) → Le K (toCone K P) (ω i) (K.mul (K.mul (u n) (u n)) (K.mul (u n) (u n))))
    (hx : ∀ i, le K P (K.mul (x i) (x i)) (ω i)) (hy : ∀ i, le K P (K.mul (y i) (y i)) (β i)) (hβ : ∀ i, P.nn (β i))
    (hP : le K P (lsum K β (highL shell Kk M)) Pp) :
    le K P (K.mul (lsum K (fun i => K.mul (x i) (y i)) (highL shell Kk M)) (lsum K (fun i => K.mul (x i) (y i)) (highL shell Kk M)))
      (K.mul (K.mul (c26 K) (u Kk)) Pp) := by
  have l := le_of_Le K P _ _ (high_half K (toCone K P) u hu shell x y ω β Kk M hlen hw
    (fun i => Le_of_le K P _ _ (hx i)) (fun i => Le_of_le K P _ _ (hy i)) hβ)
  have m := le_mul_left K P (P.nn_mul _ _ (Basel.cN_nn K (toCone K P) (Basel.one_nn K (toCone K P)) 26)
    (Basel.u_nn K (toCone K P) u hu Kk)) hP
  rw [c26_eq]
  exact le_trans K P l m

end AgmonHalves3

#print axioms AgmonHalves3.c26_eq
#print axioms AgmonHalves3.hL_of_lattice
#print axioms AgmonHalves3.hH_of_lattice

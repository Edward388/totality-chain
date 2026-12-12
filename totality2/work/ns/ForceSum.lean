/-
  ns/ForceSum.lean — T37 cycle 905 (goal G592d): the weighted force bound Galerkin3D needs, for the actual projected
  Galerkin force on the modes p < N, over any commutative ring with a nonnegative cone (ℚ included). With
  E = Σ_{p<N} |a_p|², K_k = Σ_{q<N} |k_q|², weights w_r ≥ 0 (w_r = x_r + 2) and κ_r ≥ 0, κ_r (k_r·k_r) = 1:
    Σ_{r<N} w_r |P_r N_r(a, a)|² ≤ (Σ_r w_r) · ι² · K_k · N · E².
  So Galerkin3D.global3 applies to the projected 3D Fourier–Galerkin scheme with C = (Σ_r w_r) ι² K_k N.

  Lean 4 core plus ns/ForceBound (force_mode), ns/LerayProj3 (proj_le), NSChain (sumN, lsum), lib/Ring (castN).
    rl, lsum_rl       the mode list [N−1, …, 0] and lsum over it = sumN
    lsum_const        Σ_{p<N} c = N·c
    force_weighted    the statement
-/
import ns.ForceBound
import ns.LerayProj3

namespace ForceSum
open DetChain NSChain LibRing FourierGalerkin GalerkinForce ForceBound LerayProj LerayProj3 DyadicLarge

section Gen
variable {R : Type} (K : CRing R) (P : Cone K)

def rl : Nat → List Nat
  | 0 => []
  | N + 1 => N :: rl N

theorem lsum_rl (f : Nat → R) : ∀ N, lsum K f (rl N) = sumN K f N
  | 0 => rfl
  | N + 1 => by
    show K.add (f N) (lsum K f (rl N)) = K.add (sumN K f N) (f N)
    rw [lsum_rl f N, K.add_comm]

theorem lsum_const (c : R) : ∀ N, lsum K (fun _ => c) (rl N) = K.mul (castN K N) c
  | 0 => by show K.zero = K.mul K.zero c; lib_ring
  | N + 1 => by
    show K.add c (lsum K (fun _ => c) (rl N)) = K.mul (K.add K.one (castN K N)) c
    rw [lsum_const c N]; lib_ring

theorem force_weighted (δ : Nat → Nat → Nat → R) (ι : R) (k a : Nat → V3 R) (κ w : Nat → R) (N : Nat)
    (hδ : ∀ p q r, δ p q r = K.zero ∨ δ p q r = K.one) (hκ : ∀ r, P.nn (κ r))
    (hκk : ∀ r, K.mul (dot3 K (k r) (k r)) (κ r) = K.one) (hw : ∀ r, P.nn (w r)) :
    Le K P (sumN K (fun r => K.mul (w r) (dot3 K (proj K (κ r) (k r) (Nl K (rl N) δ ι k a a r))
        (proj K (κ r) (k r) (Nl K (rl N) δ ι k a a r)))) N)
      (K.mul (sumN K w N) (K.mul (K.mul (K.mul ι ι) (sumN K (fun q => dot3 K (k q) (k q)) N))
        (K.mul (castN K N) (K.mul (sumN K (fun p => dot3 K (a p) (a p)) N) (sumN K (fun p => dot3 K (a p) (a p)) N))))) := by
  generalize hE : sumN K (fun p => dot3 K (a p) (a p)) N = E
  generalize hKk : sumN K (fun q => dot3 K (k q) (k q)) N = Kk
  have pt : ∀ r, Le K P (K.mul (w r) (dot3 K (proj K (κ r) (k r) (Nl K (rl N) δ ι k a a r))
        (proj K (κ r) (k r) (Nl K (rl N) δ ι k a a r))))
      (K.mul (w r) (K.mul (K.mul (K.mul ι ι) Kk) (K.mul (castN K N) (K.mul E E)))) := by
    intro r
    apply le_mul_nn K P _ _ _ (hw r)
    have fm := force_mode K P (rl N) δ ι k a a r hδ
    rw [lsum_rl, lsum_rl, hE, hKk, lsum_const] at fm
    have e : K.mul (K.mul (K.mul ι ι) (K.mul E Kk)) (K.mul (castN K N) E)
        = K.mul (K.mul (K.mul ι ι) Kk) (K.mul (castN K N) (K.mul E E)) := by lib_ring
    rw [e] at fm
    exact le_trans' K P _ _ _ (proj_le K P (κ r) (k r) _ (hκ r) (hκk r)) fm
  have s := sum_le K P _ _ pt N
  have e : sumN K (fun r => K.mul (w r) (K.mul (K.mul (K.mul ι ι) Kk) (K.mul (castN K N) (K.mul E E)))) N
      = K.mul (sumN K w N) (K.mul (K.mul (K.mul ι ι) Kk) (K.mul (castN K N) (K.mul E E))) := by
    rw [K.mul_comm (sumN K w N), ← sumN_mul_left]
    exact sumN_ext K _ _ (fun r => K.mul_comm _ _) N
  rw [e] at s
  exact s

end Gen

end ForceSum

#print axioms ForceSum.lsum_rl
#print axioms ForceSum.lsum_const
#print axioms ForceSum.force_weighted

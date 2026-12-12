/-
  ns/RiemannStep.lean — T37 cycle 1878 (goal G860d2, piece b): the change of a Riemann sum under dyadic refinement is
  bounded by the local differences, over any commutative ring with a positive cone (lib/CauchySeq's Close):
    close_cmul    Close e x y, c ≥ 0  ⇒  Close (c·e) (c·x) (c·y)
    close_sumN    Close (e_k) (x_k) (y_k) for k < n  ⇒  Close (Σ e_k) (Σ x_k) (Σ y_k)
    riemann_step  h' ≥ 0, |g_{2k} − f_k| ≤ ε, |g_{2k+1} − f_k| ≤ δ for k < n  ⇒
                  |Σ_{i<2n} h'·g_i − Σ_{k<n} 2h'·f_k| ≤ Σ_{k<n} h'·(ε + δ)
  With ε = the level-to-level coefficient bound at a fixed grid time and δ = ε + one fine step of TimeLipN, the
  Riemann sums S_j form a Cauchy sequence whose limit is the time integral on dyadic grids.
  Lean 4 core plus ns/RiemannRefine, lib/CauchyMul.
-/
import ns.RiemannRefine
import lib.CauchyMul

namespace RiemannStep
open DetChain NSChain LibRing LibCS LibGron LibCauchy RiemannRefine

section Gen
variable {R : Type} (K : CRing R) (P : Pos K)

theorem close_cmul {e x y c : R} (hc : P.nn c) (h : Close K P e x y) : Close K P (K.mul c e) (K.mul c x) (K.mul c y) := by
  constructor
  · rw [show sub K (K.mul c x) (K.mul c y) = K.mul c (sub K x y) by lib_ring]; exact le_mul_left K P hc h.1
  · rw [show sub K (K.mul c y) (K.mul c x) = K.mul c (sub K y x) by lib_ring]; exact le_mul_left K P hc h.2

theorem close_sumN (e x y : Nat → R) : ∀ n, (∀ k, k < n → Close K P (e k) (x k) (y k)) →
    Close K P (sumN K e n) (sumN K x n) (sumN K y n)
  | 0, _ => close_refl K P P.nn_zero K.zero
  | n + 1, h => close_add K P (close_sumN e x y n (fun k hk => h k (Nat.lt_succ_of_lt hk))) (h n (Nat.lt_succ_self n))

theorem sumN_zero : ∀ n, K.zero = sumN K (fun _ => K.zero) n
  | 0 => rfl
  | n + 1 => by show K.zero = K.add (sumN K (fun _ => K.zero) n) K.zero; rw [← sumN_zero n]; lib_ring

theorem riemann_step (h' ε δ : R) (hh : P.nn h') (f g : Nat → R) (n : Nat)
    (h1 : ∀ k, k < n → Close K P ε (g (2 * k)) (f k)) (h2 : ∀ k, k < n → Close K P δ (g (2 * k + 1)) (f k)) :
    Close K P (sumN K (fun _ => K.mul h' (K.add ε δ)) n)
      (sumN K (fun i => K.mul h' (g i)) (2 * n)) (sumN K (fun k => K.mul (K.add h' h') (f k)) n) := by
  apply close_of_sub K P
  have e := refine_diff K h' f g n
  rw [show sub K (sumN K (fun i => K.mul h' (g i)) (2 * n)) (sumN K (fun k => K.mul (K.add h' h') (f k)) n)
      = K.add (sumN K (fun i => K.mul h' (g i)) (2 * n)) (K.neg (sumN K (fun k => K.mul (K.add h' h') (f k)) n)) from rfl, e]
  rw [sumN_zero K n]
  refine close_sumN K P _ _ _ n (fun k hk => ?_)
  have a := close_sub K P (h1 k hk)
  have b := close_sub K P (h2 k hk)
  have c := close_cmul K P hh (close_add K P a b)
  rw [show K.mul h' (K.add K.zero K.zero) = K.zero by lib_ring] at c
  exact c

end Gen
end RiemannStep

#print axioms RiemannStep.close_cmul
#print axioms RiemannStep.close_sumN
#print axioms RiemannStep.riemann_step

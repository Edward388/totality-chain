/-
  ns/SemiWStep2.lean — T37 cycle 830 (goal G540): one weighted step of the semi-implicit scheme over any ring with a
  positive cone (ℚ included). With x_n = hνk_n, h ≥ 0 (no sign needed on w, k, ν), Δ = a' − a, and the rate bound
    Σ w_n a_n (−ν k_n a_n + N_n) ≤ B                  (DyadicLarge.rate_bound gives this for the dyadic N),
  one has the sharper
    Σ w (a'² − a²) + 2 Σ w x a'² ≤ 2hB + Σ w x Δ² + h Σ w Δ N
  (the parallelogram identity x s² + x Δ² = 2x a² + 2x a'² is used exactly, keeping the new-state dissipation).

  Lean 4 core plus ns/SemiWeighted (semi_weighted), ns/DyadicLarge, ns/DyUnique (sumN_ext_g), lib/RingTac.
  The midpoint/state exchange uses the parallelogram identity s² + Δ² = 2a'² + 2a² termwise.
    semi_wstep  the inequality
-/
import ns.SemiWeighted
import ns.DyadicLarge
import ns.DyUnique

namespace SemiWStep2
open DetChain NSChain LibRing DyadicLarge SemiWeighted

section Gen
variable {R : Type} (K : CRing R) (P : Cone K)

theorem semi_wstep2 (w k a a' Nn : Nat → R) (h nu B : R) (N : Nat)
    (hh : P.nn h)
    (st : ∀ n, K.add (a' n) (K.neg (a n)) = K.add (K.neg (K.mul (K.mul h (K.mul nu (k n))) (K.add (a' n) (a n))))
      (K.mul h (Nn n)))
    (rate : Le K P (sumN K (fun n => K.mul (w n) (K.mul (a n) (K.add (K.neg (K.mul nu (K.mul (k n) (a n)))) (Nn n)))) N) B) :
    Le K P (K.add (sumN K (fun n => K.mul (w n) (K.add (K.mul (a' n) (a' n)) (K.neg (K.mul (a n) (a n))))) N)
        (sumN K (fun n => K.mul (w n) (K.mul (K.mul h (K.mul nu (k n))) (K.add (K.mul (a' n) (a' n)) (K.mul (a' n) (a' n))))) N))
      (K.add (K.add (K.mul (K.add h h) B)
          (sumN K (fun n => K.mul (w n) (K.mul (K.mul h (K.mul nu (k n)))
            (K.mul (K.add (a' n) (K.neg (a n))) (K.add (a' n) (K.neg (a n)))))) N))
        (K.mul h (sumN K (fun n => K.mul (w n) (K.mul (K.add (a' n) (K.neg (a n))) (Nn n))) N))) := by
  have id := semi_weighted K w a a' (fun n => K.mul h (K.mul nu (k n))) Nn h st N
  -- abbreviations as sums
  generalize hS1 : sumN K (fun n => K.mul (w n) (K.add (K.mul (a' n) (a' n)) (K.neg (K.mul (a n) (a n))))) N = S1 at id ⊢
  generalize hDs : sumN K (fun n => K.mul (w n) (K.mul (K.mul h (K.mul nu (k n))) (K.mul (K.add (a' n) (a n)) (K.add (a' n) (a n))))) N = Ds at id
  generalize hDd : sumN K (fun n => K.mul (w n) (K.mul (K.mul h (K.mul nu (k n)))
      (K.mul (K.add (a' n) (K.neg (a n))) (K.add (a' n) (K.neg (a n)))))) N = Dd
  generalize hX : sumN K (fun n => K.mul (w n) (K.mul (K.add (a' n) (K.neg (a n))) (Nn n))) N = X at id ⊢
  generalize hY : sumN K (fun n => K.mul (w n) (K.mul (a n) (Nn n))) N = Y at id
  -- Y = Σ w a(−νka + N) + ν Σ w k a² ≤ B + ν Σ w k a²
  let Da : R := sumN K (fun n => K.mul (w n) (K.mul nu (K.mul (k n) (K.mul (a n) (a n))))) N
  have eY : Y = K.add (sumN K (fun n => K.mul (w n) (K.mul (a n) (K.add (K.neg (K.mul nu (K.mul (k n) (a n)))) (Nn n)))) N) Da := by
    rw [← hY, ← sumN_add]
    apply DyUnique.sumN_ext_g
    intro n _; lib_ring
  -- Ds + Dd = 2hν Σ w k a² + Σ w x (2a'²)  (parallelogram, exact)
  generalize hW : sumN K (fun n => K.mul (w n) (K.mul (K.mul h (K.mul nu (k n))) (K.add (K.mul (a' n) (a' n)) (K.mul (a' n) (a' n))))) N = W
  have par : K.add Ds Dd = K.add (K.mul (K.add h h) Da) W := by
    rw [← hDs, ← hDd, ← hW, ← sumN_add, ← sumN_mul_left, ← sumN_add]
    apply DyUnique.sumN_ext_g
    intro n _; lib_ring
  -- assemble: S1 + W = hX + 2hY − Ds + W = hX + 2h(Z + Da) − Ds + W = hX + 2hZ + Dd ≤ hX + 2hB + Dd
  have r2 := le_mul_nn K P (K.add h h) _ _ (P.nn_add _ _ hh hh) rate
  cases r2 with
  | intro e1 he1 =>
    refine ⟨e1, he1.1, ?_⟩
    have hS : S1 = K.add (K.add (K.mul h X) (K.mul (K.add h h) Y)) (K.neg Ds) := by
      have : S1 = K.add (K.add S1 Ds) (K.neg Ds) := by lib_ring
      rw [this, id]
    rw [hS, eY]
    have u1 := he1.2
    generalize sumN K (fun n => K.mul (w n) (K.mul (a n) (K.add (K.neg (K.mul nu (K.mul (k n) (a n)))) (Nn n)))) N = Z at u1 ⊢
    generalize Da = D at par ⊢
    have : K.add (K.add (K.add (K.add (K.mul h X) (K.mul (K.add h h) (K.add Z D))) (K.neg Ds)) W) e1
        = K.add (K.add (K.add (K.mul (K.add h h) Z) e1) (K.add (K.mul (K.add h h) D) W)) (K.add (K.mul h X) (K.neg Ds)) := by
      lib_ring
    rw [this, u1, ← par]; lib_ring

end Gen

end SemiWStep2

#print axioms SemiWStep2.semi_wstep2

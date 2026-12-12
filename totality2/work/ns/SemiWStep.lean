/-
  ns/SemiWStep.lean — T37 cycle 817 (goal G528): one weighted step of the semi-implicit scheme over any ring with a
  positive cone (ℚ included). With x_n = hνk_n, w_n, k_n, h, ν ≥ 0, Δ = a' − a, and the state rate bound
    Σ w_n a_n (−ν k_n a_n + N_n) ≤ B                  (DyadicLarge.rate_bound gives this for the dyadic N),
  one has
    Σ w (a'² − a²) ≤ 2hB + Σ w x Δ² + h Σ w Δ N.
  The dissipation at the midpoint cancels the one at the state up to Σ w x Δ² = O(h²)-type terms.

  Lean 4 core plus ns/SemiWeighted (semi_weighted), ns/DyadicLarge, ns/DyUnique (sumN_ext_g), lib/RingTac.
  The midpoint/state exchange uses the parallelogram identity s² + Δ² = 2a'² + 2a² termwise.
    semi_wstep  the inequality
-/
import ns.SemiWeighted
import ns.DyadicLarge
import ns.DyUnique

namespace SemiWStep
open DetChain NSChain LibRing DyadicLarge SemiWeighted

section Gen
variable {R : Type} (K : CRing R) (P : Cone K)

theorem semi_wstep (w k a a' Nn : Nat → R) (h nu B : R) (N : Nat)
    (hw : ∀ n, P.nn (w n)) (hk : ∀ n, P.nn (k n)) (hh : P.nn h) (hnu : P.nn nu)
    (st : ∀ n, K.add (a' n) (K.neg (a n)) = K.add (K.neg (K.mul (K.mul h (K.mul nu (k n))) (K.add (a' n) (a n))))
      (K.mul h (Nn n)))
    (rate : Le K P (sumN K (fun n => K.mul (w n) (K.mul (a n) (K.add (K.neg (K.mul nu (K.mul (k n) (a n)))) (Nn n)))) N) B) :
    Le K P (sumN K (fun n => K.mul (w n) (K.add (K.mul (a' n) (a' n)) (K.neg (K.mul (a n) (a n))))) N)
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
  -- 2hνΣ w k a² ≤ Ds + Dd  (parallelogram, termwise)
  have par : Le K P (K.mul (K.add h h) Da) (K.add Ds Dd) := by
    rw [← hDs, ← hDd, ← sumN_add, ← sumN_mul_left]
    apply sum_le K P
    intro n
    refine ⟨K.mul (w n) (K.mul (K.mul h (K.mul nu (k n))) (K.add (K.mul (a' n) (a' n)) (K.mul (a' n) (a' n)))),
      P.nn_mul _ _ (hw n) (P.nn_mul _ _ (P.nn_mul _ _ hh (P.nn_mul _ _ hnu (hk n))) (P.nn_add _ _ (P.nn_sq _) (P.nn_sq _))), ?_⟩
    lib_ring
  -- assemble: S1 = hX + 2hY − Ds ≤ hX + 2h(B + Da) − Ds ≤ hX + 2hB + Dd
  have r2 := le_mul_nn K P (K.add h h) _ _ (P.nn_add _ _ hh hh) rate
  cases r2 with
  | intro e1 he1 =>
    cases par with
    | intro e2 he2 =>
      refine ⟨K.add e1 e2, P.nn_add _ _ he1.1 he2.1, ?_⟩
      have hS : S1 = K.add (K.add (K.mul h X) (K.mul (K.add h h) Y)) (K.neg Ds) := by
        have : S1 = K.add (K.add S1 Ds) (K.neg Ds) := by lib_ring
        rw [this, id]
      rw [hS, eY]
      have u1 := he1.2
      have u2 := he2.2
      generalize sumN K (fun n => K.mul (w n) (K.mul (a n) (K.add (K.neg (K.mul nu (K.mul (k n) (a n)))) (Nn n)))) N = Z at u1 ⊢
      generalize Da = D at u2 ⊢
      -- u1: 2h·Z + e1 = 2h·B ;  u2: 2h·D + e2 = Ds + Dd
      have : K.add (K.add (K.add (K.mul h X) (K.mul (K.add h h) (K.add Z D))) (K.neg Ds)) (K.add e1 e2)
          = K.add (K.add (K.add (K.mul (K.add h h) Z) e1) (K.add (K.mul (K.add h h) D) e2)) (K.add (K.mul h X) (K.neg Ds)) := by
        lib_ring
      rw [this, u1, u2]; lib_ring

end Gen

end SemiWStep

#print axioms SemiWStep.semi_wstep

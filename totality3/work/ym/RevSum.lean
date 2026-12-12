/-
  ym/RevSum — T45C-g7d step 4a: reindexing a finite sum by the two time reflections of the periodic box, without
  subtraction:  k ↦ m with k + m + 1 = n (time-like links, plaquette bases), and on [0, 2H) the map 0 ↦ 0,
  a ↦ b with a + b = 2H (space-like links).
    sumR_rev   (∀ k m, k + m + 1 = n → f k = g m) ⇒ Σ_{k<n} f k = Σ_{k<n} g k
    sumR_mir   f 0 = g 0, (∀ a b, 0 < a → 0 < b → a + b = 2H → f a = g b) ⇒ Σ_{k<2H} f k = Σ_{k<2H} g k
  Lean 4 core only, no axioms.
-/
import ym.ExpProdE
import ym.PlaqAlg
import lib.Semi

namespace RevSum

open LibRat LibRing ExpProdE

theorem add_comm' (a b : Q) : ratR.add a b = ratR.add b a := by lib_ring

/-- **the sum is invariant under k ↦ n − 1 − k** -/
theorem sumR_rev : ∀ (n : Nat) (f g : Nat → Q), (∀ k m, k + m + 1 = n → f k = g m) → sumR ratR f n = sumR ratR g n
  | 0, _, _, _ => rfl
  | n + 1, f, g, h => by
    rw [sumR_split ratR g n]
    show ratR.add (sumR ratR f n) (f n) = _
    rw [sumR_rev n f (fun k => g (k + 1)) (fun k m e => h k (m + 1) ((show k + (m + 1) + 1 = k + m + 1 + 1 by lib_nat).trans (congrArg (· + 1) e))),
      h n 0 (by lib_nat), add_comm']

/-- **the sum over [0, 2H) is invariant under 0 ↦ 0, a ↦ 2H − a** -/
theorem sumR_mir : ∀ (H : Nat) (f g : Nat → Q), f 0 = g 0 → (∀ a b, 0 < a → 0 < b → a + b = 2 * H → f a = g b) →
    sumR ratR f (2 * H) = sumR ratR g (2 * H)
  | 0, _, _, _, _ => rfl
  | H + 1, f, g, h0, h => by
    rw [show 2 * (H + 1) = (2 * H + 1) + 1 by lib_nat, sumR_split ratR f, sumR_split ratR g, h0,
      sumR_rev (2 * H + 1) (fun k => f (k + 1)) (fun k => g (k + 1))
        (fun k m e => h (k + 1) (m + 1) (Nat.succ_pos k) (Nat.succ_pos m)
          ((show (k + 1) + (m + 1) = (k + m + 1) + 1 by lib_nat).trans ((congrArg (· + 1) e).trans (by lib_nat))))]

end RevSum

#print axioms RevSum.add_comm'
#print axioms RevSum.sumR_rev
#print axioms RevSum.sumR_mir

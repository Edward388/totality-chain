/-
  ym/SumRot — T45C-g5 step b5: a finite sum over the time slices is invariant under the cyclic time translation
  rho n of ym/TimeShift (k ↦ k + 1 for k < n, n ↦ 0), the reindexing behind the translation invariance of the
  Wilson action of the periodic box.
    sumR_congr   (∀ k < n, f k = g k) ⇒ Σ_{k<n} f k = Σ_{k<n} g k
    sumR_rot     Σ_{k ≤ n} f (rho n k) = Σ_{k ≤ n} f k
  Lean 4 core only, no axioms.
-/
import ym.ExpProdE
import ym.TimeShift

namespace SumRot

open ExpProdE TimeShift

variable {R : Type} (K : DetChain.CRing R)

theorem sumR_congr (f g : Nat → R) : ∀ n, (∀ k, k < n → f k = g k) → sumR K f n = sumR K g n
  | 0, _ => rfl
  | n + 1, h => by
    show K.add (sumR K f n) (f n) = K.add (sumR K g n) (g n)
    rw [sumR_congr f g n (fun k hk => h k (Nat.lt_trans hk (Nat.lt_succ_self n))), h n (Nat.lt_succ_self n)]

/-- **cyclic reindexing** -/
theorem sumR_rot (n : Nat) (f : Nat → R) : sumR K (fun k => f (rho n k)) (n + 1) = sumR K f (n + 1) := by
  obtain ⟨ilt, ieq, _⟩ := rho_all n
  show K.add (sumR K (fun k => f (rho n k)) n) (f (rho n n)) = _
  rw [sumR_split K f n, ieq, sumR_congr K (fun k => f (rho n k)) (fun k => f (k + 1)) n
    (fun k hk => by show f (rho n k) = f (k + 1); rw [ilt k hk]), K.add_comm]

end SumRot

#print axioms SumRot.sumR_congr
#print axioms SumRot.sumR_rot

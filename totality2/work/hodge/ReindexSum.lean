/-
  hodge/ReindexSum.lean — T41 (goal G529e2 b): reindexing a finite Int sum by a map σ that hits every index once.
  If σ j < h for j < h and every x < h has exactly one preimage (Σ_{j<h} [σ j = x] = 1), then
    reindex_sum    Σ_{x<h} F x = Σ_{j<h} F (σ j).
  The two conditions are finite tables (checked by rfl for a given h); the proof is by double counting with
  NegKernel.isum_swap and NegKernel.isum_single. Lean 4 core plus hodge/NegKernel, hand proofs, no axioms.
-/
import hodge.NegKernel

namespace ReindexSum
open LibInt NegCyc NegKernel

/-- [σ j = x] as an integer. -/
def ind (σ : Nat → Nat) (x j : Nat) : Int := cond (Nat.beq (σ j) x) 1 0

theorem beq_self : ∀ a : Nat, Nat.beq a a = true
  | 0 => rfl
  | a + 1 => beq_self a

theorem beq_true : ∀ a b : Nat, Nat.beq a b = true → a = b
  | 0, 0, _ => rfl
  | 0, _ + 1, h => Bool.noConfusion h
  | _ + 1, 0, h => Bool.noConfusion h
  | a + 1, b + 1, h => congrArg Nat.succ (beq_true a b h)

theorem ind_ne (σ : Nat → Nat) (x j : Nat) (h : σ j ≠ x) : ind σ x j = 0 := by
  unfold ind
  cases e : Nat.beq (σ j) x with
  | false => rfl
  | true => exact absurd (beq_true _ _ e) h

theorem ind_eq (σ : Nat → Nat) (j : Nat) : ind σ (σ j) j = 1 := by
  unfold ind
  rw [beq_self]
  rfl

/-- **Reindexing**: Σ_{x<h} F x = Σ_{j<h} F (σ j). -/
theorem reindex_sum (h : Nat) (σ : Nat → Nat) (F : Nat → Int)
    (hrange : ∀ j, j < h → σ j < h) (hcnt : ∀ x, x < h → isum (fun j => 1 * ind σ x j) h = 1) :
    isum F h = isum (fun j => F (σ j)) h := by
  have sw := isum_swap (fun _ => 1) (fun j x => ind σ x j) F h h
  have e1 : isum F h = isum (fun x => isum (fun j => 1 * ind σ x j) h * F x) h :=
    isum_congr_lt _ _ h (fun x hx => by rw [hcnt x hx]; lib_int)
  have e2 : isum (fun j => 1 * isum (fun x => ind σ x j * F x) h) h = isum (fun j => F (σ j)) h :=
    isum_congr_lt _ _ h (fun j hj => by
      show 1 * isum (fun x => ind σ x j * F x) h = F (σ j)
      rw [isum_single (fun x => ind σ x j * F x) (σ j) h (hrange j hj) (fun x _ hx => by
        show ind σ x j * F x = 0
        rw [ind_ne σ x j (fun e => hx e.symm)]
        lib_int)]
      show 1 * (ind σ (σ j) j * F (σ j)) = F (σ j)
      rw [ind_eq]
      lib_int)
  exact e1.trans (sw.symm.trans e2)

end ReindexSum

#print axioms ReindexSum.beq_self
#print axioms ReindexSum.beq_true
#print axioms ReindexSum.ind_ne
#print axioms ReindexSum.ind_eq
#print axioms ReindexSum.reindex_sum

/-
  ym/BlockSum — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 47m-9b2, part 9): two sums over grids of different steps.
  A bump at x in the coordinates of ym/CayLink has a width which depends on x, so the count of grid points near x compares sums of one profile
  over grids whose steps have a ratio p : q.
    sN       Σ_{i < n} f i
    sN_ad    the sum over n + m terms
    al_le    p a ≤ θ Σ_{i < p} b i when a ≤ θ b i for each i < p
    bl_le    **if every a in the block j of q terms is at most θ times every b in the block j of p terms, then p Σ a ≤ θ q Σ b over N blocks**
  So the two sums differ by the ratio q / p of the steps, up to the change θ of the profile over one block.  No profile is treated here.
  Over every ordered commutative ring.  Lean 4 core only, no axioms.
-/
import ym.UVRec
import ym.SU2CharExp

namespace BlockSum

open UVRec (to_sub of_cert nn_add)
open SU2Char (cN)

section
variable {R : Type} (K : DetChain.CRing R) (O : YMChain.ORing K)

/-- the sum of the first n terms -/
def sN (f : Nat → R) : Nat → R
  | 0 => K.zero
  | n + 1 => K.add (sN f n) (f n)

theorem sN_ad (f : Nat → R) (n : Nat) : ∀ m, sN K f (n + m) = K.add (sN K f n) (sN K (fun i => f (n + i)) m)
  | 0 => by
    show sN K f n = K.add (sN K f n) K.zero
    generalize sN K f n = s
    lib_ring
  | m + 1 => by
    show K.add (sN K f (n + m)) (f (n + m)) = K.add (sN K f n) (K.add (sN K (fun i => f (n + i)) m) (f (n + m)))
    rw [sN_ad f n m, K.add_assoc]

/-- one term against a block -/
theorem al_le (a θ : R) (b : Nat → R) : ∀ p, (∀ i, i < p → O.le a (K.mul θ (b i))) → O.le (K.mul (cN K p) a) (K.mul θ (sN K b p))
  | 0, _ => by
    have e : K.mul (cN K 0) a = K.mul θ (sN K b 0) := by
      show K.mul K.zero a = K.mul θ K.zero
      lib_ring
    rw [e]
    exact O.le_refl _
  | p + 1, h => by
    have i := to_sub K O _ _ (al_le a θ b p (fun i hi => h i (Nat.lt_succ_of_lt hi)))
    have j := to_sub K O _ _ (h p (Nat.lt_succ_self p))
    show O.le (K.mul (K.add K.one (cN K p)) a) (K.mul θ (K.add (sN K b p) (b p)))
    exact of_cert K O _ _ _ (nn_add K O _ _ i j) (by lib_ring)

/-- a block against a number -/
theorem bk_le (P s : R) (a : Nat → R) : ∀ q, (∀ i, i < q → O.le (K.mul P (a i)) s) → O.le (K.mul P (sN K a q)) (K.mul (cN K q) s)
  | 0, _ => by
    have e : K.mul P (sN K a 0) = K.mul (cN K 0) s := by
      show K.mul P K.zero = K.mul K.zero s
      lib_ring
    rw [e]
    exact O.le_refl _
  | q + 1, h => by
    have i := to_sub K O _ _ (bk_le P s a q (fun i hi => h i (Nat.lt_succ_of_lt hi)))
    have j := to_sub K O _ _ (h q (Nat.lt_succ_self q))
    show O.le (K.mul P (K.add (sN K a q) (a q))) (K.mul (K.add K.one (cN K q)) s)
    exact of_cert K O _ _ _ (nn_add K O _ _ i j) (by lib_ring)

/-- **the comparison of the two grids** -/
theorem bl_le (a b : Nat → R) (θ : R) (p q : Nat) : ∀ N, (∀ j, j < N → ∀ i, i < q → ∀ i', i' < p → O.le (a (q * j + i)) (K.mul θ (b (p * j + i')))) →
    O.le (K.mul (cN K p) (sN K a (q * N))) (K.mul (cN K q) (K.mul θ (sN K b (p * N))))
  | 0, _ => by
    have e : K.mul (cN K p) (sN K a (q * 0)) = K.mul (cN K q) (K.mul θ (sN K b (p * 0))) := by
      show K.mul (cN K p) K.zero = K.mul (cN K q) (K.mul θ K.zero)
      lib_ring
    rw [e]
    exact O.le_refl _
  | N + 1, h => by
    have i := to_sub K O _ _ (bl_le a b θ p q N (fun j hj => h j (Nat.lt_succ_of_lt hj)))
    have g := to_sub K O _ _ (bk_le K O (cN K p) (K.mul θ (sN K (fun i => b (p * N + i)) p)) (fun i => a (q * N + i)) q
      (fun i hi => al_le K O _ θ _ p (fun i' hi' => h N (Nat.lt_succ_self N) i hi i' hi')))
    show O.le (K.mul (cN K p) (sN K a (q * N + q))) (K.mul (cN K q) (K.mul θ (sN K b (p * N + p))))
    rw [sN_ad, sN_ad]
    exact of_cert K O _ _ _ (nn_add K O _ _ i g) (by lib_ring)
end

end BlockSum
#print axioms BlockSum.sN_ad
#print axioms BlockSum.al_le
#print axioms BlockSum.bk_le
#print axioms BlockSum.bl_le

/-
  lib/SU2LevelThree.lean — T46 shared library: the genus 3 count of SU(2) at level k in closed form
  (lib/SU2LevelHandle, lib/SU2LevelGreen).
    tri_split     f symmetric on [0, M)  ->  Σ_(i,n<M) f i n + Σ_(i<M) f i i = 2 Σ_(n<M) Σ_(i≤n) f i n
    Sq, Dq        Σ_(i,n≤k) phi (Hd k i n),  Σ_(i≤k) phi (Hd k i i)
    sq_rec        phi 0 = 0  ->  Sq phi (k + 2) = Sq phi k + Dq phi k + Dq phi (k + 2)
    W_val         30 Σ_(i<M) (i+1)^2 (M−i+c)^2 as a polynomial in M and c
    Dq_val        30 Σ_(i≤k) (Hd k i i)^2 = (k+1)(k+2)(k+3)((k+2)^2 + 1)
    genus_three   180 Zg k 3 = (k+1)(k+2)^2(k+3)((k+2)^2 + 11)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.SU2LevelGreen

namespace LibSU2LevelThree
open LibSU2WalkImages LibSU2PathCK LibSU2LevelMoments LibSU2LevelCG LibSU2LevelFree LibSU2LevelCount
  LibSU2LevelHandle LibSU2LevelLow LibSU2LevelGreen LibSU2LevelRefl

/-- Sum over the triangle i ≤ n < M. -/
def tri (f : Nat → Nat → Nat) (M : Nat) : Nat := sN (fun n => sN (fun i => f i n) (n + 1)) M

/-- **A symmetric square is two triangles minus the diagonal.** -/
theorem tri_split (f : Nat → Nat → Nat) : ∀ M, (∀ i n, i < M → n < M → f i n = f n i) →
    sN (fun i => sN (f i) M) M + sN (fun i => f i i) M = 2 * tri f M
  | 0, _ => rfl
  | M + 1, h => by
    have ih := tri_split f M (fun i n hi hn => h i n (Nat.lt_succ_of_lt hi) (Nat.lt_succ_of_lt hn))
    have a : sN (fun i => sN (f i) (M + 1)) (M + 1)
        = sN (fun i => sN (f i) M) M + sN (fun i => f i M) M + (sN (fun i => f i M) M + f M M) := by
      show sN (fun i => sN (f i) M + f i M) M + (sN (f M) M + f M M) = _
      rw [sN_add, sN_congr_lt (f M) (fun i => f i M) M (fun i hi => h M i (Nat.lt_succ_self M) (Nat.lt_succ_of_lt hi))]
    have b : tri f (M + 1) = tri f M + (sN (fun i => f i M) M + f M M) := rfl
    rw [a, b]
    show _ + (sN (fun i => f i i) M + f M M) = _
    generalize sN (fun i => f i M) M = u; generalize f M M = v
    have e : sN (fun i => sN (f i) M) M + u + (u + v) + (sN (fun i => f i i) M + v)
        = (sN (fun i => sN (f i) M) M + sN (fun i => f i i) M) + 2 * (u + v) := by
      generalize sN (fun i => sN (f i) M) M = x; generalize sN (fun i => f i i) M = y; lib_nat
    rw [e, ih]; generalize tri f M = t; lib_nat

def Sq (phi : Nat → Nat) (k : Nat) : Nat := sN (fun i => sN (fun n => phi (Hd k i n)) (k + 1)) (k + 1)
def Dq (phi : Nat → Nat) (k : Nat) : Nat := sN (fun i => phi (Hd k i i)) (k + 1)

theorem Sq_tri (phi : Nat → Nat) (k : Nat) : Sq phi k + Dq phi k = 2 * tri (fun i n => phi (Hd k i n)) (k + 1) :=
  tri_split (fun i n => phi (Hd k i n)) (k + 1) (fun i n hi hn =>
    congrArg phi (Hd_symm k i n (Nat.le_of_lt_succ hi) (Nat.le_of_lt_succ hn)))

/-- **Above the diagonal the entries depend on i and k − n only.** -/
theorem Hd_shift (k i m : Nat) (hi : i ≤ m) (hm : m ≤ k) : Hd (k + 2) i (m + 2) = Hd k i m := by
  match parity (i + m) with
  | Or.inr ⟨p, e⟩ =>
    rw [Hd_odd k i m p (Nat.le_trans hi hm) hm e,
      Hd_odd (k + 2) i (m + 2) (p + 1) (Nat.le_trans (Nat.le_trans hi hm) (Nat.le_add_right k 2)) (Nat.add_le_add_right hm 2)
        (by rw [← Nat.add_assoc, e]; lib_nat)]
  | Or.inl ⟨p, e⟩ =>
    match Nat.le.dest hm with
    | ⟨d, hd⟩ =>
      rw [← hd, Hd_val i m d p hi e, show m + d + 2 = m + 2 + d by lib_nat]
      exact Hd_val i (m + 2) d (p + 1) (Nat.le_trans hi (Nat.le_add_right m 2)) (by rw [← Nat.add_assoc, e]; lib_nat)

/-- The first two terms of a sum. -/
theorem front2 (F : Nat → Nat) (M : Nat) : sN F (M + 1 + 1) = F 0 + F 1 + sN (fun m => F (m + 1 + 1)) M := by
  rw [sN_front F (M + 1), sN_front (fun r => F (r + 1)) M]; exact (Nat.add_assoc _ _ _).symm

/-- **The triangle at level k + 2 is the triangle at level k and the diagonal.** -/
theorem tri_shift (phi : Nat → Nat) (h0 : phi 0 = 0) (k : Nat) :
    tri (fun i n => phi (Hd (k + 2) i n)) (k + 2 + 1) = tri (fun i n => phi (Hd k i n)) (k + 1) + Dq phi (k + 2) := by
  refine (front2 (fun n => sN (fun i => phi (Hd (k + 2) i n)) (n + 1)) (k + 1)).trans ?_
  refine Eq.trans ?_ (congrArg (tri (fun i n => phi (Hd k i n)) (k + 1) + ·) (front2 (fun i => phi (Hd (k + 2) i i)) (k + 1)).symm)
  have z : Hd (k + 2) 0 1 = 0 := Hd_odd (k + 2) 0 1 0 (Nat.zero_le _) (Nat.le_add_left 1 (k + 1)) rfl
  have r : sN (fun m => sN (fun i => phi (Hd (k + 2) i (m + 1 + 1))) (m + 1 + 1 + 1)) (k + 1)
      = sN (fun m => sN (fun i => phi (Hd k i m)) (m + 1)) (k + 1) + sN (fun m => phi (Hd (k + 2) (m + 1 + 1) (m + 1 + 1))) (k + 1) := by
    rw [← sN_add]
    refine sN_congr_lt _ _ _ (fun m hm => ?_)
    show sN (fun i => phi (Hd (k + 2) i (m + 2))) (m + 1) + phi (Hd (k + 2) (m + 1) (m + 2)) + phi (Hd (k + 2) (m + 2) (m + 2)) = _
    have hm' : m ≤ k := Nat.le_of_lt_succ hm
    rw [Hd_odd (k + 2) (m + 1) (m + 2) (m + 1) (Nat.succ_le_succ (Nat.le_succ_of_le hm')) (Nat.add_le_add_right hm' 2) (by lib_nat), h0,
      sN_congr_lt (fun i => phi (Hd (k + 2) i (m + 2))) (fun i => phi (Hd k i m)) (m + 1) (fun i hi => by
        rw [Hd_shift k i m (Nat.le_of_lt_succ hi) hm'])]
    rfl
  show (0 + phi (Hd (k + 2) 0 0)) + (0 + phi (Hd (k + 2) 0 1) + phi (Hd (k + 2) 1 1))
      + sN (fun m => sN (fun i => phi (Hd (k + 2) i (m + 1 + 1))) (m + 1 + 1 + 1)) (k + 1)
    = sN (fun m => sN (fun i => phi (Hd k i m)) (m + 1)) (k + 1)
      + (phi (Hd (k + 2) 0 0) + phi (Hd (k + 2) 1 1) + sN (fun m => phi (Hd (k + 2) (m + 1 + 1) (m + 1 + 1))) (k + 1))
  rw [r, z, h0]
  generalize phi (Hd (k + 2) 0 0) = a; generalize phi (Hd (k + 2) 1 1) = b
  generalize sN (fun m => sN (fun i => phi (Hd k i m)) (m + 1)) (k + 1) = c
  generalize sN (fun m => phi (Hd (k + 2) (m + 1 + 1) (m + 1 + 1))) (k + 1) = d; lib_nat

/-- **Recursion in the level for sums over all entries.** -/
theorem sq_rec (phi : Nat → Nat) (h0 : phi 0 = 0) (k : Nat) : Sq phi (k + 2) = Sq phi k + Dq phi k + Dq phi (k + 2) := by
  have a := Sq_tri phi (k + 2)
  rw [tri_shift phi h0 k] at a
  have b := Sq_tri phi k
  refine add_cancel_l (Dq phi (k + 2)) _ _ ?_
  rw [Nat.add_comm (Dq phi (k + 2)) (Sq phi (k + 2)), a, b]
  generalize tri (fun i n => phi (Hd k i n)) (k + 1) = t; generalize Dq phi (k + 2) = d; lib_nat

/-- Σ_(i<M) ((i + 1)(M − i + c))^2. -/
def W : Nat → Nat → Nat
  | 0 => fun _ => 0
  | M + 1 => fun c => W M (c + 1) + (M + 1) * (c + 1) * ((M + 1) * (c + 1))

theorem W_sum (w : Nat → Nat) : ∀ M c, (∀ i d, i + d + 1 = M → w i = (i + 1) * (d + 1 + c) * ((i + 1) * (d + 1 + c))) → sN w M = W M c
  | 0, _, _ => rfl
  | M + 1, c, h => by
    show sN w M + w M = W M (c + 1) + (M + 1) * (c + 1) * ((M + 1) * (c + 1))
    rw [W_sum w M (c + 1) (fun i d e => by
        rw [h i (d + 1) (congrArg (· + 1) e), show d + 1 + 1 + c = d + 1 + (c + 1) by lib_nat]),
      h M 0 rfl, show 0 + 1 + c = c + 1 by lib_nat]

/-- **The quintic sum.** -/
theorem W_val : ∀ M c, 30 * W M c = M * (M + 1) * (M + 2) * ((M + 1) * (M + 1) + 1) + 5 * c * M * (M + 1) * (M + 1) * (M + 2)
    + 5 * c * c * M * (M + 1) * (2 * M + 1)
  | 0, c => by show 0 = _; lib_nat
  | M + 1, c => by
    show 30 * (W M (c + 1) + (M + 1) * (c + 1) * ((M + 1) * (c + 1))) = _
    rw [Nat.mul_add, W_val M (c + 1)]; lib_nat

/-- **Squares on the diagonal.** -/
theorem Dq_val (k : Nat) : 30 * Dq (fun x => x * x) k = (k + 1) * (k + 2) * (k + 3) * ((k + 2) * (k + 2) + 1) := by
  have e : Dq (fun x => x * x) k = W (k + 1) 0 := W_sum _ (k + 1) 0 (fun i d h => by
    show Hd k i i * Hd k i i = _
    rw [← Nat.succ.inj h, Hd_val i i d i (Nat.le_refl i) rfl])
  rw [e, W_val]; lib_nat

/-- Both sides of the two-step induction through the product of five consecutive numbers. -/
theorem assemble (a b c d e : Nat) (h1 : b * (b * b + 11) + 6 * (b * b + 1) = c * d * e)
    (h2 : d * (d * d + 11) = a * b * c + 6 * (d * d + 1)) :
    a * b * b * c * (b * b + 11) + 6 * (a * b * c * (b * b + 1)) + 6 * (c * d * e * (d * d + 1)) = c * d * d * e * (d * d + 11) := by
  have l : a * b * b * c * (b * b + 11) + 6 * (a * b * c * (b * b + 1)) = a * b * c * (b * (b * b + 11) + 6 * (b * b + 1)) := by
    generalize b * b + 11 = x; generalize b * b + 1 = y; lib_nat
  have r : c * d * d * e * (d * d + 11) = c * d * e * (d * (d * d + 11)) := by generalize d * d + 11 = x; lib_nat
  rw [l, r, h1, h2]; generalize d * d + 1 = y; lib_nat

/-- **Genus 3: 180 Z_3 = (k+1)(k+2)^2(k+3)((k+2)^2 + 11).** -/
theorem genus_three' : ∀ k, 180 * Sq (fun x => x * x) k = (k + 1) * (k + 2) * (k + 2) * (k + 3) * ((k + 2) * (k + 2) + 11)
  | 0 => by decide
  | 1 => by decide
  | k + 2 => by
    have a := Dq_val k
    have b := Dq_val (k + 2)
    have l : ∀ x y z : Nat, 180 * (x + y + z) = 180 * x + 6 * (30 * y) + 6 * (30 * z) := fun x y z => by lib_nat
    rw [sq_rec (fun x => x * x) rfl k, l, a, b, genus_three' k]
    exact assemble (k + 1) (k + 2) (k + 3) (k + 4) (k + 5) (by lib_nat) (by lib_nat)

theorem genus_three (k : Nat) : 180 * Zg k 3 = (k + 1) * (k + 2) * (k + 2) * (k + 3) * ((k + 2) * (k + 2) + 11) := by
  rw [three_sq k]; exact genus_three' k

end LibSU2LevelThree

#print axioms LibSU2LevelThree.tri_split
#print axioms LibSU2LevelThree.Sq_tri
#print axioms LibSU2LevelThree.Hd_shift
#print axioms LibSU2LevelThree.front2
#print axioms LibSU2LevelThree.tri_shift
#print axioms LibSU2LevelThree.assemble
#print axioms LibSU2LevelThree.sq_rec
#print axioms LibSU2LevelThree.W_sum
#print axioms LibSU2LevelThree.W_val
#print axioms LibSU2LevelThree.Dq_val
#print axioms LibSU2LevelThree.genus_three'
#print axioms LibSU2LevelThree.genus_three

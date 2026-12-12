/-
  hodge/HalfPair.lean — T41 (goal G529b, piece: pairing a ↔ p − a), over a commutative ring. For a function f on
  0, …, p − 1 (p = 2q + 1) with f(0) = 0 and f(p − a) = −f(a), and weights w with w(p − a) = P − w(a):
    sum_shift   Σ_{i<m+1} g(i) = g(0) + Σ_{i<m} g(i + 1),
    sum_split   Σ_{i<n+m} g(i) = Σ_{i<n} g(i) + Σ_{i<m} g(n + i),
    sum_rev     Σ_{i<m} g(i) = Σ_{j<m} g′(j) when g(i) = g′(j) for i + j + 1 = m,
    half_pair   Σ_{a<p} w(a) f(a) = Σ_{a<q+1} (2w(a) − P) f(a).
  With f = χ odd and w = a this is S = 2T − pH, the first step of S·(χ̄(2) − 2) = p·H (HODGE_LOG cycle 2034).

  Lean 4 core plus NSChain (sumN), lib/RingTac.
-/
import NSChain
import lib.RingTac

namespace HalfPair
open DetChain NSChain LibRing

section Gen
variable {R : Type} (K : CRing R)

theorem sum_shift (g : Nat → R) : ∀ m : Nat, sumN K g (m + 1) = K.add (g 0) (sumN K (fun i => g (i + 1)) m)
  | 0 => by show K.add K.zero (g 0) = K.add (g 0) K.zero; lib_ring
  | m + 1 => by
    show K.add (sumN K g (m + 1)) (g (m + 1)) = K.add (g 0) (K.add (sumN K (fun i => g (i + 1)) m) (g (m + 1)))
    rw [sum_shift g m]; lib_ring

theorem sum_split (g : Nat → R) (n : Nat) : ∀ m : Nat,
    sumN K g (n + m) = K.add (sumN K g n) (sumN K (fun i => g (n + i)) m)
  | 0 => by show sumN K g n = K.add (sumN K g n) K.zero; lib_ring
  | m + 1 => by
    show K.add (sumN K g (n + m)) (g (n + m)) = K.add (sumN K g n) (K.add (sumN K (fun i => g (n + i)) m) (g (n + m)))
    rw [sum_split g n m]; lib_ring

theorem sum_rev : ∀ (m : Nat) (g g' : Nat → R), (∀ i j, i + j + 1 = m → g i = g' j) → sumN K g m = sumN K g' m
  | 0, _, _, _ => rfl
  | m + 1, g, g', h => by
    rw [sum_shift K g' m]
    have ih := sum_rev m g (fun j => g' (j + 1)) (fun i j hij => h i (j + 1) (congrArg (· + 1) hij))
    have h0 : g m = g' 0 := h m 0 rfl
    show K.add (sumN K g m) (g m) = K.add (g' 0) (sumN K (fun i => g' (i + 1)) m)
    rw [ih, h0]; lib_ring

/-- (q + 1 + i) + (j + 1) = q + q + 1 when i + j + 1 = q -/
theorem nat_pair (q i j : Nat) (h : i + j + 1 = q) : q + 1 + i + (j + 1) = q + q + 1 := by
  rw [Nat.add_assoc (q + 1) i (j + 1)]
  show q + 1 + (i + j + 1) = q + q + 1
  rw [h, Nat.add_right_comm q 1 q]

/-- **Σ_{a<p} w(a) f(a) = Σ_{a<q+1} (2w(a) − P) f(a)** (p = 2q + 1) -/
theorem half_pair (q : Nat) (f w : Nat → R) (P : R) (hf0 : f 0 = K.zero)
    (hf : ∀ a b, a + b = q + q + 1 → f b = K.neg (f a))
    (hw : ∀ a b, a + b = q + q + 1 → w b = K.add P (K.neg (w a))) :
    sumN K (fun a => K.mul (w a) (f a)) (q + 1 + q)
      = sumN K (fun a => K.mul (K.add (K.add (w a) (w a)) (K.neg P)) (f a)) (q + 1) := by
  rw [sum_split K _ (q + 1) q]
  show K.add (sumN K (fun a => K.mul (w a) (f a)) (q + 1)) (sumN K (fun i => K.mul (w (q + 1 + i)) (f (q + 1 + i))) q)
    = _
  -- reverse the upper half: index q + 1 + i ↔ j + 1 with i + j + 1 = q
  have hr := sum_rev K q (fun i => K.mul (w (q + 1 + i)) (f (q + 1 + i)))
    (fun j => K.mul (K.add P (K.neg (w (j + 1)))) (K.neg (f (j + 1))))
    (fun i j hij => by
      have e := nat_pair q i j hij
      show K.mul (w (q + 1 + i)) (f (q + 1 + i)) = K.mul (K.add P (K.neg (w (j + 1)))) (K.neg (f (j + 1)))
      rw [hw (j + 1) (q + 1 + i) ((Nat.add_comm (j + 1) (q + 1 + i)).trans e),
        hf (j + 1) (q + 1 + i) ((Nat.add_comm (j + 1) (q + 1 + i)).trans e)])
  rw [hr, sum_shift K _ q, sum_shift K _ q]
  show K.add (K.add (K.mul (w 0) (f 0)) (sumN K (fun i => K.mul (w (i + 1)) (f (i + 1))) q))
      (sumN K (fun j => K.mul (K.add P (K.neg (w (j + 1)))) (K.neg (f (j + 1)))) q)
    = K.add (K.mul (K.add (K.add (w 0) (w 0)) (K.neg P)) (f 0))
      (sumN K (fun i => K.mul (K.add (K.add (w (i + 1)) (w (i + 1))) (K.neg P)) (f (i + 1))) q)
  rw [hf0]
  have e2 : ∀ i, K.add (K.mul (w (i + 1)) (f (i + 1))) (K.mul (K.add P (K.neg (w (i + 1)))) (K.neg (f (i + 1))))
      = K.mul (K.add (K.add (w (i + 1)) (w (i + 1))) (K.neg P)) (f (i + 1)) := fun i => by lib_ring
  have hs : sumN K (fun i => K.mul (K.add (K.add (w (i + 1)) (w (i + 1))) (K.neg P)) (f (i + 1))) q
      = K.add (sumN K (fun i => K.mul (w (i + 1)) (f (i + 1))) q)
        (sumN K (fun j => K.mul (K.add P (K.neg (w (j + 1)))) (K.neg (f (j + 1)))) q) := by
    rw [← sumN_ext K _ _ e2 q]; exact sumN_add K _ _ q
  rw [hs]
  lib_ring

end Gen

end HalfPair

#print axioms HalfPair.sum_shift
#print axioms HalfPair.sum_split
#print axioms HalfPair.sum_rev
#print axioms HalfPair.nat_pair
#print axioms HalfPair.half_pair

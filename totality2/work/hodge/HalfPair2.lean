/-
  hodge/HalfPair2.lean — T41 (goal G529b-q, piece 2): the even/odd rearrangement, over a commutative ring. For f on
  0, …, p − 1 (p = 2q + 1) with f(0) = 0, f(p − a) = −f(a), f(2a) = c·f(a), and weights with w(p − a) = P − w(a),
  w(2a) = 2w(a):
    sum_eo     Σ_{b<2m} F(b) = Σ_{a<m} (F(2a) + F(2a + 1)),
    even_odd   Σ_{b<p} w(b) f(b) = c · Σ_{a<q+1} (4w(a) − P) f(a).
  With f = χ odd, c = χ(2), w = a and HalfPair.half_pair (S = 2T − pH): S = c(4T − pH) = c(2S + pH) − cpH + … , i.e.
  S·(χ̄(2) − 2) = p·H.

  Lean 4 core plus hodge/HalfPair.
-/
import hodge.HalfPair

namespace HalfPair2
open DetChain NSChain LibRing HalfPair

section Gen
variable {R : Type} (K : CRing R)

def ev (w f : Nat → R) (c : R) (a : Nat) : R := K.mul (K.add (w a) (w a)) (K.mul c (f a))
def od (w f : Nat → R) (c P : R) (a : Nat) : R := K.mul (K.add P (K.neg (K.add (w a) (w a)))) (K.neg (K.mul c (f a)))
def tm (w f : Nat → R) (P : R) (a : Nat) : R :=
  K.mul (K.add (K.add (K.add (w a) (w a)) (K.add (w a) (w a))) (K.neg P)) (f a)

theorem sum_eo (F : Nat → R) : ∀ m : Nat, sumN K F (2 * m) = sumN K (fun a => K.add (F (2 * a)) (F (2 * a + 1))) m
  | 0 => rfl
  | m + 1 => by
    show K.add (K.add (sumN K F (2 * m)) (F (2 * m))) (F (2 * m + 1))
      = K.add (sumN K (fun a => K.add (F (2 * a)) (F (2 * a + 1))) m) (K.add (F (2 * m)) (F (2 * m + 1)))
    rw [sum_eo F m]; lib_ring

/-- 2a + 1 + 2(j + 1) = 2q + 1 when a + j + 1 = q -/
theorem nat_eo (q a j : Nat) (h : a + j + 1 = q) : 2 * a + 1 + 2 * (j + 1) = 2 * q + 1 := by
  rw [← h]
  show 2 * a + 1 + 2 * (j + 1) = 2 * (a + j) + 2 + 1
  rw [Nat.left_distrib 2 a j]
  exact congrArg (fun x => Nat.succ (Nat.succ x)) (Nat.succ_add (2 * a) (2 * j))

/-- **Σ_{b<2q+1} w(b) f(b) = c Σ_{a<q+1} (4w(a) − P) f(a)** -/
theorem even_odd (q : Nat) (f w : Nat → R) (c P : R) (hf0 : f 0 = K.zero)
    (hf : ∀ a b, a + b = 2 * q + 1 → f b = K.neg (f a))
    (hw : ∀ a b, a + b = 2 * q + 1 → w b = K.add P (K.neg (w a)))
    (h2f : ∀ a, f (2 * a) = K.mul c (f a)) (h2w : ∀ a, w (2 * a) = K.add (w a) (w a)) :
    sumN K (fun b => K.mul (w b) (f b)) (2 * q + 1) = K.mul c (sumN K (tm K w f P) (q + 1)) := by
  have hsplit : sumN K (fun b => K.mul (w b) (f b)) (2 * q + 1)
      = K.add (K.add (sumN K (fun a => K.mul (w (2 * a)) (f (2 * a))) q)
          (sumN K (fun a => K.mul (w (2 * a + 1)) (f (2 * a + 1))) q)) (K.mul (w (2 * q)) (f (2 * q))) := by
    show K.add (sumN K (fun b => K.mul (w b) (f b)) (2 * q)) (K.mul (w (2 * q)) (f (2 * q))) = _
    rw [sum_eo K _ q]
    exact congrArg (fun x => K.add x (K.mul (w (2 * q)) (f (2 * q))))
      (sumN_add K (fun a => K.mul (w (2 * a)) (f (2 * a))) (fun a => K.mul (w (2 * a + 1)) (f (2 * a + 1))) q)
  have hE : ∀ a, K.mul (w (2 * a)) (f (2 * a)) = ev K w f c a := fun a => by
    show K.mul (w (2 * a)) (f (2 * a)) = K.mul (K.add (w a) (w a)) (K.mul c (f a))
    rw [h2w a, h2f a]
  have hO := sum_rev K q (fun a => K.mul (w (2 * a + 1)) (f (2 * a + 1))) (fun j => od K w f c P (j + 1))
    (fun a j haj => by
      have e := (Nat.add_comm (2 * (j + 1)) (2 * a + 1)).trans (nat_eo q a j haj)
      show K.mul (w (2 * a + 1)) (f (2 * a + 1))
        = K.mul (K.add P (K.neg (K.add (w (j + 1)) (w (j + 1))))) (K.neg (K.mul c (f (j + 1))))
      rw [hw (2 * (j + 1)) (2 * a + 1) e, hf (2 * (j + 1)) (2 * a + 1) e, h2w (j + 1), h2f (j + 1)])
  have hG0 : od K w f c P 0 = K.zero := by
    show K.mul (K.add P (K.neg (K.add (w 0) (w 0)))) (K.neg (K.mul c (f 0))) = K.zero
    rw [hf0]; lib_ring
  have hGs := sum_shift K (od K w f c P) q
  rw [hG0] at hGs
  have hEG : ∀ a, K.add (ev K w f c a) (od K w f c P a) = K.mul c (tm K w f P a) := fun a => by
    show K.add (K.mul (K.add (w a) (w a)) (K.mul c (f a)))
        (K.mul (K.add P (K.neg (K.add (w a) (w a)))) (K.neg (K.mul c (f a))))
      = K.mul c (K.mul (K.add (K.add (K.add (w a) (w a)) (K.add (w a) (w a))) (K.neg P)) (f a))
    lib_ring
  rw [hsplit, sumN_ext K (fun a => K.mul (w (2 * a)) (f (2 * a))) (ev K w f c) hE q, hO, hE q,
    ← sumN_mul_left K c (tm K w f P) (q + 1),
    ← sumN_ext K (fun a => K.add (ev K w f c a) (od K w f c P a)) (fun n => K.mul c (tm K w f P n)) hEG (q + 1),
    sumN_add K (ev K w f c) (od K w f c P) (q + 1), hGs]
  show K.add (K.add (sumN K (ev K w f c) q) (sumN K (fun j => od K w f c P (j + 1)) q)) (ev K w f c q)
    = K.add (K.add (sumN K (ev K w f c) q) (ev K w f c q)) (K.add K.zero (sumN K (fun i => od K w f c P (i + 1)) q))
  lib_ring

end Gen

end HalfPair2

#print axioms HalfPair2.sum_eo
#print axioms HalfPair2.nat_eo
#print axioms HalfPair2.even_odd

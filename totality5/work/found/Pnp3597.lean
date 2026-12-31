/-
  T330 piece 3597. found/Pnp3597 -- H67 route (i), step 8f-7c (path P6): the hash test as a Lautemann statement.
  For a set S of strings of length n and the single-seed hash test hitZ m n S on seeds of length l = m n + m
  (Pnp2644): if |S| >= 2^m 2^c then r shifts make some shifted seed hit at every seed, provided l < c r in the form
  2^l (2^l)^r < (2^l)^r (2^c)^r (hit_big, from miss_frac and lau_big); if |S| 2^c <= 2^m and r < 2^c then for any r
  shifts of length l some seed has no shifted hit (hit_small, from hit_frac and lau_small). So the statement
  "some r shifts give a hit at every seed" is true for large S and false for small S, with no seed fixed in advance.
    * not_hit, pow_lt, hit_big, hit_small.
  CIC dependence: none.
-/
import found.Pnp3596
import found.Pnp2644
import found.Pnp3505
import found.Pnp2670
import found.Owf120
namespace Found.Pnp3597
set_option autoImplicit false
open Found.Owf1 (count)
open Found.Pnp8 (allBits InL)
open Found.Pnp9 (pow2)
open Found.Pnp2644 (hitZ missZ)
open Found.Pnp3596 (anyS)

theorem not_hit (m n : Nat) (S : List (List Bool)) (A : List (List Bool)) :
    count (fun x => !(hitZ m n S x)) A = count (missZ m n S) A :=
  Found.Owf3.count_ext _ _ (fun x => by show (!(!(missZ m n S x))) = missZ m n S x; cases missZ m n S x <;> rfl) A

/-- **W M^r < W^r when C M <= W and W W^r < W^r C^r.** -/
theorem pow_lt (W M C r : Nat) (h1 : C * M <= W) (h2 : W * W ^ r < W ^ r * C ^ r) : W * M ^ r < W ^ r := by
  have hp : C ^ r * M ^ r <= W ^ r := by
    rw [← Found.Pnp3505.mul_pow']; exact Found.Pnp2670.pow_mono _ _ h1 r
  cases Nat.lt_or_ge (W * M ^ r) (W ^ r) with
  | inl h => exact h
  | inr h =>
    have a : W ^ r * C ^ r <= W * M ^ r * C ^ r := Nat.mul_le_mul_right _ h
    have b : W * M ^ r * C ^ r <= W * W ^ r := by
      rw [Found.Owf10.mul_assoc', Nat.mul_comm (M ^ r)]
      exact Nat.mul_le_mul_left _ hp
    exact absurd (Nat.lt_of_lt_of_le h2 (Nat.le_trans a b)) (Nat.lt_irrefl _)

/-- **large S: some r shifts give a hit at every seed.** -/
theorem hit_big (m n c r : Nat) (S : List (List Bool)) (hS : forall x, InL x S -> x.length = n)
    (hD : Found.Owf8.sumL (fun x => count (fun x' => Found.Owf1.beqL x' x) S) S = count (fun _ => true) S)
    (hK : pow2 m * pow2 c <= count (fun _ => true) S)
    (hr : 2 ^ (m * n + m) * (2 ^ (m * n + m)) ^ r < (2 ^ (m * n + m)) ^ r * (2 ^ c) ^ r) :
    Exists fun ss : List (List Bool) => ss.length = r /\ (forall s, List.Mem s ss -> s.length = m * n + m) /\
      forall g, List.Mem g (allBits (m * n + m)) -> anyS (hitZ m n S) ss g = true := by
  have hm := Found.Pnp2644.miss_frac m n c S hS hD hK
  rw [Found.Owf120.pow2_pow, Found.Owf120.pow2_pow] at hm
  refine Found.Pnp3596.lau_big (m * n + m) r (hitZ m n S) ?_
  rw [not_hit]
  exact pow_lt _ _ _ r hm hr

/-- **small S: for any r < 2^c shifts some seed has no shifted hit.** -/
theorem hit_small (m n c : Nat) (S : List (List Bool)) (hS : forall x, InL x S -> x.length = n)
    (hK : count (fun _ => true) S * pow2 c <= pow2 m) (ss : List (List Bool))
    (hss : forall s, List.Mem s ss -> s.length = m * n + m) (hr : ss.length < 2 ^ c) :
    Exists fun g => List.Mem g (allBits (m * n + m)) /\ anyS (hitZ m n S) ss g = false := by
  have hh := Found.Pnp2644.hit_frac m n c S hS hK
  rw [Found.Owf120.pow2_pow, Found.Owf120.pow2_pow] at hh
  refine Found.Pnp3596.lau_small (m * n + m) (hitZ m n S) ss hss ?_
  cases hc : count (hitZ m n S) (allBits (m * n + m)) with
  | zero => rw [Nat.mul_zero]; rw [← Found.Owf120.pow2_pow]; exact Found.Owf1.pow2_pos _
  | succ k =>
    rw [hc] at hh
    exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hr (Nat.succ_pos k)) hh

end Found.Pnp3597

#print axioms Found.Pnp3597.not_hit
#print axioms Found.Pnp3597.pow_lt
#print axioms Found.Pnp3597.hit_big
#print axioms Found.Pnp3597.hit_small

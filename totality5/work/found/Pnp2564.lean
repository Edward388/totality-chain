/-
  T330 piece 2564. found/Pnp2564 -- W53 attack (d), step D2: finite differences of a weight function over F_2.
  dl k f w is the k-th difference (XOR) of f : Nat -> Bool at w. It is linear (dl_xor), commutes with shifts
  (dl_shift), composes (dl_add), and dl (2^a) f w = f w XOR f (w + 2^a) (dl_pow2: the binomial coefficients of row
  2^a are even inside, shown by doubling without binomials). If the (d+1)-th difference vanishes on 0..m and
  d+1 <= 2^a, then f has period 2^a on 0..m (period_of_dl), so with Pnp2562.per_const a function with period 3 is
  constant there (const_of_dl).
    * dl, xor_swap4, xor_cancel_mid, dl_congr, dl_xor, dl_shift, dl_add, dl_pow2, dl_false, eq_of_xor, pow2_mod3,
      period_of_dl, const_of_dl.
  CIC dependence: none.
-/
import found.Pnp2562
namespace Found.Pnp2564
set_option autoImplicit false
open LibMod (md)

def dl : Nat -> (Nat -> Bool) -> Nat -> Bool
  | 0, f, w => f w
  | k + 1, f, w => xor (dl k f w) (dl k f (w + 1))

theorem xor_swap4 : forall a b c d : Bool, xor (xor a b) (xor c d) = xor (xor a c) (xor b d) := by
  intro a b c d; cases a <;> cases b <;> cases c <;> cases d <;> rfl

theorem xor_cancel_mid : forall a b c : Bool, xor (xor a b) (xor b c) = xor a c := by
  intro a b c; cases a <;> cases b <;> cases c <;> rfl

theorem dl_congr (f g : Nat -> Bool) (h : forall w, f w = g w) : forall (k w : Nat), dl k f w = dl k g w
  | 0, w => h w
  | k + 1, w => by
    show xor (dl k f w) (dl k f (w + 1)) = xor (dl k g w) (dl k g (w + 1))
    rw [dl_congr f g h k w, dl_congr f g h k (w + 1)]

theorem dl_xor (f g : Nat -> Bool) : forall (k w : Nat),
    dl k (fun v => xor (f v) (g v)) w = xor (dl k f w) (dl k g w)
  | 0, _ => rfl
  | k + 1, w => by
    show xor (dl k (fun v => xor (f v) (g v)) w) (dl k (fun v => xor (f v) (g v)) (w + 1)) =
      xor (xor (dl k f w) (dl k f (w + 1))) (xor (dl k g w) (dl k g (w + 1)))
    rw [dl_xor f g k w, dl_xor f g k (w + 1), xor_swap4]

theorem dl_shift (f : Nat -> Bool) (c : Nat) : forall (k w : Nat), dl k (fun v => f (v + c)) w = dl k f (w + c)
  | 0, _ => rfl
  | k + 1, w => by
    show xor (dl k (fun v => f (v + c)) w) (dl k (fun v => f (v + c)) (w + 1)) =
      xor (dl k f (w + c)) (dl k f (w + c + 1))
    rw [dl_shift f c k w, dl_shift f c k (w + 1), Nat.add_right_comm]

theorem dl_add (f : Nat -> Bool) (k : Nat) : forall (j w : Nat), dl (j + k) f w = dl j (dl k f) w
  | 0, w => by rw [Nat.zero_add]; rfl
  | j + 1, w => by
    rw [Nat.add_right_comm]
    show xor (dl (j + k) f w) (dl (j + k) f (w + 1)) = xor (dl j (dl k f) w) (dl j (dl k f) (w + 1))
    rw [dl_add f k j w, dl_add f k j (w + 1)]

theorem two_pow (a : Nat) : 2 ^ (a + 1) = 2 ^ a + 2 ^ a := by rw [Nat.pow_succ]; lib_nat

/-- The 2^a-th difference over F_2 is f w XOR f (w + 2^a). -/
theorem dl_pow2 : forall (a : Nat) (f : Nat -> Bool) (w : Nat), dl (2 ^ a) f w = xor (f w) (f (w + 2 ^ a))
  | 0, _, _ => rfl
  | a + 1, f, w => by
    rw [two_pow, dl_add f (2 ^ a) (2 ^ a) w,
      dl_congr (dl (2 ^ a) f) (fun v => xor (f v) (f (v + 2 ^ a))) (fun v => dl_pow2 a f v) (2 ^ a) w,
      dl_xor f (fun v => f (v + 2 ^ a)) (2 ^ a) w, dl_shift f (2 ^ a) (2 ^ a) w, dl_pow2 a f w,
      dl_pow2 a f (w + 2 ^ a), xor_cancel_mid, Nat.add_assoc]

theorem dl_false (g : Nat -> Bool) : forall (j w : Nat), (forall v, w ≤ v -> v ≤ w + j -> g v = false) ->
    dl j g w = false
  | 0, w, h => h w (Nat.le_refl w) (Nat.le_refl w)
  | j + 1, w, h => by
    show xor (dl j g w) (dl j g (w + 1)) = false
    rw [dl_false g j w (fun v h1 h2 => h v h1 (Nat.le_trans h2 (Nat.le_add_right _ 1))),
      dl_false g j (w + 1) (fun v h1 h2 => h v (Nat.le_trans (Nat.le_add_right w 1) h1)
        (by rw [Nat.add_right_comm] at h2; rw [<- Nat.add_assoc]; exact h2))]
    rfl

theorem eq_of_xor : forall a b : Bool, xor a b = false -> a = b := by
  intro a b h; cases a <;> cases b <;> first | rfl | exact Bool.noConfusion h

theorem pow2_mod3 : forall a : Nat, md 3 (2 ^ a) ≠ 0
  | 0 => fun e => nomatch (e : (1 : Nat) = 0)
  | a + 1 => by
    rw [Nat.pow_succ, LibMod.md_mul (Nat.zero_lt_succ 2)]
    have hr := LibMod.md_lt (Nat.zero_lt_succ 2) (2 ^ a)
    cases Found.Pnp2562.r3 (md 3 (2 ^ a)) hr (pow2_mod3 a) with
    | inl e => rw [e]; exact fun q => nomatch (q : (2 : Nat) = 0)
    | inr e => rw [e]; exact fun q => nomatch (q : (1 : Nat) = 0)

/-- If the k-th difference vanishes on 0..m and 2^a = j + k, then f has period 2^a on 0..m. -/
theorem period_of_dl (f : Nat -> Bool) (m k a j : Nat) (hk : 2 ^ a = j + k)
    (h : forall w, w + k ≤ m -> dl k f w = false) (w : Nat) (hw : w + 2 ^ a ≤ m) : f (w + 2 ^ a) = f w := by
  have d0 : dl (2 ^ a) f w = false := by
    rw [hk, dl_add f k j w]
    apply dl_false (dl k f) j w
    intro v _ h2
    apply h v
    refine Nat.le_trans ?_ hw
    rw [hk, <- Nat.add_assoc]
    exact Nat.add_le_add_right h2 k
  rw [dl_pow2] at d0
  exact (eq_of_xor _ _ d0).symm

/-- **D2 + D1**: period 3, vanishing k-th difference with k <= 2^a and 2^a + 2 <= m give a constant on 0..m. -/
theorem const_of_dl (f : Nat -> Bool) (m k a j : Nat) (hk : 2 ^ a = j + k)
    (h3 : forall w, w + 3 ≤ m -> f (w + 3) = f w) (h : forall w, w + k ≤ m -> dl k f w = false)
    (hm : 2 ^ a + 2 ≤ m) (w : Nat) (hw : w ≤ m) : f w = f 0 :=
  Found.Pnp2562.per_const f m h3 (2 ^ a) (period_of_dl f m k a j hk h) (pow2_mod3 a) hm w hw

end Found.Pnp2564

#print axioms Found.Pnp2564.xor_swap4
#print axioms Found.Pnp2564.xor_cancel_mid
#print axioms Found.Pnp2564.dl_congr
#print axioms Found.Pnp2564.dl_xor
#print axioms Found.Pnp2564.dl_shift
#print axioms Found.Pnp2564.dl_add
#print axioms Found.Pnp2564.two_pow
#print axioms Found.Pnp2564.dl_pow2
#print axioms Found.Pnp2564.dl_false
#print axioms Found.Pnp2564.eq_of_xor
#print axioms Found.Pnp2564.pow2_mod3
#print axioms Found.Pnp2564.period_of_dl
#print axioms Found.Pnp2564.const_of_dl

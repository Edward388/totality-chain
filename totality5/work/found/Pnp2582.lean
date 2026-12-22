/-
  T330 piece 2582. found/Pnp2582 -- W53 attack (f), step f1: a MOD_6 top with accepting set Z_6 minus {0} splits.
  md 6 S = 0 exactly when md 2 S = 0 and md 3 S = 0 (m6_2, m6_3, m6_of). If a count S (depending only on the
  first n coordinates) has [S not 0 mod 6] = AND_n everywhere, then [S not 0 mod 2] = AND_n everywhere or
  [S not 0 mod 3] = AND_n everywhere (split_top): every point except the all-ones point has S = 0 mod 6, and at
  the all-ones point one of the two components is nonzero.
    * id6a, id6b, id6c, id6d, m6_2, m6_3, small6, m6_of, and_one, and_agree, nz_of, split_top.
  CIC dependence: none.
-/
import found.Pnp2581
namespace Found.Pnp2582
set_option autoImplicit false
open LibMod (md dv)

theorem id6a (q : Nat) : 6 * q + 0 = 0 + 2 * (3 * q) := by lib_nat
theorem id6b (q : Nat) : 6 * q + 0 = 0 + 3 * (2 * q) := by lib_nat
theorem id6c (q r : Nat) : 6 * q + r = r + 2 * (3 * q) := by lib_nat
theorem id6d (q r : Nat) : 6 * q + r = r + 3 * (2 * q) := by lib_nat

theorem m6_2 (S : Nat) (h : md 6 S = 0) : md 2 S = 0 := by
  rw [LibMod.spec 6 S, h, id6a, LibMod.md_add_mul (Nat.succ_pos 1)]; rfl

theorem m6_3 (S : Nat) (h : md 6 S = 0) : md 3 S = 0 := by
  rw [LibMod.spec 6 S, h, id6b, LibMod.md_add_mul (Nat.succ_pos 2)]; rfl

theorem small6 : forall r : Nat, r < 6 -> md 2 r = 0 -> md 3 r = 0 -> r = 0
  | 0, _, _, _ => rfl
  | 1, _, h, _ => Nat.noConfusion h
  | 2, _, _, h => Nat.noConfusion h
  | 3, _, h, _ => Nat.noConfusion h
  | 4, _, _, h => Nat.noConfusion h
  | 5, _, h, _ => Nat.noConfusion h
  | r + 6, l, _, _ => absurd l (Nat.not_lt_of_le (Nat.le_add_left 6 r))

theorem m6_of (S : Nat) (h2 : md 2 S = 0) (h3 : md 3 S = 0) : md 6 S = 0 := by
  have e := LibMod.spec 6 S
  have a2 : md 2 (md 6 S) = 0 := by
    rw [<- LibMod.md_add_mul (Nat.succ_pos 1) (md 6 S) (3 * dv 6 S), <- id6c, <- e]; exact h2
  have a3 : md 3 (md 6 S) = 0 := by
    rw [<- LibMod.md_add_mul (Nat.succ_pos 2) (md 6 S) (2 * dv 6 S), <- id6d, <- e]; exact h3
  exact small6 (md 6 S) (LibMod.md_lt (Nat.succ_pos 5) S) a2 a3

theorem and_one : forall n : Nat, LibAccDagAnd.andB (fun _ => true) n = true
  | 0 => rfl
  | n + 1 => by
    show (LibAccDagAnd.andB (fun _ => true) n && true) = true
    rw [and_one n]; rfl

theorem and_agree (x : Nat -> Bool) : forall n : Nat, LibAccDagAnd.andB x n = true -> forall j, j < n -> x j = true
  | 0, _, j, hj => absurd hj (Nat.not_lt_zero j)
  | n + 1, h, j, hj => by
    have h' : (LibAccDagAnd.andB x n && x n) = true := h
    cases ha : LibAccDagAnd.andB x n with
    | false => rw [ha] at h'; exact Bool.noConfusion h'
    | true =>
      rw [ha] at h'
      cases Found.Pnp2566.le_cases j n (Nat.le_of_lt_succ hj) with
      | inl e => rw [e]; exact h'
      | inr l => exact and_agree x n ha j l

theorem nz_of (k S : Nat) (h : Nat.beq (md k S) 0 = false) : md k S ≠ 0 := fun e => by
  rw [e] at h; exact Bool.noConfusion h

/-- **Splitting the top gate with accepting set Z_6 minus {0}.** -/
theorem split_top (n : Nat) (S : (Nat -> Bool) -> Nat)
    (hS : forall x y, (forall j, j < n -> x j = y j) -> S x = S y)
    (hC : forall x, (!(Nat.beq (md 6 (S x)) 0)) = LibAccDagAnd.andB x n) :
    (forall x, (!(Nat.beq (md 2 (S x)) 0)) = LibAccDagAnd.andB x n) \/
    (forall x, (!(Nat.beq (md 3 (S x)) 0)) = LibAccDagAnd.andB x n) := by
  have zero_of : forall x, LibAccDagAnd.andB x n = false -> md 6 (S x) = 0 := fun x hx => by
    have q := hC x
    rw [hx] at q
    cases hb : Nat.beq (md 6 (S x)) 0 with
    | true => exact LibMod.beq_true hb
    | false => rw [hb] at q; exact Bool.noConfusion q
  have same : forall x, LibAccDagAnd.andB x n = true -> S x = S (fun _ => true) := fun x hx =>
    hS x _ (fun j hj => and_agree x n hx j hj)
  have top1 : Nat.beq (md 6 (S (fun _ => true))) 0 = false := by
    have q := hC (fun _ => true)
    rw [and_one n] at q
    cases hb : Nat.beq (md 6 (S (fun _ => true))) 0 with
    | false => rfl
    | true => rw [hb] at q; exact Bool.noConfusion q
  have build : forall k, (forall T, md 6 T = 0 -> md k T = 0) -> Nat.beq (md k (S (fun _ => true))) 0 = false ->
      forall x, (!(Nat.beq (md k (S x)) 0)) = LibAccDagAnd.andB x n := fun k hk h1 x => by
    cases ha : LibAccDagAnd.andB x n with
    | true => rw [same x ha, h1]; rfl
    | false => rw [hk (S x) (zero_of x ha)]; rfl
  cases h2 : Nat.beq (md 2 (S (fun _ => true))) 0 with
  | false => exact Or.inl (build 2 m6_2 h2)
  | true =>
    cases h3 : Nat.beq (md 3 (S (fun _ => true))) 0 with
    | false => exact Or.inr (build 3 m6_3 h3)
    | true =>
      exact absurd (m6_of _ (LibMod.beq_true h2) (LibMod.beq_true h3)) (nz_of 6 _ top1)

end Found.Pnp2582

#print axioms Found.Pnp2582.id6a
#print axioms Found.Pnp2582.id6b
#print axioms Found.Pnp2582.id6c
#print axioms Found.Pnp2582.id6d
#print axioms Found.Pnp2582.m6_2
#print axioms Found.Pnp2582.m6_3
#print axioms Found.Pnp2582.small6
#print axioms Found.Pnp2582.m6_of
#print axioms Found.Pnp2582.and_one
#print axioms Found.Pnp2582.and_agree
#print axioms Found.Pnp2582.nz_of
#print axioms Found.Pnp2582.split_top

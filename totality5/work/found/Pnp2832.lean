/-
  T330 piece 2832. found/Pnp2832 -- W53s attack (b1b), step b1b-1: every input with a zero is cut by one prime.
  Separation reads the count of gates that are on mod 6. By the Chinese remainder split (Pnp2698.md6_eq), for every
  input y with a zero the count differs from the all-ones count either mod 2 or mod 3 (sep_or); the choice is
  decided by comparing the two residues (cut2, cut3: Bool tests, no excluded middle). Conversely a gate list whose
  counts differ mod 2 at every input with a zero, or mod 3 at every such input, separates (sep_of_cut2, sep_of_cut3).
  This is the colouring of attack (b1b): each input with a zero gets the colour of a prime that cuts it.
    * ne_of_beq_false, cut2, cut3, sep_or, md_ne_of, sep_of_cut2, sep_of_cut3.
  CIC dependence: none.
-/
import found.Pnp2831
namespace Found.Pnp2832
set_option autoImplicit false
open LibMod (md)
open Found.Pnp2579 (Gate)
open Found.Pnp2589 (cnt)
open Found.Pnp2678 (Sep)

theorem ne_of_beq_false (a b : Nat) (h : Nat.beq a b = false) : Not (a = b) := fun e => by
  subst e
  rw [Found.Pnp2825.beq_self a] at h
  exact nomatch h

theorem and_l (a b : Bool) (h : (a && b) = true) : a = true := by cases a <;> cases b <;> first | rfl | exact nomatch h

theorem and_r (a b : Bool) (h : (a && b) = true) : b = true := by cases a <;> cases b <;> first | rfl | exact nomatch h

theorem andB_true (x : Nat -> Bool) : forall n k, k < n -> LibAccDagAnd.andB x n = true -> x k = true
  | 0, _, hk, _ => absurd hk (Nat.not_lt_zero _)
  | n + 1, k, hk, h => by
    cases Nat.lt_or_ge k n with
    | inl hl => exact andB_true x n k hl (and_l _ _ h)
    | inr hg =>
      have e : k = n := Nat.le_antisymm (Nat.le_of_lt_succ hk) hg
      subst e
      exact and_r _ _ h

/-- The count of y differs from the all-ones count mod 2. -/
def cut2 (n : Nat) (gs : List Gate) (y : Nat -> Bool) : Bool :=
  !(Nat.beq (md 2 (cnt n y gs)) (md 2 (cnt n (fun _ => true) gs)))

/-- The count of y differs from the all-ones count mod 3. -/
def cut3 (n : Nat) (gs : List Gate) (y : Nat -> Bool) : Bool :=
  !(Nat.beq (md 3 (cnt n y gs)) (md 3 (cnt n (fun _ => true) gs)))

/-- **Every input with a zero is cut mod 2 or mod 3.** -/
theorem sep_or (n : Nat) (gs : List Gate) (h : Sep n gs) (y : Nat -> Bool) (hy : LibAccDagAnd.andB y n = false) :
    Or (cut2 n gs y = true) (cut3 n gs y = true) := by
  unfold cut2 cut3
  cases h2 : Nat.beq (md 2 (cnt n y gs)) (md 2 (cnt n (fun _ => true) gs)) with
  | false => exact Or.inl rfl
  | true =>
    cases h3 : Nat.beq (md 3 (cnt n y gs)) (md 3 (cnt n (fun _ => true) gs)) with
    | false => exact Or.inr rfl
    | true =>
      exact absurd (Found.Pnp2698.md6_eq _ _ (Found.Pnp2825.eq_of_beq _ _ h2).symm (Found.Pnp2825.eq_of_beq _ _ h3).symm)
        (h (fun _ => true) y (Found.Pnp2678.andB_one n) hy)

theorem md_ne_of (p a b : Nat) (h : Not (md p a = md p b)) (e : md 6 a = md 6 b) (h6 : forall v, md p (md 6 v) = md p v) : False :=
  h (by rw [← h6 a, ← h6 b, e])

theorem sep_of_cut2 (n : Nat) (gs : List Gate) (h : forall y, LibAccDagAnd.andB y n = false -> cut2 n gs y = true) : Sep n gs := by
  intro x y hx hy e
  have hx1 : forall v, md 2 (md 6 v) = md 2 v := Found.Pnp2698.md2_of6
  have c := h y hy
  unfold cut2 at c
  cases h2 : Nat.beq (md 2 (cnt n y gs)) (md 2 (cnt n (fun _ => true) gs)) with
  | true => rw [h2] at c; exact nomatch c
  | false =>
    have hxa : cnt n x gs = cnt n (fun _ => true) gs :=
      Found.Pnp2678.cnt_congr n x (fun _ => true) (fun k hk => andB_true x n k hk hx) gs
    exact md_ne_of 2 _ _ (ne_of_beq_false _ _ h2) (by rw [← e, hxa]) hx1

theorem sep_of_cut3 (n : Nat) (gs : List Gate) (h : forall y, LibAccDagAnd.andB y n = false -> cut3 n gs y = true) : Sep n gs := by
  intro x y hx hy e
  have hx1 : forall v, md 3 (md 6 v) = md 3 v := Found.Pnp2698.md3_of6
  have c := h y hy
  unfold cut3 at c
  cases h3 : Nat.beq (md 3 (cnt n y gs)) (md 3 (cnt n (fun _ => true) gs)) with
  | true => rw [h3] at c; exact nomatch c
  | false =>
    have hxa : cnt n x gs = cnt n (fun _ => true) gs :=
      Found.Pnp2678.cnt_congr n x (fun _ => true) (fun k hk => andB_true x n k hk hx) gs
    exact md_ne_of 3 _ _ (ne_of_beq_false _ _ h3) (by rw [← e, hxa]) hx1

end Found.Pnp2832

#print axioms Found.Pnp2832.ne_of_beq_false
#print axioms Found.Pnp2832.and_l
#print axioms Found.Pnp2832.and_r
#print axioms Found.Pnp2832.andB_true
#print axioms Found.Pnp2832.sep_or
#print axioms Found.Pnp2832.md_ne_of
#print axioms Found.Pnp2832.sep_of_cut2
#print axioms Found.Pnp2832.sep_of_cut3

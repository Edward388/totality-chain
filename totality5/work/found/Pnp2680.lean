/-
  T330 piece 2680. found/Pnp2680 -- W53s attack (s7), step s7b-2: a normal form for separating gate lists.
  Sep n gs (Pnp2678) compares gate counts of two inputs mod 6, so it does not change when the count changes by the
  same amount mod 6 on every input. Two such moves: (a) six copies of one gate add 6 times one bit (sep_rep6); (b) a
  period-6 gate whose coefficients on the first n variables are all 0 mod 6 is constant on all inputs (const_gate,
  sep_const). So in W53s one may assume each gate occurs at most five times and no gate is constant; the gate count
  t is at most 5 times the number of distinct non-constant gates.
    * cnt_app, cnt_rep6, md_shift_iff, sep_shift, rep6, sep_rep6, lsum_zero6, const_gate, sep_const.
  CIC dependence: none.
-/
import found.Pnp2678
namespace Found.Pnp2680
set_option autoImplicit false
open LibMod (md)
open Found.Pnp2579 (Gate gval)
open Found.Pnp2578 (lsum)
open Found.Pnp2589 (cnt)
open Found.Pnp2678 (Per Sep six_pos md_cancel)

theorem cnt_app (n : Nat) (x : Nat -> Bool) : forall gs hs : List Gate, cnt n x (gs ++ hs) = cnt n x gs + cnt n x hs
  | [], hs => (Nat.zero_add _).symm
  | g :: gs, hs => by
    show cond (g.2 (lsum g.1 x n)) 1 0 + cnt n x (gs ++ hs) = cond (g.2 (lsum g.1 x n)) 1 0 + cnt n x gs + cnt n x hs
    rw [cnt_app n x gs hs, Nat.add_assoc]

def rep6 (g : Gate) : List Gate := [g, g, g, g, g, g]

theorem cnt_rep6 (n : Nat) (x : Nat -> Bool) (g : Gate) : cnt n x (rep6 g) = 6 * cond (g.2 (lsum g.1 x n)) 1 0 := by
  show cond (gval n g x) 1 0 + (cond (gval n g x) 1 0 + (cond (gval n g x) 1 0 + (cond (gval n g x) 1 0 +
    (cond (gval n g x) 1 0 + (cond (gval n g x) 1 0 + 0))))) = 6 * cond (gval n g x) 1 0
  cases gval n g x <;> rfl

theorem md_shift_iff (a b K : Nat) : md 6 (a + K) = md 6 (b + K) <-> md 6 a = md 6 b :=
  ⟨fun h => md_cancel K a b (by rw [Nat.add_comm K a, Nat.add_comm K b]; exact h),
   fun h => by rw [<- LibMod.md_add_l six_pos a K, h, LibMod.md_add_l six_pos]⟩

/-- Sep is unchanged when the count changes by a fixed amount K mod 6 plus a multiple of 6 per input. -/
theorem sep_shift (n : Nat) (gs hs : List Gate) (K : Nat)
    (h : forall x, md 6 (cnt n x hs) = md 6 (cnt n x gs + K)) : Sep n gs <-> Sep n hs := by
  have e : forall x y, (md 6 (cnt n x hs) = md 6 (cnt n y hs)) <-> (md 6 (cnt n x gs) = md 6 (cnt n y gs)) := fun x y => by
    rw [h x, h y]; exact md_shift_iff _ _ K
  exact ⟨fun hg x y hx hy he => hg x y hx hy ((e x y).mp he), fun hh x y hx hy he => hh x y hx hy ((e x y).mpr he)⟩

/-- **Removing six copies of a gate.** -/
theorem sep_rep6 (n : Nat) (A B : List Gate) (g : Gate) : Sep n (A ++ B) <-> Sep n (A ++ (rep6 g ++ B)) :=
  sep_shift n _ _ 0 (fun x => by
    rw [cnt_app, cnt_app, cnt_rep6, cnt_app, Nat.add_zero, Nat.add_comm (6 * _) (cnt n x B), <- Nat.add_assoc,
      LibMod.md_add_mul six_pos])

theorem lsum_zero6 (a : Nat -> Nat) (x : Nat -> Bool) : forall n, (forall k, k < n -> md 6 (a k) = 0) -> md 6 (lsum a x n) = 0
  | 0, _ => rfl
  | n + 1, h => by
    show md 6 (lsum a x n + cond (x n) (a n) 0) = 0
    rw [LibMod.md_add six_pos, lsum_zero6 a x n (fun k hk => h k (Nat.le_succ_of_le hk))]
    cases x n with
    | false => rfl
    | true => show md 6 (0 + md 6 (a n)) = 0; rw [h n (Nat.le_refl _)]; rfl

theorem const_gate (n : Nat) (g : Gate) (hp : forall v, g.2 (v + 6) = g.2 v) (h0 : forall k, k < n -> md 6 (g.1 k) = 0)
    (x : Nat -> Bool) : g.2 (lsum g.1 x n) = g.2 0 := by
  rw [Found.Pnp2661.per_md 6 g.2 hp, lsum_zero6 g.1 x n h0]

/-- **Removing a constant gate.** -/
theorem sep_const (n : Nat) (g : Gate) (gs : List Gate) (hp : forall v, g.2 (v + 6) = g.2 v)
    (h0 : forall k, k < n -> md 6 (g.1 k) = 0) : Sep n gs <-> Sep n (g :: gs) :=
  sep_shift n _ _ (cond (g.2 0) 1 0) (fun x => by
    show md 6 (cond (g.2 (lsum g.1 x n)) 1 0 + cnt n x gs) = _
    rw [const_gate n g hp h0 x, Nat.add_comm])

end Found.Pnp2680

#print axioms Found.Pnp2680.cnt_app
#print axioms Found.Pnp2680.cnt_rep6
#print axioms Found.Pnp2680.md_shift_iff
#print axioms Found.Pnp2680.sep_shift
#print axioms Found.Pnp2680.sep_rep6
#print axioms Found.Pnp2680.lsum_zero6
#print axioms Found.Pnp2680.const_gate
#print axioms Found.Pnp2680.sep_const

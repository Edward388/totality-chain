/-
  T330 piece 2678. found/Pnp2678 -- W53s attack (s7), step s7b-1: W53s without the top constant.
  A depth-2 MOD_6 circuit with top accepting {0} computes AND_n for some constant c exactly when its gate count
  separates residues: every input with AND = 1 and every input with AND = 0 give different counts mod 6 (Sep).
  top6_sep: Top6 n c gs gives Sep n gs (cancel c via md_cancel). sep_top6: period-6 gates with Sep give Top6 n c gs
  for c = 5 cnt(1^n) (inputs with AND = 1 all have the count of 1^n, cnt_congr). So W53s k is the statement that
  for large n every list of period-6 gates that separates AND_n has more than n^k gates (w53s_iff_sep): a statement
  about the multiset of gate values alone.
    * Per, Sep, md_cancel, beq_zero_ne, lsum_congr, cnt_congr, andB_all, andB_one, top6_sep, sep_top6, w53s_iff_sep.
  CIC dependence: none.
-/
import found.Pnp2675
import found.Pnp2612
namespace Found.Pnp2678
set_option autoImplicit false
open LibMod (md)
open Found.Pnp2579 (Gate gval)
open Found.Pnp2578 (lsum)
open Found.Pnp2589 (cnt)
open Found.Pnp2612 (Top6 W53s)

def Per (gs : List Gate) : Prop := forall g, List.Mem g gs -> forall v, g.2 (v + 6) = g.2 v

/-- Gate counts separate AND = 1 inputs from AND = 0 inputs mod 6. -/
def Sep (n : Nat) (gs : List Gate) : Prop :=
  forall x y : Nat -> Bool, LibAccDagAnd.andB x n = true -> LibAccDagAnd.andB y n = false ->
    Not (md 6 (cnt n x gs) = md 6 (cnt n y gs))

theorem six_pos : 0 < 6 := Nat.le_of_ble_eq_true rfl

theorem md_cancel (c A B : Nat) (h : md 6 (c + A) = md 6 (c + B)) : md 6 A = md 6 B := by
  have e : forall X, md 6 X = md 6 (md 6 (c + X) + 5 * c) := fun X => by
    rw [LibMod.md_add_l six_pos, <- LibMod.md_add_mul six_pos X c]
    exact congrArg (md 6) (by lib_nat)
  rw [e A, e B, h]

theorem beq_zero_ne : forall a : Nat, Not (a = 0) -> Nat.beq a 0 = false
  | 0, h => absurd rfl h
  | _ + 1, _ => rfl

theorem lsum_congr (a : Nat -> Nat) (x y : Nat -> Bool) : forall n, (forall k, k < n -> x k = y k) -> lsum a x n = lsum a y n
  | 0, _ => rfl
  | n + 1, h => by
    show lsum a x n + cond (x n) (a n) 0 = lsum a y n + cond (y n) (a n) 0
    rw [lsum_congr a x y n (fun k hk => h k (Nat.le_succ_of_le hk)), h n (Nat.le_refl _)]

theorem cnt_congr (n : Nat) (x y : Nat -> Bool) (h : forall k, k < n -> x k = y k) : forall gs : List Gate, cnt n x gs = cnt n y gs
  | [] => rfl
  | g :: gs => by
    show cond (g.2 (lsum g.1 x n)) 1 0 + cnt n x gs = cond (g.2 (lsum g.1 y n)) 1 0 + cnt n y gs
    rw [lsum_congr g.1 x y n h, cnt_congr n x y h gs]

theorem andB_all (x : Nat -> Bool) : forall n, LibAccDagAnd.andB x n = true -> forall k, k < n -> x k = true
  | 0, _, k, hk => absurd hk (Nat.not_lt_zero k)
  | n + 1, h, k, hk => by
    have h' : (LibAccDagAnd.andB x n && x n) = true := h
    cases Nat.lt_or_ge k n with
    | inl hl => exact andB_all x n (Found.Pnp2665.and_l h') k hl
    | inr hg =>
      have e : k = n := Nat.le_antisymm (Nat.le_of_lt_succ hk) hg
      rw [e]; exact Found.Pnp2665.and_r h'

theorem andB_one : forall n, LibAccDagAnd.andB (fun _ => true) n = true
  | 0 => rfl
  | n + 1 => by show (LibAccDagAnd.andB (fun _ => true) n && true) = true; rw [andB_one n]; rfl

theorem top6_sep (n c : Nat) (gs : List Gate) (h : Top6 n c gs) : Sep n gs := fun x y hx hy he => by
  have h1 : Nat.beq (md 6 (c + cnt n x gs)) 0 = true := by rw [h.2 x]; exact hx
  have h2 : Nat.beq (md 6 (c + cnt n y gs)) 0 = false := by rw [h.2 y]; exact hy
  have e1 : md 6 (c + cnt n x gs) = 0 := LibMod.beq_true h1
  have e2 : md 6 (c + cnt n y gs) = md 6 (c + cnt n x gs) := by
    rw [<- LibMod.md_add_r six_pos c (cnt n y gs), <- he, LibMod.md_add_r six_pos]
  rw [e2, e1] at h2
  exact Bool.noConfusion h2

theorem sep_top6 (n : Nat) (gs : List Gate) (hp : Per gs) (hs : Sep n gs) :
    Top6 n (5 * cnt n (fun _ => true) gs) gs := by
  refine ⟨hp, fun x => ?_⟩
  have h1 : md 6 (5 * cnt n (fun _ => true) gs + cnt n (fun _ => true) gs) = 0 := by
    rw [show 5 * cnt n (fun _ => true) gs + cnt n (fun _ => true) gs = 0 + 6 * cnt n (fun _ => true) gs by lib_nat,
      LibMod.md_add_mul six_pos]
    rfl
  cases hx : LibAccDagAnd.andB x n with
  | true =>
    rw [cnt_congr n x (fun _ => true) (andB_all x n hx) gs, h1]
    rfl
  | false =>
    apply beq_zero_ne
    intro h0
    apply hs (fun _ => true) x (andB_one n) hx
    apply md_cancel (5 * cnt n (fun _ => true) gs)
    rw [h1, h0]

/-- **W53s k without the top constant.** -/
theorem w53s_iff_sep (k : Nat) : W53s k <->
    Exists fun n0 : Nat => forall n, n0 ≤ n -> forall gs : List Gate, Per gs -> Sep n gs -> n ^ k < gs.length :=
  ⟨fun h => match h with
    | ⟨n0, hn⟩ => ⟨n0, fun n hn0 gs hp hs => hn n hn0 _ gs (sep_top6 n gs hp hs)⟩,
   fun h => match h with
    | ⟨n0, hn⟩ => ⟨n0, fun n hn0 c gs ht => hn n hn0 gs ht.1 (top6_sep n c gs ht)⟩⟩

end Found.Pnp2678

#print axioms Found.Pnp2678.six_pos
#print axioms Found.Pnp2678.md_cancel
#print axioms Found.Pnp2678.beq_zero_ne
#print axioms Found.Pnp2678.lsum_congr
#print axioms Found.Pnp2678.cnt_congr
#print axioms Found.Pnp2678.andB_all
#print axioms Found.Pnp2678.andB_one
#print axioms Found.Pnp2678.top6_sep
#print axioms Found.Pnp2678.sep_top6
#print axioms Found.Pnp2678.w53s_iff_sep

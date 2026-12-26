/-
  T330 piece 2683. found/Pnp2683 -- W53s attack (s7), step s7b-3b: value matching, the interface that fits Yu's
  gates_off. ValSol N gs says that some input x with a zero among the first N variables gives every gate the same
  value as the all-ones input. Then the gate counts agree (cnt_val), AND_N(x) = 0 (andB_zero), and Sep N gs fails
  (val_not_sep). Form matching (Pnp2681.Z6Sol, s < N) gives value matching for period-6 gates (z6_val), but value
  matching only asks each form to land in the residue set where the gate takes its all-ones value, which is the
  freedom Yu-type switching uses (window 4, AccGatesOff.gates_off). W53s k follows from a supply of value-matching
  inputs (w53s_of_val).
    * ValSol, andB_zero, cnt_val, val_not_sep, zero_of_andB, zero_of_ones, z6_val, w53s_of_val.
  CIC dependence: none.
-/
import found.Pnp2681
namespace Found.Pnp2683
set_option autoImplicit false
open LibMod (md)
open Found.Pnp2579 (Gate)
open Found.Pnp2578 (lsum)
open Found.Pnp2589 (cnt)
open Found.Pnp2678 (Per Sep)
open Found.Pnp2681 (Z6Sol ones)

def ValSol (N : Nat) (gs : List Gate) : Prop :=
  Exists fun x : Nat -> Bool => (Exists fun k => k < N /\ x k = false) /\
    forall g, List.Mem g gs -> g.2 (lsum g.1 x N) = g.2 (lsum g.1 (fun _ => true) N)

theorem andB_zero (x : Nat -> Bool) (N k : Nat) (hk : k < N) (h0 : x k = false) : LibAccDagAnd.andB x N = false := by
  cases e : LibAccDagAnd.andB x N with
  | false => rfl
  | true => rw [Found.Pnp2678.andB_all x N e k hk] at h0; exact Bool.noConfusion h0

theorem cnt_val (N : Nat) (x : Nat -> Bool) : forall gs : List Gate,
    (forall g, List.Mem g gs -> g.2 (lsum g.1 x N) = g.2 (lsum g.1 (fun _ => true) N)) ->
    cnt N x gs = cnt N (fun _ => true) gs
  | [], _ => rfl
  | g :: gs, h => by
    show cond (g.2 (lsum g.1 x N)) 1 0 + cnt N x gs = cond (g.2 (lsum g.1 (fun _ => true) N)) 1 0 + cnt N (fun _ => true) gs
    rw [cnt_val N x gs (fun g' h' => h g' (.tail _ h')), h g (.head _)]

/-- **Value matching breaks separation.** -/
theorem val_not_sep (N : Nat) (gs : List Gate) (hv : ValSol N gs) : Not (Sep N gs) :=
  fun hS => match hv with
  | ⟨x, ⟨k, hk, h0⟩, h⟩ => hS (fun _ => true) x (Found.Pnp2678.andB_one N) (andB_zero x N k hk h0) (by rw [cnt_val N x gs h])

theorem zero_of_andB (x : Nat -> Bool) : forall N, LibAccDagAnd.andB x N = false -> Exists fun k => k < N /\ x k = false
  | 0, h => Bool.noConfusion h
  | N + 1, h => by
    cases e : x N with
    | false => exact ⟨N, Nat.le_refl _, e⟩
    | true =>
      have h' : (LibAccDagAnd.andB x N && x N) = false := h
      rw [e] at h'
      have h'' : LibAccDagAnd.andB x N = false := by cases ea : LibAccDagAnd.andB x N with
        | false => rfl
        | true => rw [ea] at h'; exact Bool.noConfusion h'
      match zero_of_andB x N h'' with
      | ⟨k, hk, hx⟩ => exact ⟨k, Nat.le_succ_of_le hk, hx⟩

theorem zero_of_ones (x : Nat -> Bool) (N s : Nat) (h1 : ones x N ≤ s) (h2 : s < N) : Exists fun k => k < N /\ x k = false :=
  zero_of_andB x N (Found.Pnp2681.andB_false x N s h1 h2)

/-- Form matching gives value matching. -/
theorem z6_val (N s : Nat) (gs : List Gate) (hp : Per gs) (hz : Z6Sol N gs s) (hs : s < N) : ValSol N gs :=
  match hz with
  | ⟨x, h1, h2⟩ => ⟨x, zero_of_ones x N s h1 hs, fun g hg => by
      rw [Found.Pnp2661.per_md 6 g.2 (hp g hg) (lsum g.1 x N),
        Found.Pnp2661.per_md 6 g.2 (hp g hg) (lsum g.1 (fun _ => true) N), h2 g hg]⟩

/-- **W53s from a supply of value-matching inputs.** -/
theorem w53s_of_val (k : Nat)
    (hY : Exists fun n0 : Nat => forall N, n0 ≤ N -> forall gs : List Gate, Per gs -> gs.length ≤ N ^ k -> ValSol N gs) :
    Found.Pnp2612.W53s k :=
  (Found.Pnp2678.w53s_iff_sep k).mpr (match hY with
    | ⟨n0, hn⟩ => ⟨n0, fun N hN gs hp hs => by
        cases Nat.lt_or_ge (N ^ k) gs.length with
        | inl hl => exact hl
        | inr hg => exact absurd hs (val_not_sep N gs (hn N hN gs hp hg))⟩)

end Found.Pnp2683

#print axioms Found.Pnp2683.andB_zero
#print axioms Found.Pnp2683.cnt_val
#print axioms Found.Pnp2683.val_not_sep
#print axioms Found.Pnp2683.zero_of_andB
#print axioms Found.Pnp2683.zero_of_ones
#print axioms Found.Pnp2683.z6_val
#print axioms Found.Pnp2683.w53s_of_val

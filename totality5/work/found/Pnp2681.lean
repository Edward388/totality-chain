/-
  T330 piece 2681. found/Pnp2681 -- W53s attack (s7), step s7b-3a: the interface for Yu-type zero-sum tools.
  Z6Sol N gs s says that there is a 0/1 input x with at most s ones on which every gate form agrees mod 6 with its
  value at the all-ones input. With period-6 gates such an x has the same gate count as 1^N (cnt_same), and when
  s < N it has a zero, so AND_N(x) = 0 (andB_false) and Sep N gs fails (z6sol_not_sep). Hence W53s k follows from
  a supply of such solutions: if for large N every period-6 list of at most N^k gates has Z6Sol with s < N, then
  W53s k (w53s_of_z6). The F_3 half of Z6Sol is what Yu's theorem gives (window 4, AccYuSupp.yu_supp, under its
  independence and support hypotheses); the F_2 half and the joint 0/1 solution are the remaining part of the plug.
    * ones, Z6Sol, ones_lt, andB_false, cnt_same, z6sol_not_sep, w53s_of_z6.
  CIC dependence: none.
-/
import found.Pnp2680
namespace Found.Pnp2681
set_option autoImplicit false
open LibMod (md)
open Found.Pnp2579 (Gate)
open Found.Pnp2578 (lsum)
open Found.Pnp2589 (cnt)
open Found.Pnp2678 (Per Sep)

/-- Number of ones among the first N inputs. -/
def ones (x : Nat -> Bool) : Nat -> Nat
  | 0 => 0
  | N + 1 => ones x N + cond (x N) 1 0

def Z6Sol (N : Nat) (gs : List Gate) (s : Nat) : Prop :=
  Exists fun x : Nat -> Bool => ones x N ≤ s /\
    forall g, List.Mem g gs -> md 6 (lsum g.1 x N) = md 6 (lsum g.1 (fun _ => true) N)

theorem ones_all (x : Nat -> Bool) : forall N, LibAccDagAnd.andB x N = true -> ones x N = N
  | 0, _ => rfl
  | N + 1, h => by
    have h' : (LibAccDagAnd.andB x N && x N) = true := h
    show ones x N + cond (x N) 1 0 = N + 1
    rw [ones_all x N (Found.Pnp2665.and_l h'), Found.Pnp2665.and_r h']
    rfl

theorem andB_false (x : Nat -> Bool) (N s : Nat) (h1 : ones x N ≤ s) (h2 : s < N) : LibAccDagAnd.andB x N = false := by
  cases e : LibAccDagAnd.andB x N with
  | false => rfl
  | true =>
    rw [ones_all x N e] at h1
    exact absurd (Nat.lt_of_le_of_lt h1 h2) (Nat.lt_irrefl N)

theorem cnt_same (N : Nat) (x : Nat -> Bool) : forall gs : List Gate, Per gs ->
    (forall g, List.Mem g gs -> md 6 (lsum g.1 x N) = md 6 (lsum g.1 (fun _ => true) N)) ->
    cnt N x gs = cnt N (fun _ => true) gs
  | [], _, _ => rfl
  | g :: gs, hp, h => by
    show cond (g.2 (lsum g.1 x N)) 1 0 + cnt N x gs = cond (g.2 (lsum g.1 (fun _ => true) N)) 1 0 + cnt N (fun _ => true) gs
    rw [cnt_same N x gs (fun g' h' => hp g' (.tail _ h')) (fun g' h' => h g' (.tail _ h')),
      Found.Pnp2661.per_md 6 g.2 (hp g (.head _)) (lsum g.1 x N),
      Found.Pnp2661.per_md 6 g.2 (hp g (.head _)) (lsum g.1 (fun _ => true) N), h g (.head _)]

/-- **A Z6 solution with fewer than N ones breaks separation.** -/
theorem z6sol_not_sep (N s : Nat) (gs : List Gate) (hp : Per gs) (hz : Z6Sol N gs s) (hs : s < N) : Not (Sep N gs) :=
  fun hS => match hz with
  | ⟨x, h1, h2⟩ => hS (fun _ => true) x (Found.Pnp2678.andB_one N) (andB_false x N s h1 hs)
      (by rw [cnt_same N x gs hp h2])

/-- **W53s from a supply of Z6 solutions.** -/
theorem w53s_of_z6 (k : Nat)
    (hY : Exists fun n0 : Nat => forall N, n0 ≤ N -> forall gs : List Gate, Per gs -> gs.length ≤ N ^ k ->
      Exists fun s => s < N /\ Z6Sol N gs s) : Found.Pnp2612.W53s k :=
  (Found.Pnp2678.w53s_iff_sep k).mpr (match hY with
    | ⟨n0, hn⟩ => ⟨n0, fun N hN gs hp hs => by
        cases Nat.lt_or_ge (N ^ k) gs.length with
        | inl hl => exact hl
        | inr hg =>
          exact absurd hs (match hn N hN gs hp hg with
            | ⟨s, hsN, hz⟩ => z6sol_not_sep N s gs hp hz hsN)⟩)

end Found.Pnp2681

#print axioms Found.Pnp2681.ones_all
#print axioms Found.Pnp2681.andB_false
#print axioms Found.Pnp2681.cnt_same
#print axioms Found.Pnp2681.z6sol_not_sep
#print axioms Found.Pnp2681.w53s_of_z6

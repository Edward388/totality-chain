/-
  T330 piece 376. found/Pnp376 -- the switching lemma for a whole layer (route W, algorithmic
  side: thirty-ninth piece toward satisfiability of bounded-depth circuits).

  A layer of a bounded-depth circuit is a list Ds of M DNFs (each consistent, of width at most w, on
  variables below n). A restriction is bad for the layer when the canonical tree of some DNF of
  the list has height at least s. By the union bound (filt_or: the entries passing g or h are at
  most those passing g plus those passing h) and Pnp374.switching, with l = k + s stars and
  n = l + d:
      #bad-for-layer * d^s <= M * cR n l * (8 w l)^s.
  When this is below cR n l, some restriction with l stars turns every DNF of the layer into a
  decision tree of height below s, hence (Pnp375) into a CNF of width below s, and the layer merges
  with the next one.
    * anyD, filt_or, filt_any, layer_switching.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp375
import lib.Semi

namespace Found.Pnp376

open Found.Pnp337 (DNF)
open Found.Pnp339 (vs ct)
open Found.Pnp340 (ht)
open Found.Pnp350 (Cst)
open Found.Pnp365 (get)
open Found.Pnp369 (VK cR)
open Found.Pnp373 (filtB)
open Found.Pnp374 (switching)

/-- Some DNF of the list is bad at v. -/
def anyD (s : Nat) (v : List (Option Bool)) : List DNF -> Bool
  | [] => false
  | D :: Ds => Nat.ble s (ht (ct D (get v))) || anyD s v Ds

theorem filt_or {α : Type} (g h : α -> Bool) : forall L : List α,
    (filtB (fun x => g x || h x) L).length <= (filtB g L).length + (filtB h L).length
  | [] => Nat.le_refl 0
  | x :: L => by
    have ih := filt_or g h L
    show (match g x || h x with
      | true => x :: filtB (fun x => g x || h x) L
      | false => filtB (fun x => g x || h x) L).length <=
      (match g x with
      | true => x :: filtB g L
      | false => filtB g L).length +
      (match h x with
      | true => x :: filtB h L
      | false => filtB h L).length
    cases g x <;> cases h x
    · exact ih
    · show _ + 1 <= _ + (_ + 1)
      exact Nat.succ_le_succ ih
    · show _ + 1 <= (_ + 1) + _
      rw [Nat.succ_add]; exact Nat.succ_le_succ ih
    · show _ + 1 <= (_ + 1) + (_ + 1)
      rw [Nat.succ_add]
      exact Nat.succ_le_succ (Nat.le_trans ih (Nat.le_succ _))

theorem filt_congr {α : Type} (g h : α -> Bool) (e : forall x, g x = h x) : forall L : List α,
    filtB g L = filtB h L
  | [] => rfl
  | x :: L => by
    show (match g x with
      | true => x :: filtB g L
      | false => filtB g L) = (match h x with
      | true => x :: filtB h L
      | false => filtB h L)
    rw [e x, filt_congr g h e L]

/-- Sum of a function over a list of DNFs. -/
def sumD (f : DNF -> Nat) : List DNF -> Nat
  | [] => 0
  | D :: Ds => f D + sumD f Ds

theorem filt_any (s : Nat) (L : List (List (Option Bool))) : forall Ds : List DNF,
    (filtB (fun v => anyD s v Ds) L).length <=
      sumD (fun D => (filtB (fun v => Nat.ble s (ht (ct D (get v)))) L).length) Ds
  | [] => by
    have e : filtB (fun v => anyD s v []) L = filtB (fun _ => false) L := filt_congr _ _ (fun _ => rfl) L
    rw [e]
    have z : forall L' : List (List (Option Bool)), (filtB (fun _ => false) L').length = 0 := by
      intro L'
      induction L' with
      | nil => rfl
      | cons x L' ih => exact ih
    rw [z]; exact Nat.le_refl 0
  | D :: Ds => by
    have e : filtB (fun v => anyD s v (D :: Ds)) L =
        filtB (fun v => Nat.ble s (ht (ct D (get v))) || anyD s v Ds) L := filt_congr _ _ (fun _ => rfl) L
    rw [e]
    exact Nat.le_trans (filt_or _ _ L) (Nat.add_le_add_left (filt_any s L Ds) _)

theorem sumD_le (f : DNF -> Nat) (B : Nat) : forall Ds : List DNF, (forall D, D ∈ Ds -> f D <= B) ->
    sumD f Ds <= Ds.length * B
  | [], _ => Nat.zero_le _
  | D :: Ds, h => by
    show f D + sumD f Ds <= (Ds.length + 1) * B
    rw [Nat.succ_mul, Nat.add_comm (Ds.length * B) B]
    exact Nat.add_le_add (h D (List.Mem.head Ds)) (sumD_le f B Ds (fun x hx => h x (List.Mem.tail D hx)))

theorem mul_sum_le (d : Nat) (f : DNF -> Nat) (B : Nat) : forall Ds : List DNF,
    (forall D, D ∈ Ds -> f D * d <= B) -> sumD f Ds * d <= Ds.length * B
  | [], _ => by
    show 0 * d <= 0 * B
    rw [Nat.zero_mul]; exact Nat.zero_le _
  | D :: Ds, h => by
    show (f D + sumD f Ds) * d <= (Ds.length + 1) * B
    rw [Found.Owf3.add_mul', Nat.succ_mul, Nat.add_comm (Ds.length * B) B]
    exact Nat.add_le_add (h D (List.Mem.head Ds)) (mul_sum_le d f B Ds (fun x hx => h x (List.Mem.tail D hx)))

/-- The switching lemma for a layer of M DNFs. -/
theorem layer_switching (Ds : List DNF) (k s d w : Nat)
    (hcst : forall D, D ∈ Ds -> forall t, t ∈ D -> Cst t)
    (hn : forall D, D ∈ Ds -> forall t, t ∈ D -> forall u, u ∈ vs t -> u < k + s + d)
    (hw : forall D, D ∈ Ds -> forall t, t ∈ D -> t.length <= w) :
    (filtB (fun v => anyD s v Ds) (VK (k + s + d) (k + s))).length * d ^ s <=
      Ds.length * (cR (k + s + d) (k + s) * (8 * w * (k + s)) ^ s) :=
  Nat.le_trans (Nat.mul_le_mul_right _ (filt_any s _ Ds))
    (mul_sum_le (d ^ s) _ _ Ds (fun D hD => switching D k s d w (hcst D hD) (hn D hD) (hw D hD)))

end Found.Pnp376

#print axioms Found.Pnp376.filt_or
#print axioms Found.Pnp376.filt_congr
#print axioms Found.Pnp376.filt_any
#print axioms Found.Pnp376.sumD_le
#print axioms Found.Pnp376.mul_sum_le
#print axioms Found.Pnp376.layer_switching

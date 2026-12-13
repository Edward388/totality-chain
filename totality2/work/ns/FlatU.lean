/-
  ns/FlatU.lean — T37 goal NS-CN1c-8 (a) (back from coordinates): for a list of modes ks without repetition, the
  field ufl ks s built from coordinates s (mode after mode, six rationals each) has coordinates s again:
  flat ks (ufl ks s) i = s i for i < 6·|ks|. With ns/FlatV this moves a lattice point of ℚ^{6|ks|} to a Galerkin
  field and back.
    ND            no repetition in a list of modes
    vecOf         the vector of V from six coordinates
    ufl           the field of coordinates s on ks (zero off ks)
    flat_congr    flat ks u depends only on u on ks
    flat_ufl      the statement
  Lean 4 core plus ns/FlatV. Proofs by hand.
-/
import ns.FlatV

namespace FlatU
open LibRat GalerkinQ FlatV

/-- No repetition. -/
def ND : List K3 → Prop
  | [] => True
  | k :: ks => ¬ k ∈ ks ∧ ND ks

/-- The vector with coordinates s 0, …, s 5. -/
def vecOf (s : Nat → Q) : V := ⟨⟨s 0, s 1⟩, ⟨s 2, s 3⟩, ⟨s 4, s 5⟩⟩

/-- The field with coordinates s on ks. -/
def ufl : List K3 → (Nat → Q) → K3 → V
  | [], _, _ => vz
  | k :: ks, s, q => if q = k then vecOf s else ufl ks (fun i => s (i + 6)) q

theorem flat_congr (u w : K3 → V) : ∀ ks : List K3, (∀ k, k ∈ ks → u k = w k) → ∀ i, flat ks u i = flat ks w i
  | [], _, _ => rfl
  | k :: _, h, 0 => by
    show (u k).x.re = (w k).x.re
    rw [h k (List.Mem.head _)]
  | k :: _, h, 1 => by
    show (u k).x.im = (w k).x.im
    rw [h k (List.Mem.head _)]
  | k :: _, h, 2 => by
    show (u k).y.re = (w k).y.re
    rw [h k (List.Mem.head _)]
  | k :: _, h, 3 => by
    show (u k).y.im = (w k).y.im
    rw [h k (List.Mem.head _)]
  | k :: _, h, 4 => by
    show (u k).z.re = (w k).z.re
    rw [h k (List.Mem.head _)]
  | k :: _, h, 5 => by
    show (u k).z.im = (w k).z.im
    rw [h k (List.Mem.head _)]
  | _ :: ks, h, i + 6 => flat_congr u w ks (fun j hj => h j (List.Mem.tail _ hj)) i

theorem ite_t {c : Prop} [d : Decidable c] {α : Type} (a b : α) (h : c) : (if c then a else b) = a := by
  cases d with
  | isTrue _ => rfl
  | isFalse hn => exact absurd h hn

theorem ite_f {c : Prop} [d : Decidable c] {α : Type} (a b : α) (h : ¬ c) : (if c then a else b) = b := by
  cases d with
  | isTrue hc => exact absurd hc h
  | isFalse _ => rfl

theorem ufl_head (k : K3) (ks : List K3) (s : Nat → Q) : ufl (k :: ks) s k = vecOf s := by
  show (if k = k then vecOf s else ufl ks (fun i => s (i + 6)) k) = vecOf s
  exact ite_t _ _ rfl

theorem ufl_tail (k q : K3) (ks : List K3) (s : Nat → Q) (h : q ≠ k) :
    ufl (k :: ks) s q = ufl ks (fun i => s (i + 6)) q := by
  show (if q = k then vecOf s else ufl ks (fun i => s (i + 6)) q) = ufl ks (fun i => s (i + 6)) q
  exact ite_f _ _ h

theorem lt6 (i n : Nat) (h : i + 6 < n + 6) : i < n :=
  Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ
    (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ h)))))

/-- **Coordinates of the field of coordinates.** -/
theorem flat_ufl : ∀ ks : List K3, ND ks → ∀ (s : Nat → Q) (i : Nat), i < 6 * ks.length → flat ks (ufl ks s) i = s i
  | [], _, _, i, hi => absurd hi (Nat.not_lt_zero i)
  | k :: ks, _, s, 0, _ => by
    exact congrArg (fun v => v.x.re) (ufl_head k ks s)
  | k :: ks, _, s, 1, _ => by
    exact congrArg (fun v => v.x.im) (ufl_head k ks s)
  | k :: ks, _, s, 2, _ => by
    exact congrArg (fun v => v.y.re) (ufl_head k ks s)
  | k :: ks, _, s, 3, _ => by
    exact congrArg (fun v => v.y.im) (ufl_head k ks s)
  | k :: ks, _, s, 4, _ => by
    exact congrArg (fun v => v.z.re) (ufl_head k ks s)
  | k :: ks, _, s, 5, _ => by
    exact congrArg (fun v => v.z.im) (ufl_head k ks s)
  | k :: ks, hnd, s, i + 6, hi => by
    show flat ks (ufl (k :: ks) s) i = s (i + 6)
    have hc : flat ks (ufl (k :: ks) s) i = flat ks (ufl ks (fun j => s (j + 6))) i :=
      flat_congr _ _ ks (fun j hj => ufl_tail k j ks s (fun e => hnd.1 (e ▸ hj))) i
    rw [hc]
    exact flat_ufl ks hnd.2 (fun j => s (j + 6)) i (lt6 i (6 * ks.length) hi)

end FlatU

#print axioms FlatU.vecOf
#print axioms FlatU.ufl
#print axioms FlatU.flat_congr
#print axioms FlatU.ite_t
#print axioms FlatU.ite_f
#print axioms FlatU.ufl_head
#print axioms FlatU.ufl_tail
#print axioms FlatU.lt6
#print axioms FlatU.flat_ufl

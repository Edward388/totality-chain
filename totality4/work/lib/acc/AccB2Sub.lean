/-
  lib/acc/AccB2Sub.lean — T46 shared library, P vs NP cell 5' (round 650). **Only the forms that are used count.**
  If the mod 6 values of the forms A g for g in a list L determine bit 1 of the input count on {0,1}^n, then
  n < 28 (L.length + 1) (b2_sub6); the same with mod 3 and 18 (b2_sub3). Forms that vanish on all n coordinates
  carry no information (lf_zero), so a circuit's gates whose input weights are all zero on the live coordinates
  can be dropped from the count.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccB2Forms6
namespace LibAccB2Sub
set_option autoImplicit false
open LibAccEisRun (cnt lf)
open LibAccB2Forms (bit1)
open LibMod (md)

def gd : List Nat → Nat → Nat
  | [], _ => 0
  | a :: _, 0 => a
  | _ :: l, i + 1 => gd l i

theorem mem_gd : ∀ (L : List Nat) (g : Nat), g ∈ L → ∃ i, i < L.length ∧ gd L i = g
  | [], _, h => nomatch h
  | _ :: l, g, h => by
    cases h with
    | head => exact ⟨0, Nat.succ_pos _, rfl⟩
    | tail _ h2 =>
      obtain ⟨i, hi, he⟩ := mem_gd l g h2
      exact ⟨i + 1, Nat.succ_lt_succ hi, he⟩

theorem gd_mem : ∀ (L : List Nat) (i : Nat), i < L.length → gd L i ∈ L
  | [], i, h => absurd h (Nat.not_lt_zero i)
  | _ :: _, 0, _ => List.Mem.head _
  | _ :: l, i + 1, h => List.Mem.tail _ (gd_mem l i (Nat.lt_of_succ_lt_succ h))

/-- **Forms mod 6 indexed by a list: n < 28 (L.length + 1).** -/
theorem b2_sub6 (n : Nat) (L : List Nat) (A : Nat → Nat → Nat)
    (H : ∀ x y : List Bool, x.length = n → y.length = n →
      (∀ g, g ∈ L → md 6 (lf (A g) x) = md 6 (lf (A g) y)) → bit1 (cnt x) = bit1 (cnt y)) :
    n < 28 * (L.length + 1) :=
  LibAccB2Forms6.b2_forms6_lin n L.length (fun i => A (gd L i))
    (fun x y hx hy hm => H x y hx hy (fun g hg => by
      obtain ⟨i, hi, he⟩ := mem_gd L g hg
      rw [← he]; exact hm i hi))

/-- **Forms mod 3 indexed by a list: n < 18 (L.length + 1).** -/
theorem b2_sub3 (n : Nat) (L : List Nat) (A : Nat → Nat → Nat)
    (H : ∀ x y : List Bool, x.length = n → y.length = n →
      (∀ g, g ∈ L → md 3 (lf (A g) x) = md 3 (lf (A g) y)) → bit1 (cnt x) = bit1 (cnt y)) :
    n < 18 * (L.length + 1) :=
  LibAccB2Forms.b2_forms_lin n L.length (fun i => A (gd L i))
    (fun x y hx hy hm => H x y hx hy (fun g hg => by
      obtain ⟨i, hi, he⟩ := mem_gd L g hg
      rw [← he]; exact hm i hi))

/-- A form whose weights vanish on the first n positions is zero on inputs of length n. -/
theorem lf_zero (l : Nat → Nat) : ∀ (x : List Bool), (∀ j, j < x.length → l j = 0) → lf l x = 0
  | [], _ => rfl
  | b :: w, h => by
    show cond b (l w.length) 0 + lf l w = 0
    rw [h w.length (Nat.lt_succ_self _), lf_zero l w (fun j hj => h j (Nat.lt_succ_of_lt hj))]
    cases b <;> rfl

/-- **Dropping dead forms**: if the forms outside L vanish on the n positions, the full hypothesis implies the
    one over L, so n < 28 (L.length + 1). -/
theorem b2_drop6 (n r : Nat) (L : List Nat) (A : Nat → Nat → Nat)
    (hz : ∀ g, g < r → g ∈ L ∨ ∀ j, j < n → A g j = 0)
    (H : ∀ x y : List Bool, x.length = n → y.length = n →
      (∀ g, g < r → md 6 (lf (A g) x) = md 6 (lf (A g) y)) → bit1 (cnt x) = bit1 (cnt y)) :
    n < 28 * (L.length + 1) :=
  b2_sub6 n L A (fun x y hx hy hm => H x y hx hy (fun g hg => by
    cases hz g hg with
    | inl hL => exact hm g hL
    | inr h0 =>
      rw [lf_zero (A g) x (fun j hj => h0 j (by rw [← hx]; exact hj)),
          lf_zero (A g) y (fun j hj => h0 j (by rw [← hy]; exact hj))]))

end LibAccB2Sub

#print axioms LibAccB2Sub.gd
#print axioms LibAccB2Sub.mem_gd
#print axioms LibAccB2Sub.gd_mem
#print axioms LibAccB2Sub.b2_sub6
#print axioms LibAccB2Sub.b2_sub3
#print axioms LibAccB2Sub.lf_zero
#print axioms LibAccB2Sub.b2_drop6

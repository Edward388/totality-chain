/-
  lib/acc/AccMergeGate.lean — T46 shared library (P vs NP cell 5' round 1724, wires_to_gates for layers >= 2).
  In layers above the first, gate inputs are outputs of gates below (natural numbers), not input bits, so blocks do
  not apply. Instead: a gate whose support meets the free gates below in one gate u is, once the other gates below are
  fixed (their values become a constant shift c), the composite of an ACC gate with gate u. ACC gates of modulus M are
  closed under post-composition (accG_post) and the composite x |-> h2 (c + a * h1 x) is again an ACC gate (merge_acc),
  so the two gates fuse into one gate reading the inputs of u (merge_gate): depth stays, one gate per consumer.
    accG_post, merge_acc, merge_gate
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccFlatGate
import lib.acc.AccBlkFun
import lib.acc.AccW5Mask

namespace LibAccMergeGate
set_option autoImplicit false
open LibMod (md)
open LibAccDep2Sep (gsum gsum_congr)
open LibAccW5SplitG (layG AccG)

/-- **post-composition**: f after an ACC gate is an ACC gate. -/
theorem accG_post (M : Nat) (h : Nat → Nat) (f : Nat → Nat) (hh : AccG M h) : AccG M (fun s => f (h s)) :=
  match hh with
  | ⟨g, hg⟩ => ⟨fun r z => f (g r z), fun s => by show f (h s) = f (g (md M s) (Nat.beq s 0)); rw [hg s]⟩

/-- the fused gate. -/
theorem merge_acc (M : Nat) (h1 h2 : Nat → Nat) (c a : Nat) (hh : AccG M h1) :
    AccG M (fun s => h2 (c + a * h1 s)) :=
  accG_post M h1 (fun y => h2 (c + a * y)) hh

theorem gsum_one_pt (f : Nat → Nat) (u : Nat) : ∀ R, u < R → (∀ t, t < R → t ≠ u → f t = 0) → gsum f R = f u
  | 0, h, _ => absurd h (Nat.not_lt_zero u)
  | R + 1, h, hz => by
    show gsum f R + f (R) = f u
    cases Nat.lt_or_ge u R with
    | inl hl =>
      rw [gsum_one_pt f u R hl (fun t ht hne => hz t (Nat.lt_succ_of_lt ht) hne),
        hz R (Nat.lt_succ_self R) (fun e => Nat.lt_irrefl u (by rw [e] at hl; exact hl)), Nat.add_zero]
    | inr hg =>
      have e : u = R := Nat.le_antisymm (Nat.le_of_lt_succ h) hg
      rw [LibAccBlkFun.gs_zero_of f R (fun t ht => hz t (Nat.lt_succ_of_lt ht)
        (fun e2 => Nat.lt_irrefl R (by rw [e2, e] at ht; exact ht))), Nat.zero_add, e]

/-- **merge_gate**: if gate i of the upper layer has nonzero weight on predecessor t only at the free gate u, or at
    fixed predecessors (values v' t), it equals the fused gate applied to the sum of gate u. -/
theorem merge_gate (R : Nat) (w2 h2 : Nat → Nat → Nat) (i u : Nat) (hu : u < R) (fr : Nat → Bool)
    (v v' : Nat → Nat) (s : Nat) (h1u : Nat → Nat) (hvu : v u = h1u s)
    (hone : ∀ t, t < R → w2 i t ≠ 0 → fr t = true → t = u) (hfr : fr u = true)
    (hoff : ∀ t, t < R → fr t = false → v t = v' t) :
    layG R w2 h2 v i =
      h2 i (gsum (fun t => cond (fr t) 0 (w2 i t * v' t)) R + w2 i u * h1u s) := by
  show h2 i (gsum (fun t => w2 i t * v t) R) = _
  have split : ∀ t, t < R → w2 i t * v t = cond (fr t) 0 (w2 i t * v' t) + cond (Nat.beq t u) (w2 i u * v u) 0 := by
    intro t ht
    cases ef : fr t with
    | false =>
      have tu : Nat.beq t u = false := by
        cases eb : Nat.beq t u with
        | false => rfl
        | true => rw [Nat.eq_of_beq_eq_true eb, hfr] at ef; exact Bool.noConfusion ef
      show w2 i t * v t = w2 i t * v' t + cond (Nat.beq t u) (w2 i u * v u) 0
      rw [tu, hoff t ht ef]; rfl
    | true =>
      show w2 i t * v t = 0 + cond (Nat.beq t u) (w2 i u * v u) 0
      cases eb : Nat.beq t u with
      | true => rw [Nat.eq_of_beq_eq_true eb, Nat.zero_add]; rfl
      | false =>
        cases Nat.decEq (w2 i t) 0 with
        | isTrue h0 => rw [h0, Nat.zero_mul]; rfl
        | isFalse h0 =>
          have := hone t ht h0 ef
          rw [this, LibAccW5Mask.beq_self] at eb; exact Bool.noConfusion eb
  rw [gsum_congr _ _ R split, LibAccBlkFun.gs_add,
    gsum_one_pt (fun t => cond (Nat.beq t u) (w2 i u * v u) 0) u R hu (fun t _ hne => by
      cases eb : Nat.beq t u with
      | false => rfl
      | true => exact absurd (Nat.eq_of_beq_eq_true eb) hne)]
  show h2 i (_ + cond (Nat.beq u u) (w2 i u * v u) 0) = _
  rw [LibAccW5Mask.beq_self, hvu]; rfl

end LibAccMergeGate

#print axioms LibAccMergeGate.accG_post
#print axioms LibAccMergeGate.merge_acc
#print axioms LibAccMergeGate.gsum_one_pt
#print axioms LibAccMergeGate.merge_gate

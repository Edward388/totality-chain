/-
  lib/acc/AccModAccept.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3), 5' round 134: the acceptance side.
  ARep q k gs c: the sum of OR/NOR gates plus c is divisible by q exactly when AND_k is TRUE (the MOD_q gate accepts
  at 0). Splitting on the last variable still makes the gates that do not read it represent AND_n (stepA), but
  setting the variable to 0 only says the sum is never divisible by q, which carries no information about the gates
  that read it; what survives is that they are not absent (w_ne). The doubling of AccModOrQ becomes +1, and the
  bound is linear (acc_lb: n+1 gates for AND_{n+1}). For composite q this is the side where Barrington–Beigel–
  Rudich representations are subexponential, so no splitting argument can give more here (wall W33).
    ARep, andN_true, stepA, w_ne, acc_lb
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccModOrQ

namespace LibAccModAccept
open LibAccModFlip LibAccModOr LibAccModOrQ

def ARep (q : Int) (k : Nat) (gs : List ((Nat → Bool) × Bool)) (c : Int) : Prop :=
  ∀ x, Dv q (sz x k gs + c) ↔ andN x k = true

theorem andN_true : ∀ k, andN (fun _ => true) k = true
  | 0 => rfl
  | k + 1 => andN_true k

theorem stepA (q : Int) (m : Nat) (gs : List ((Nat → Bool) × Bool)) (c : Int) (h : ARep q (m + 1) gs c) :
    ARep q m (fO m gs) (cw (fW m gs) + c) := fun x => by
  have h1 := h (st x m true)
  rw [sz_split (st x m true) (m + 1) m gs, sz_O, sz_W1, andN_st] at h1
  have e : sz x m (fO m gs) + cw (fW m gs) + c = sz x m (fO m gs) + (cw (fW m gs) + c) := by
    generalize sz x m (fO m gs) = a
    generalize cw (fW m gs) = b
    lib_int
  rw [e] at h1
  exact h1

/-- the gates reading the last variable are not absent. -/
theorem w_ne (q : Int) (m : Nat) (gs : List ((Nat → Bool) × Bool)) (c : Int) (h : ARep q (m + 1) gs c) :
    1 ≤ (fW m gs).length :=
  match hw : fW m gs with
  | [] => by
    have h1 := h (st (fun _ => true) m true)
    have h0 := h (st (fun _ => true) m false)
    rw [sz_split (st (fun _ => true) m true) (m + 1) m gs, sz_O, sz_W1, andN_st, hw] at h1
    rw [sz_split (st (fun _ => true) m false) (m + 1) m gs, sz_O, sz_W0, andN_st, hw] at h0
    have d := h1.mpr (by
      show andN (fun _ => true) m = true
      exact andN_true m)
    exact Bool.noConfusion (h0.mp d)
  | _ :: l => Nat.succ_le_succ (Nat.zero_le l.length)

/-- **The acceptance side: only a linear bound.** -/
theorem acc_lb (q : Int) : ∀ n (gs : List ((Nat → Bool) × Bool)) (c : Int), ARep q (n + 1) gs c → n + 1 ≤ gs.length
  | 0, gs, c, h => Nat.le_trans (w_ne q 0 gs c h)
      (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_of_eq (len_split 0 gs)))
  | n + 1, gs, c, h => by
    have hO := acc_lb q n (fO (n + 1) gs) _ (stepA q (n + 1) gs c h)
    have hW := w_ne q (n + 1) gs c h
    rw [← len_split (n + 1) gs]
    exact Nat.add_le_add hO hW

end LibAccModAccept

#print axioms LibAccModAccept.andN_true
#print axioms LibAccModAccept.stepA
#print axioms LibAccModAccept.w_ne
#print axioms LibAccModAccept.acc_lb

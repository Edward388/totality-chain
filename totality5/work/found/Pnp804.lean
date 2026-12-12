/-
  T330 piece 804. found/Pnp804 -- adding a constant to a binary register inside an indexed program
  (route (a)-2, route R1: c INC blocks in a row move a position counter by c, as when the
  simulator steps from one log record to the next, c = w + 2).

  IIncChain q o r t c: INC blocks at o, o + 7, ..., o + 7 (c - 1). From o with r = l and t empty,
  the run reaches o + 7 c within c (6 B + 3) steps for any B >= |l| + c, with binV r grown by c,
  t empty, and the other registers kept (iinc_chain). Helpers: lead_le, len_incL.
    * IIncChain; lead_le, len_incL, iinc_chain.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp802

namespace Found.Pnp804

open Found.Pnp774 (IIns binV)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp779 (lead incL binV_inc Keep keep_trans)
open Found.Pnp802 (IIncAt iinc_run)

def IIncChain (q : List IIns) (o r t c : Nat) : Prop := forall m, m < c -> IIncAt q (o + 7 * m) r t

theorem lead_le : forall l : List Bool, lead l <= l.length
  | [] => Nat.le_refl 0
  | false :: _ => Nat.zero_le _
  | true :: l => Nat.succ_le_succ (lead_le l)

theorem len_incL : forall l : List Bool, (incL l).length <= l.length + 1
  | [] => Nat.le_refl 1
  | false :: _ => Nat.le_succ _
  | true :: l => Nat.succ_le_succ (len_incL l)

theorem iinc_chain (xs : List (List Bool)) (q : List IIns) (r t : Nat) (hrt : Nat.beq r t = false) (B : Nat) :
    forall (c o : Nat) (l : List Bool) (x : Nat -> List Bool), IIncChain q o r t c -> x r = l -> x t = [] ->
      l.length + c <= B ->
      Exists fun N => Exists fun y => N <= c * (6 * B + 3) /\ IRuns xs q N o x (o + 7 * c) y /\
        binV (y r) = binV l + c /\ y t = [] /\ Keep r t x y
  | 0, o, l, x, _, hr, ht, _ => ⟨0, x, Nat.zero_le _, And.intro rfl (fun _ => rfl),
      congrArg binV hr, ht, fun _ _ _ => rfl⟩
  | c + 1, o, l, x, hc, hr, ht, hB => by
    have h0 : IIncAt q o r t := hc 0 (Nat.succ_pos c)
    obtain ⟨N1, y1, b1, R1, a1, t1, k1⟩ := iinc_run xs q o r t h0 hrt l x hr ht
    have hc' : IIncChain q (o + 7) r t c := fun m hm => by
      have e : o + 7 + 7 * m = o + 7 * (m + 1) := by
        rw [Nat.add_assoc, Nat.add_comm 7 (7 * m)]; rfl
      rw [e]
      exact hc (m + 1) (Nat.succ_lt_succ hm)
    have hB' : (incL l).length + c <= B := by
      refine Nat.le_trans (Nat.add_le_add_right (len_incL l) c) ?_
      rw [Nat.add_assoc, Nat.add_comm 1 c]
      exact hB
    obtain ⟨N2, y2, b2, R2, a2, t2, k2⟩ := iinc_chain xs q r t hrt B c (o + 7) (incL l) y1 hc' a1 t1 hB'
    refine ⟨N1 + N2, y2, ?_, ?_, ?_, t2, keep_trans r t _ _ _ k1 k2⟩
    · have hl : lead l <= B :=
        Nat.le_trans (lead_le l) (Nat.le_trans (Nat.le_add_right _ (c + 1)) hB)
      have b1' : N1 <= 6 * B + 3 :=
        Nat.le_trans b1 (Nat.add_le_add_right (Nat.mul_le_mul_left 6 hl) 3)
      rw [Nat.succ_mul, Nat.add_comm (c * (6 * B + 3))]
      exact Nat.add_le_add b1' b2
    · have e : o + 7 + 7 * c = o + 7 * (c + 1) := by
        rw [Nat.add_assoc, Nat.add_comm 7 (7 * c)]; rfl
      rw [← e]
      exact iruns_seq xs q N1 N2 o (o + 7) (o + 7 + 7 * c) x y1 y2 R1 R2
    · rw [a2, binV_inc, Nat.add_assoc, Nat.add_comm 1 c]

end Found.Pnp804

#print axioms Found.Pnp804.lead_le
#print axioms Found.Pnp804.len_incL
#print axioms Found.Pnp804.iinc_chain

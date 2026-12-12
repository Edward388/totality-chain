/-
  T330 piece 819. found/Pnp819 -- amortized cost of repeated increments (route (a)-2, route R1:
  c INC blocks cost O(c + ones) steps, not O(c log), so the position counters of the simulator
  move in linear total time).

  ones l counts the true bits. One increment trades its leading ones for one new one:
  ones (incL l) + lead l = ones l + 1 (ones_inc). Hence the c blocks of Pnp804 run within
  9 c + 6 ones l steps (iinc_chainA), the potential argument for a binary counter.
    * ones; ones_inc, ar5, ar7, iinc_chainA.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp804

namespace Found.Pnp819

open Found.Pnp774 (IIns binV)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp779 (lead incL binV_inc Keep keep_trans)
open Found.Pnp802 (IIncAt iinc_run)
open Found.Pnp804 (IIncChain)

def ones : List Bool -> Nat
  | [] => 0
  | false :: l => ones l
  | true :: l => ones l + 1

theorem ones_inc : forall l : List Bool, ones (incL l) + lead l = ones l + 1
  | [] => rfl
  | false :: _ => rfl
  | true :: l => by
    show ones (incL l) + (lead l + 1) = ones l + 1 + 1
    rw [← Nat.add_assoc, ones_inc l]

theorem ar5 (L B C : Nat) : (L + 3) + (C + B) = C + (B + L) + 3 := by
  rw [Nat.add_comm (L + 3) (C + B), ← Nat.add_assoc (C + B) L 3, Nat.add_assoc C B L]

theorem ar7 (C O : Nat) : C + (O + 6) + 3 = C + 9 + O := by
  rw [Nat.add_assoc C (O + 6) 3, Nat.add_assoc O 6 3, Nat.add_comm O (6 + 3), ← Nat.add_assoc]

theorem iinc_chainA (xs : List (List Bool)) (q : List IIns) (r t : Nat) (hrt : Nat.beq r t = false) :
    forall (c o : Nat) (l : List Bool) (x : Nat -> List Bool), IIncChain q o r t c -> x r = l -> x t = [] ->
      Exists fun N => Exists fun y => N + 6 * ones (y r) <= 9 * c + 6 * ones l /\
        IRuns xs q N o x (o + 7 * c) y /\ binV (y r) = binV l + c /\ y t = [] /\ Keep r t x y
  | 0, o, l, x, _, hr, ht => ⟨0, x, by rw [hr, Nat.zero_add]; exact Nat.le_refl _,
      And.intro rfl (fun _ => rfl), congrArg binV hr, ht, fun _ _ _ => rfl⟩
  | c + 1, o, l, x, hc, hr, ht => by
    have h0 : IIncAt q o r t := hc 0 (Nat.succ_pos c)
    obtain ⟨N1, y1, b1, R1, a1, t1, k1⟩ := iinc_run xs q o r t h0 hrt l x hr ht
    have hc' : IIncChain q (o + 7) r t c := fun m hm => by
      have e : o + 7 + 7 * m = o + 7 * (m + 1) := by
        rw [Nat.add_assoc, Nat.add_comm 7 (7 * m)]; rfl
      rw [e]
      exact hc (m + 1) (Nat.succ_lt_succ hm)
    obtain ⟨N2, y2, b2, R2, a2, t2, k2⟩ := iinc_chainA xs q r t hrt c (o + 7) (incL l) y1 hc' a1 t1
    refine ⟨N1 + N2, y2, ?_, ?_, ?_, t2, keep_trans r t _ _ _ k1 k2⟩
    · have e1 : 6 * ones (incL l) + 6 * lead l = 6 * ones l + 6 := by
        rw [← Nat.mul_add, ones_inc, Nat.mul_add]
      have s1 : N1 + N2 + 6 * ones (y2 r) <= (6 * lead l + 3) + (9 * c + 6 * ones (incL l)) := by
        rw [Nat.add_assoc]
        exact Nat.add_le_add b1 b2
      refine Nat.le_trans s1 (Nat.le_of_eq ?_)
      rw [ar5, e1, ar7]
      rfl
    · have e : o + 7 + 7 * c = o + 7 * (c + 1) := by
        rw [Nat.add_assoc, Nat.add_comm 7 (7 * c)]; rfl
      rw [← e]
      exact iruns_seq xs q N1 N2 o (o + 7) (o + 7 + 7 * c) x y1 y2 R1 R2
    · rw [a2, binV_inc, Nat.add_assoc, Nat.add_comm 1 c]

end Found.Pnp819

#print axioms Found.Pnp819.ones_inc
#print axioms Found.Pnp819.ar5
#print axioms Found.Pnp819.ar7
#print axioms Found.Pnp819.iinc_chainA

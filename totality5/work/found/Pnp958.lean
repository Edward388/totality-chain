/-
  T330 piece 958. found/Pnp958 -- comparing a unary register with a constant (route (a)-2, route R1:
  the acceptance test of the universal check compares the final pc of the log with the accepting
  place H of the simulated program, a constant of the program; a chain of H + 1 pops does it).

  CmpAt q o R H Acc Bad: at o + j for j < H a pop of R (empty goes to Bad, a bit to o + j + 1) and
  at o + H a pop of R (empty goes to Acc, a bit to Bad). If R holds n ones the run reaches Acc when
  n = H (cmp_eq) and Bad when n differs from H (cmp_ne).
    * CmpAt; cmp_shift, cmp_eq, cmp_ne.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp810
import found.Pnp801

namespace Found.Pnp958

open Found.Pnp20 (upd upd_same upd_other)
open Found.Pnp774 (IIns inthI)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp801 (irun1_pop_nil irun1_pop_cons)
open Found.Pnp810 (trs)

structure CmpAt (q : List IIns) (o R H Acc Bad : Nat) : Prop where
  ch : forall j, j < H -> inthI q (o + j) = some (.base (.pop R Bad (o + j + 1) (o + j + 1)))
  fin : inthI q (o + H) = some (.base (.pop R Acc Bad Bad))

theorem cmp_shift (q : List IIns) (o R H Acc Bad : Nat) (h : CmpAt q o R (H + 1) Acc Bad) :
    CmpAt q (o + 1) R H Acc Bad := by
  refine ⟨fun j hj => ?_, ?_⟩
  · have := h.ch (j + 1) (Nat.succ_lt_succ hj)
    rw [show o + (j + 1) = o + 1 + j by rw [Nat.add_assoc, Nat.add_comm 1 j]] at this
    exact this
  · have := h.fin
    rw [show o + (H + 1) = o + 1 + H by rw [Nat.add_assoc, Nat.add_comm 1 H]] at this
    exact this

theorem cmp_eq (xs : List (List Bool)) (q : List IIns) (R Acc Bad : Nat) : forall (H o : Nat) (x : Nat -> List Bool),
    CmpAt q o R H Acc Bad -> x R = trs H -> Exists fun N => Exists fun y => IRuns xs q N o x Acc y
  | 0, o, x, h, hx => ⟨1, x, irun1_pop_nil xs q o R Acc Bad Bad h.fin x hx⟩
  | H + 1, o, x, h, hx => by
    have r1 := irun1_pop_cons xs q o R Bad (o + 0 + 1) (o + 0 + 1) (h.ch 0 (Nat.zero_lt_succ H)) x true (trs H) hx
    obtain ⟨N, y, R2⟩ := cmp_eq xs q R Acc Bad H (o + 1) (upd x R (trs H)) (cmp_shift q o R H Acc Bad h) (upd_same x R _)
    exact ⟨1 + N, y, iruns_seq xs q 1 N o (o + 0 + 1) Acc x _ y r1 R2⟩

theorem cmp_ne (xs : List (List Bool)) (q : List IIns) (R Acc Bad : Nat) : forall (H o n : Nat) (x : Nat -> List Bool),
    CmpAt q o R H Acc Bad -> x R = trs n -> (n = H -> False) ->
      Exists fun N => Exists fun y => IRuns xs q N o x Bad y
  | 0, o, 0, _, _, _, hne => absurd rfl hne
  | 0, o, n + 1, x, h, hx, _ => ⟨1, _, irun1_pop_cons xs q o R Acc Bad Bad h.fin x true (trs n) hx⟩
  | H + 1, o, 0, x, h, hx, _ => ⟨1, x, irun1_pop_nil xs q o R Bad (o + 0 + 1) (o + 0 + 1) (h.ch 0 (Nat.zero_lt_succ H)) x hx⟩
  | H + 1, o, n + 1, x, h, hx, hne => by
    have r1 := irun1_pop_cons xs q o R Bad (o + 0 + 1) (o + 0 + 1) (h.ch 0 (Nat.zero_lt_succ H)) x true (trs n) hx
    obtain ⟨N, y, R2⟩ := cmp_ne xs q R Acc Bad H (o + 1) n (upd x R (trs n)) (cmp_shift q o R H Acc Bad h)
      (upd_same x R _) (fun e => hne (congrArg Nat.succ e))
    exact ⟨1 + N, y, iruns_seq xs q 1 N o (o + 0 + 1) Bad x _ y r1 R2⟩

end Found.Pnp958

#print axioms Found.Pnp958.cmp_shift
#print axioms Found.Pnp958.cmp_eq
#print axioms Found.Pnp958.cmp_ne

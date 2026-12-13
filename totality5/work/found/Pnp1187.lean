/-
  T330 piece 1187. found/Pnp1187 -- the failing spend with a step bound and kept registers (route
  (a)-2, PNP_MAP note 91 progress 14, step (s4b): the verifier must stop within a linear number of
  steps also when the pre-check fails, and the output block must still see its registers; so the
  failing run of the block of Pnp1175 is redone with the bound 4 e + 3 and with every register
  other than r, s and L kept. SpendFailB carries both: a run to Fail within A e + B steps that keeps
  every register satisfying the predicate Out).

  drain_failK, SpendFailB, cons_spendFailB.
    * SpendFailB; drain_failK, cons_spendFailB.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1176

namespace Found.Pnp1187

open Found.Pnp20 (Ins upd upd_same upd_other)
open Found.Pnp774 (IIns inthI)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp801 (irun1_jmp irun1_push irun1_pop_nil irun1_pop_cons)
open Found.Pnp810 (trs)
open Found.Pnp831 (beq_symm)
open Found.Pnp1175 (ConsAt)

/-- A failing spend: from a budget e below c the run reaches Fail within A e + B steps and keeps
  every register satisfying Out. -/
def SpendFailB (xs : List (List Bool)) (q : List IIns) (o Fail L c A B : Nat) (P : (Nat -> List Bool) -> Prop)
    (Out : Nat -> Prop) : Prop :=
  forall x e, P x -> x L = trs e -> e < c -> Exists fun N => Exists fun y => N <= A * e + B /\ IRuns xs q N o x Fail y /\
    forall j, Out j -> y j = x j

section
variable (xs : List (List Bool)) (q : List IIns) (o r s L Fail Ok : Nat) (h : ConsAt q o r s L Fail Ok)
  (hrs : Nat.beq r s = false) (hrL : Nat.beq r L = false) (hsL : Nat.beq s L = false)

include h hrs hrL hsL in
theorem drain_failK : forall (e d : Nat) (x : Nat -> List Bool), x r = trs (e + 1 + d) -> x L = trs e ->
    Exists fun y => IRuns xs q (4 * e + 3) o x Fail y /\
      forall j, Nat.beq j r = false -> Nat.beq j s = false -> Nat.beq j L = false -> y j = x j
  | 0, d, x, hr, hL => by
    have R1 := irun1_pop_cons xs q o r (o + 4) (o + 1) (o + 1) h.p1 x true (trs (0 + d)) (hr.trans (Found.Pnp832.trs_add 0 d))
    let x1 := upd x r (trs (0 + d))
    have R2 := irun1_push xs q (o + 1) s true h.p2 x1
    let x2 := upd x1 s (true :: x1 s)
    have x2L : x2 L = [] := (upd_other x1 s L _ (beq_symm s L hsL)).trans ((upd_other x r L _ (beq_symm r L hrL)).trans hL)
    have R3 := irun1_pop_nil xs q (o + 2) L Fail (o + 3) (o + 3) h.p3 x2 x2L
    exact ⟨x2, iruns_seq xs q _ 1 o (o + 2) Fail x x2 x2 (iruns_seq xs q 1 1 o (o + 1) (o + 2) x x1 x2 R1 R2) R3,
      fun j jr js _ => (upd_other x1 s j _ js).trans (upd_other x r j _ jr)⟩
  | e + 1, d, x, hr, hL => by
    have R1 := irun1_pop_cons xs q o r (o + 4) (o + 1) (o + 1) h.p1 x true (trs (e + 1 + d))
      (hr.trans (Found.Pnp832.trs_add (e + 1) d))
    let x1 := upd x r (trs (e + 1 + d))
    have R2 := irun1_push xs q (o + 1) s true h.p2 x1
    let x2 := upd x1 s (true :: x1 s)
    have x2L : x2 L = true :: trs e := (upd_other x1 s L _ (beq_symm s L hsL)).trans ((upd_other x r L _ (beq_symm r L hrL)).trans hL)
    have R3 := irun1_pop_cons xs q (o + 2) L Fail (o + 3) (o + 3) h.p3 x2 true (trs e) x2L
    let x3 := upd x2 L (trs e)
    have R4 := irun1_jmp xs q (o + 3) o h.p4 x3
    have x3r : x3 r = trs (e + 1 + d) := (upd_other x2 L r _ hrL).trans ((upd_other x1 s r _ hrs).trans (upd_same x r _))
    have x3L : x3 L = trs e := upd_same x2 L _
    obtain ⟨y, R, k⟩ := drain_failK e d x3 x3r x3L
    have T := iruns_seq xs q _ _ o o Fail x x3 y
      (iruns_seq xs q _ 1 o (o + 3) o x x3 x3 (iruns_seq xs q _ 1 o (o + 2) (o + 3) x x2 x3
        (iruns_seq xs q 1 1 o (o + 1) (o + 2) x x1 x2 R1 R2) R3) R4) R
    have e1 : 1 + 1 + 1 + 1 + (4 * e + 3) = 4 * (e + 1) + 3 := by lib_nat
    rw [e1] at T
    exact ⟨y, T, fun j jr js jL => (k j jr js jL).trans ((upd_other x2 L j _ jL).trans
      ((upd_other x1 s j _ js).trans (upd_other x r j _ jr)))⟩

include h hrs hrL hsL in
theorem cons_spendFailB (a : Nat) : SpendFailB xs q o Fail L a 4 3 (fun x => x r = trs a /\ x s = [])
    (fun j => Nat.beq j r = false /\ Nat.beq j s = false /\ Nat.beq j L = false) := by
  intro x e hP hL he
  obtain ⟨d, hd⟩ := Nat.le.dest he
  obtain ⟨y, R, k⟩ := drain_failK xs q o r s L Fail Ok h hrs hrL hsL e d x (hP.1.trans (congrArg trs hd.symm)) hL
  exact ⟨_, y, Nat.le_refl _, R, fun j hj => k j hj.1 hj.2.1 hj.2.2⟩

end

end Found.Pnp1187

#print axioms Found.Pnp1187.drain_failK
#print axioms Found.Pnp1187.cons_spendFailB

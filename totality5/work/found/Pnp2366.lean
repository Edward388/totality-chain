/-
  T330 piece 2366. found/Pnp2366 -- the register loop decides the record check (cell 3, step (S0')).

  stkO_stk: when the register check stk (Pnp2300) is true, stkO (Pnp2357) returns some (replay, fin). okR_true /
  okR_of: a pass of register r accepts exactly when stk of r is true and the replay ends at |p|. all_ok / ok_all:
  allOk (Pnp2365) over r, ..., r+R-1 is true exactly when every pass accepts. all_rec / rec_all: for R >= 1 and
  R >= regB p, allOk over 0, ..., R-1 is true exactly when RecOk p x t (Pnp2302) holds (registers from regB p on are
  never touched, stk_free).
    * stkO_stk, okR_true, okR_of, ok_all, all_ok, all_rec, rec_all.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2365
import lib.Semi

namespace Found.Pnp2366

set_option autoImplicit false

open Found.Pnp20 (Ins nthI beq_refl')
open Found.Pnp59 (inpR)
open Found.Pnp2300 (nextPc stkStep stk replay beq_eq)
open Found.Pnp2302 (fin regB stk_free RecOk)
open Found.Pnp2357 (stkO stkO_cons stkO_some)
open Found.Pnp2365 (okR allOk)

theorem stkO_stk (p : List Ins) (r : Nat) : forall (t : List (Option Bool)) (pc : Nat) (s : List Bool),
    stk p r pc s t = true -> stkO p r pc s t = some (replay p pc t, fin p r pc s t)
  | [], _, _, _ => rfl
  | e :: t, pc, s, h => by
    cases hs : stkStep r (nthI p pc) s e with
    | none =>
      have h2 : stk p r pc s (e :: t) = false := by
        show (match stkStep r (nthI p pc) s e with
          | none => false
          | some s' => stk p r (nextPc (nthI p pc) pc e) s' t) = false
        rw [hs]
      rw [h2] at h
      cases h
    | some s' =>
      rw [stkO_cons p r pc s s' e t hs]
      have h2 : stk p r pc s (e :: t) = stk p r (nextPc (nthI p pc) pc e) s' t := by
        show (match stkStep r (nthI p pc) s e with
          | none => false
          | some s' => stk p r (nextPc (nthI p pc) pc e) s' t) = _
        rw [hs]
      have h3 : fin p r pc s (e :: t) = fin p r (nextPc (nthI p pc) pc e) s' t := by
        show (match stkStep r (nthI p pc) s e with
          | none => s
          | some s' => fin p r (nextPc (nthI p pc) pc e) s' t) = _
        rw [hs]
      rw [h3]
      rw [h2] at h
      exact stkO_stk p r t _ s' h

theorem okR_true (p : List Ins) (x : List Bool) (t : List (Option Bool)) (r : Nat) (h : okR p x t r = true) :
    stk p r 0 (inpR x r) t = true /\ replay p 0 t = p.length := by
  cases ho : stkO p r 0 (inpR x r) t with
  | none =>
    have h2 : okR p x t r = false := by
      show (match stkO p r 0 (inpR x r) t with
        | some (pf, _) => Nat.beq pf p.length
        | none => false) = false
      rw [ho]
    rw [h2] at h
    cases h
  | some v =>
    cases v with
    | mk pf sf =>
    have h2 : okR p x t r = Nat.beq pf p.length := by
      show (match stkO p r 0 (inpR x r) t with
        | some (pf, _) => Nat.beq pf p.length
        | none => false) = _
      rw [ho]
    rw [h2] at h
    have q := stkO_some p r t 0 (inpR x r) pf sf ho
    exact And.intro q.1 (q.2.1.symm.trans (beq_eq pf p.length h))

theorem okR_of (p : List Ins) (x : List Bool) (t : List (Option Bool)) (r : Nat) (h1 : stk p r 0 (inpR x r) t = true)
    (h2 : replay p 0 t = p.length) : okR p x t r = true := by
  show (match stkO p r 0 (inpR x r) t with
    | some (pf, _) => Nat.beq pf p.length
    | none => false) = true
  rw [stkO_stk p r t 0 (inpR x r) h1, h2]
  exact beq_refl' _

theorem ok_all (p : List Ins) (x : List Bool) (t : List (Option Bool)) : forall (R r : Nat),
    allOk p x t r R = true -> forall j, j < R -> okR p x t (r + j) = true
  | 0, _, _, j, hj => absurd hj (Nat.not_lt_zero j)
  | R + 1, r, h, j, hj => by
    cases ho : okR p x t r with
    | false =>
      have h2 : allOk p x t r (R + 1) = false := by
        show (okR p x t r && allOk p x t (r + 1) R) = false
        rw [ho]
        rfl
      rw [h2] at h
      cases h
    | true =>
      have h2 : allOk p x t (r + 1) R = true := by
        have e : allOk p x t r (R + 1) = allOk p x t (r + 1) R := by
          show (okR p x t r && allOk p x t (r + 1) R) = _
          rw [ho]
          rfl
        rw [<- e]
        exact h
      cases j with
      | zero => exact ho
      | succ j =>
        have q := ok_all p x t R (r + 1) h2 j (Nat.lt_of_succ_lt_succ hj)
        have e : r + 1 + j = r + (j + 1) := by rw [Nat.add_assoc, Nat.add_comm 1 j]
        rw [e] at q
        exact q

theorem all_ok (p : List Ins) (x : List Bool) (t : List (Option Bool)) : forall (R r : Nat),
    (forall j, j < R -> okR p x t (r + j) = true) -> allOk p x t r R = true
  | 0, _, _ => rfl
  | R + 1, r, h => by
    show (okR p x t r && allOk p x t (r + 1) R) = true
    have h0 : okR p x t r = true := h 0 (Nat.zero_lt_succ R)
    rw [h0]
    exact all_ok p x t R (r + 1) (fun j hj => by
      have e : r + 1 + j = r + (j + 1) := by rw [Nat.add_assoc, Nat.add_comm 1 j]
      rw [e]
      exact h (j + 1) (Nat.succ_lt_succ hj))

theorem all_rec (p : List Ins) (x : List Bool) (t : List (Option Bool)) (R : Nat) (hR : regB p <= R) (h1 : 1 <= R)
    (h : allOk p x t 0 R = true) : RecOk p x t := by
  have q := ok_all p x t R 0 h
  refine And.intro ?_ ?_
  · intro r hr
    have a := q r (Nat.lt_of_lt_of_le hr hR)
    rw [Nat.zero_add] at a
    exact (okR_true p x t r a).1
  · exact (okR_true p x t 0 (q 0 h1)).2

theorem rec_all (p : List Ins) (x : List Bool) (t : List (Option Bool)) (R : Nat) (h : RecOk p x t) :
    allOk p x t 0 R = true := by
  apply all_ok p x t R 0
  intro j _
  rw [Nat.zero_add]
  cases Nat.lt_or_ge j (regB p) with
  | inl hl => exact okR_of p x t j (h.1 j hl) h.2
  | inr hg => exact okR_of p x t j (stk_free p j hg t 0 (inpR x j)).1 h.2

end Found.Pnp2366
#print axioms Found.Pnp2366.stkO_stk
#print axioms Found.Pnp2366.okR_true
#print axioms Found.Pnp2366.okR_of
#print axioms Found.Pnp2366.ok_all
#print axioms Found.Pnp2366.all_ok
#print axioms Found.Pnp2366.all_rec
#print axioms Found.Pnp2366.rec_all

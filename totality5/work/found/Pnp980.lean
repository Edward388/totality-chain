/-
  T330 piece 980. found/Pnp980 -- Boolean facts on the inner condition of Kannan's language (route
  (a)-3, toward KanS in SigK 3: the witness d matters only when q is a table of the right length
  below p, and then it has length at most L; a probe d' longer than L acts like the empty probe;
  these let the quantifiers of the third level range over strings of polynomial length).

  Pre3 m p q: q has length 2^m and index below p. q3B_free: when Pre3 fails, Q3B does not depend
  on d. q3B_dlen: Q3B true and Pre3 give |d| <= L. q3B_long: a probe d' longer than L gives the
  same value as the empty probe.
    * Pre3; q3B_free, q3B_dlen, pow2_pos, q3B_long.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp920

namespace Found.Pnp980

open Found.Pnp9 (pow2)
open Found.Pnp17 (eqL)
open Found.Pnp760 (tabD)
open Found.Pnp775 (idxB)
open Found.Pnp920 (imp Q3B)

def Pre3 (m : Nat) (p q : List Bool) : Bool := Nat.beq q.length (pow2 m) && Nat.blt (idxB q) (idxB p)

theorem q3B_free (m L : Nat) (p q d' d d0 : List Bool) (hp : Pre3 m p q = false) :
    Q3B m L p q d' d = Q3B m L p q d' d0 := by
  show (Nat.beq p.length (pow2 m) && (imp (Nat.ble d'.length L) (!(eqL (tabD (fun _ => m) [] d') p)) &&
      imp (Nat.beq q.length (pow2 m)) (imp (Nat.blt (idxB q) (idxB p)) (Nat.ble d.length L && eqL (tabD (fun _ => m) [] d) q)))) =
    (Nat.beq p.length (pow2 m) && (imp (Nat.ble d'.length L) (!(eqL (tabD (fun _ => m) [] d') p)) &&
      imp (Nat.beq q.length (pow2 m)) (imp (Nat.blt (idxB q) (idxB p)) (Nat.ble d0.length L && eqL (tabD (fun _ => m) [] d0) q))))
  have hp' : (Nat.beq q.length (pow2 m) && Nat.blt (idxB q) (idxB p)) = false := hp
  cases e1 : Nat.beq q.length (pow2 m) with
  | false => rfl
  | true =>
    rw [e1] at hp'
    have e2 : Nat.blt (idxB q) (idxB p) = false := hp'
    rw [e2]; rfl

theorem q3B_dlen (m L : Nat) (p q d' d : List Bool) (h : Q3B m L p q d' d = true) (hp : Pre3 m p q = true) :
    d.length <= L := by
  have h' : (Nat.beq p.length (pow2 m) && (imp (Nat.ble d'.length L) (!(eqL (tabD (fun _ => m) [] d') p)) &&
      imp (Nat.beq q.length (pow2 m)) (imp (Nat.blt (idxB q) (idxB p)) (Nat.ble d.length L && eqL (tabD (fun _ => m) [] d) q)))) = true := h
  have hp' : (Nat.beq q.length (pow2 m) && Nat.blt (idxB q) (idxB p)) = true := hp
  cases e1 : Nat.beq q.length (pow2 m) with
  | false => rw [e1] at hp'; exact Bool.noConfusion hp'
  | true =>
    rw [e1] at hp'
    have e2 : Nat.blt (idxB q) (idxB p) = true := hp'
    rw [e1, e2] at h'
    cases e3 : Nat.ble d.length L with
    | true => exact Nat.le_of_ble_eq_true e3
    | false =>
      rw [e3] at h'
      have z : forall a b : Bool, (a && (b && imp true (imp true (false && eqL (tabD (fun _ => m) [] d) q)))) = false :=
        fun a b => by cases a <;> cases b <;> rfl
      rw [z] at h'
      exact Bool.noConfusion h'

theorem pow2_pos : forall m : Nat, 0 < pow2 m
  | 0 => Nat.zero_lt_one
  | m + 1 => Nat.lt_of_lt_of_le (pow2_pos m) (Nat.le_add_right _ _)

theorem q3B_long (m L : Nat) (p q d' d : List Bool) (hd : L < d'.length) :
    Q3B m L p q d' d = Q3B m L p q [] d := by
  show (Nat.beq p.length (pow2 m) && (imp (Nat.ble d'.length L) (!(eqL (tabD (fun _ => m) [] d') p)) && _)) =
    (Nat.beq p.length (pow2 m) && (imp (Nat.ble 0 L) (!(eqL (tabD (fun _ => m) [] []) p)) && _))
  have hb : Nat.ble d'.length L = false := by
    cases e : Nat.ble d'.length L with
    | false => rfl
    | true => exact absurd (Nat.le_of_ble_eq_true e) (Nat.not_le_of_lt hd)
  rw [hb]
  cases e1 : Nat.beq p.length (pow2 m) with
  | false => rfl
  | true =>
    have hl : p.length = pow2 m := Nat.eq_of_beq_eq_true e1
    cases p with
    | nil =>
      have h0 : 0 = pow2 m := hl
      exact absurd (h0 ▸ pow2_pos m) (Nat.lt_irrefl 0)
    | cons a p' => rfl

end Found.Pnp980

#print axioms Found.Pnp980.q3B_free
#print axioms Found.Pnp980.q3B_dlen
#print axioms Found.Pnp980.pow2_pos
#print axioms Found.Pnp980.q3B_long

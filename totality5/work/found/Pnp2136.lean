/-
  T330 piece 2136. found/Pnp2136 -- testing two registers for equal values (route (a)-2, concrete checker
  H10 step (v), part (E6) F5). The cone test compares numbers for equality several times (x = j, a claim
  cell against x, x + 1 against v). EqCpAt compares A with B both ways (LtCpAt twice, Pnp2123): the
  first smaller or the second smaller goes to Nn, otherwise to Y. eq_id: the run ends at
  tB (Nat.beq (binV (x A)) (binV (x B))) Y Nn and leaves every register as it was, within
  18 (|a| + |b|) + 12 steps. beq_comm and beq_succ are the Bool facts used with it.

  beq_comm, beq_succ, EqCpAt, eq_id.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2133

namespace Found.Pnp2136

set_option autoImplicit false

open Found.Pnp774 (IIns binV)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp1289 (hcd')
open Found.Pnp2098 (ltB)
open Found.Pnp2123 (tB LtCpAt)
open Found.Pnp2125 (lt_id)
open Found.Pnp2133 (ne_of_ltB ne_of_ltB' eq_of_ltB)

theorem beq_comm (a b : Nat) : Nat.beq a b = Nat.beq b a := by
  cases c : Nat.beq a b with
  | true => rw [Nat.eq_of_beq_eq_true c, Found.Pnp2106.beq_self]
  | false =>
    cases d : Nat.beq b a with
    | false => rfl
    | true => rw [Nat.eq_of_beq_eq_true d, Found.Pnp2106.beq_self] at c; cases c

theorem beq_succ (a b : Nat) : Nat.beq (a + 1) (b + 1) = Nat.beq a b := rfl

structure EqCpAt (q : List IIns) (o A B T1 T2 t m Y Nn : Nat) : Prop where
  c1 : LtCpAt q o A B T1 T2 t Nn m
  c2 : LtCpAt q m B A T1 T2 t Nn Y

theorem eq_id (xs : List (List Bool)) (q : List IIns) (o A B T1 T2 t m Y Nn : Nat) (he : EqCpAt q o A B T1 T2 t m Y Nn)
    (hAB : Nat.beq A B = false) (hA1 : Nat.beq A T1 = false) (hA2 : Nat.beq A T2 = false) (hAt : Nat.beq A t = false)
    (hB1 : Nat.beq B T1 = false) (hB2 : Nat.beq B T2 = false) (hBt : Nat.beq B t = false)
    (h12 : Nat.beq T1 T2 = false) (h1t : Nat.beq T1 t = false) (h2t : Nat.beq T2 t = false)
    (x : Nat -> List Bool) (h1 : x T1 = []) (h2 : x T2 = []) (ht : x t = []) :
    Exists fun N => Exists fun y => N <= 18 * ((x A).length + (x B).length) + 12 /\
      IRuns xs q N o x (tB (Nat.beq (binV (x A)) (binV (x B))) Y Nn) y /\ forall i, y i = x i := by
  obtain ⟨N1, y1, b1, R1, e1⟩ := lt_id xs q o A B T1 T2 t Nn m he.c1 hAB hA1 hA2 hAt hB1 hB2 hBt h12 h1t h2t x h1 h2 ht
  have bnd : forall N2, N2 <= 9 * ((x B).length + (x A).length) + 6 -> N1 + N2 <= 18 * ((x A).length + (x B).length) + 12 := by
    intro N2 h
    rw [Nat.add_comm (x B).length] at h
    have e : 18 * ((x A).length + (x B).length) + 12 = 9 * ((x A).length + (x B).length) + 6 +
        (9 * ((x A).length + (x B).length) + 6) := by lib_nat
    rw [e]
    exact Nat.add_le_add b1 h
  cases c1 : ltB (binV (x A)) (binV (x B)) with
  | true =>
    rw [c1] at R1
    rw [ne_of_ltB c1]
    exact ⟨N1, y1, Nat.le_trans b1 (by
      have e : 18 * ((x A).length + (x B).length) + 12 = 9 * ((x A).length + (x B).length) + 6 +
          (9 * ((x A).length + (x B).length) + 6) := by lib_nat
      rw [e]; exact Nat.le_add_right _ _), R1, e1⟩
  | false =>
    rw [c1] at R1
    obtain ⟨N2, y2, b2, R2, e2⟩ := lt_id xs q m B A T1 T2 t Nn Y he.c2 (hcd' _ _ hAB) hB1 hB2 hBt hA1 hA2 hAt h12 h1t h2t y1
      (by rw [e1]; exact h1) (by rw [e1]; exact h2) (by rw [e1]; exact ht)
    rw [e1 A, e1 B] at b2 R2
    have R := iruns_seq xs q N1 N2 _ _ _ _ _ _ R1 R2
    refine ⟨N1 + N2, y2, bnd N2 b2, ?_, fun i => by rw [e2 i, e1 i]⟩
    cases c2 : ltB (binV (x B)) (binV (x A)) with
    | true =>
      rw [c2] at R
      rw [ne_of_ltB' c2]
      exact R
    | false =>
      rw [c2] at R
      rw [eq_of_ltB c1 c2]
      exact R

end Found.Pnp2136

#print axioms Found.Pnp2136.beq_comm
#print axioms Found.Pnp2136.beq_succ
#print axioms Found.Pnp2136.eq_id

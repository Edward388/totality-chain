/-
  T330 piece 1965. found/Pnp1965 -- two small parts of the checker head (route (a)-2, concrete checker H10-m):
  the J scan state JI (Pnp1449) depends only on the registers Jv, Jn and the area R2 (jst_congr, ji_congr), so
  later head parts that keep them keep JI; and the count fix CntL: after the J prelude (Pnp1452) the register Jn
  holds the count less one when the flag Jv stands, so CntL pops Jv and, when it stood, raises it again and
  pushes one more bit to the count copy nJs (cntfix_nil, cntfix_one).

  jst_congr, ji_congr, CntL, CntL_len, cntfix_nil, cntfix_one.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1964
import found.Pnp1961

namespace Found.Pnp1965

set_option autoImplicit false

open Found.Pnp20 (upd upd_same upd_other)
open Found.Pnp774 (IIns inthI)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp1921 (CodeAt)
open Found.Pnp1447 (JSt)
open Found.Pnp1449 (JI)

theorem jst_congr (xs : List (List Bool)) (k R2 W Jv Jn : Nat) (x y : Nat -> List Bool) (P idx rem : Nat)
    (h : JSt xs k R2 W Jv Jn x P idx rem) (eJv : y Jv = x Jv) (eJn : y Jn = x Jn)
    (eR : forall c, c < 92 -> y (R2 + c) = x (R2 + c)) : JSt xs k R2 W Jv Jn y P idx rem :=
  { v := eJv.trans h.v
    c := (eR 23 (Nat.le_of_ble_eq_true rfl)).trans h.c
    n := eJn.trans h.n
    g0 := (eR 13 (Nat.le_of_ble_eq_true rfl)).trans h.g0
    g1 := (eR 14 (Nat.le_of_ble_eq_true rfl)).trans h.g1
    g2 := (eR 15 (Nat.le_of_ble_eq_true rfl)).trans h.g2
    g3 := by rw [eR 16 (Nat.le_of_ble_eq_true rfl)]; exact h.g3
    g4 := (eR 17 (Nat.le_of_ble_eq_true rfl)).trans h.g4
    z19 := (eR 19 (Nat.le_of_ble_eq_true rfl)).trans h.z19
    z20 := (eR 20 (Nat.le_of_ble_eq_true rfl)).trans h.z20
    z21 := (eR 21 (Nat.le_of_ble_eq_true rfl)).trans h.z21 }

theorem ji_congr (xs : List (List Bool)) (k R2 W Jv Jn : Nat) (x y : Nat -> List Bool) (P nJ b : Nat)
    (h : JI xs k R2 W Jv Jn x P nJ b) (eJv : y Jv = x Jv) (eJn : y Jn = x Jn)
    (eR : forall c, c < 92 -> y (R2 + c) = x (R2 + c)) : JI xs k R2 W Jv Jn y P nJ b :=
  match h with
  | Or.inl ⟨idx, rem, hs, he, hb⟩ => Or.inl ⟨idx, rem, jst_congr xs k R2 W Jv Jn x y P idx rem hs eJv eJn eR, he, hb⟩
  | Or.inr ⟨hv, hb⟩ => Or.inr ⟨eJv.trans hv, hb⟩

/-- Pop the flag Jv; when it stood, raise it again and push one more bit to nJs. -/
def CntL (o Jv nJs : Nat) : List IIns :=
  [.base (.pop Jv (o + 3) (o + 1) (o + 1)), .base (.push Jv true), .base (.push nJs true)]

theorem CntL_len (o Jv nJs : Nat) : (CntL o Jv nJs).length = 3 := rfl

theorem cntfix_nil (xs : List (List Bool)) (q : List IIns) (o Jv nJs : Nat) (h : CodeAt q o (CntL o Jv nJs))
    (x : Nat -> List Bool) (hv : x Jv = []) : IRuns xs q 1 o x (o + 3) x :=
  Found.Pnp801.irun1_pop_nil xs q o Jv (o + 3) (o + 1) (o + 1) ((Found.Pnp1929.code_cons q o _ _ h).1) x hv

theorem cntfix_one (xs : List (List Bool)) (q : List IIns) (o Jv nJs : Nat) (h : CodeAt q o (CntL o Jv nJs))
    (hvn : Nat.beq nJs Jv = false) (x : Nat -> List Bool) (hv : x Jv = true :: []) :
    IRuns xs q 3 o x (o + 3) (upd x nJs (true :: x nJs)) := by
  have c0 := Found.Pnp1929.code_cons q o _ _ h
  have c1 := Found.Pnp1929.code_cons q (o + 1) _ _ c0.2
  have c2 := Found.Pnp1929.code_cons q (o + 1 + 1) _ _ c1.2
  have r0 := Found.Pnp801.irun1_pop_cons xs q o Jv (o + 3) (o + 1) (o + 1) c0.1 x true [] hv
  have r1 := Found.Pnp801.irun1_push xs q (o + 1) Jv true c1.1 (upd x Jv [])
  have r2 := Found.Pnp801.irun1_push xs q (o + 1 + 1) nJs true c2.1
    (upd (upd x Jv []) Jv (true :: (upd x Jv []) Jv))
  have r01 := iruns_seq xs q 1 1 o (o + 1) (o + 1 + 1) _ _ _ r0 r1
  have r012 := iruns_seq xs q 2 1 o (o + 1 + 1) (o + 1 + 1 + 1) _ _ _ r01 r2
  refine Found.Pnp1961.iruns_congr xs q 3 o (o + 3) x _ _ r012 (fun i => ?_)
  have eN : (upd (upd x Jv []) Jv (true :: (upd x Jv []) Jv)) nJs = x nJs := by
    rw [upd_other _ Jv nJs _ hvn, upd_other _ Jv nJs _ hvn]
  rw [eN]
  cases hb : Nat.beq i nJs with
  | true =>
    have e := Nat.eq_of_beq_eq_true hb
    rw [e, upd_same, upd_same]
  | false =>
    rw [upd_other _ nJs i _ hb, upd_other _ nJs i _ hb]
    cases hc : Nat.beq i Jv with
    | true =>
      have e := Nat.eq_of_beq_eq_true hc
      rw [e, upd_same, upd_same, hv]
    | false => rw [upd_other _ Jv i _ hc, upd_other _ Jv i _ hc]

end Found.Pnp1965

#print axioms Found.Pnp1965.jst_congr
#print axioms Found.Pnp1965.ji_congr
#print axioms Found.Pnp1965.CntL
#print axioms Found.Pnp1965.CntL_len
#print axioms Found.Pnp1965.cntfix_nil
#print axioms Found.Pnp1965.cntfix_one

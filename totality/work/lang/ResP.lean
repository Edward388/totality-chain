/-
  lang/ResP — T51 / G4 (b2), tool for (E1b-Tp), odd p: **a computable remainder on ℤ and its uniqueness**.
    rs e z, qt e z   remainder and quotient of z by e + 1 (ColCert10.dm on the absolute value)
    rs_le, rs_spec   rs e z ≤ e and z = rs e z + (e + 1) · qt e z
    rem_unique       r, r' ≤ e and r = r' + (e + 1) d ⇒ r = r'
    rs_eq            z = r + (e + 1) q with r ≤ e ⇒ rs e z = r
    rs_shift         rs e (a + (e + 1) b) = rs e a
  so a divisibility condition (e + 1) | L(x) becomes the computable test rs e (L x) = 0, depending only on the
  remainders of the coordinates (the mod-p analogue of the parity tool All27w.sg).
  Lean 4 core only, proofs by hand (lib_int, lib_nat), no axioms.
-/
import lang.ColCert10
import lib.IntRing

namespace ResP

open ColCert10 (dm dm_spec)

def rs (e : Nat) : Int → Nat
  | Int.ofNat n => (dm e n).2.1
  | Int.negSucc n => (dm e n).2.2

def qt (e : Nat) : Int → Int
  | Int.ofNat n => ((dm e n).1 : Int)
  | Int.negSucc n => -(((dm e n).1 : Int) + 1)

theorem rs_le (e : Nat) (z : Int) : rs e z ≤ e := by
  cases z with
  | ofNat n => exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq (dm_spec e n).2)
  | negSucc n => exact Nat.le_trans (Nat.le_add_left _ _) (Nat.le_of_eq (dm_spec e n).2)

theorem rs_spec (e : Nat) (z : Int) : z = (rs e z : Int) + ((e + 1 : Nat) : Int) * qt e z := by
  cases z with
  | ofNat n =>
    have h := dm_spec e n
    have c : (((dm e n).2.1 + (e + 1) * (dm e n).1 : Nat) : Int)
        = ((dm e n).2.1 : Int) + ((e + 1 : Nat) : Int) * ((dm e n).1 : Int) := rfl
    exact (congrArg Int.ofNat h.1).trans c
  | negSucc n =>
    have h := dm_spec e n
    show Int.negSucc n = ((dm e n).2.2 : Int) + ((e + 1 : Nat) : Int) * -(((dm e n).1 : Int) + 1)
    generalize (dm e n).1 = q at h ⊢
    generalize (dm e n).2.1 = r at h ⊢
    generalize (dm e n).2.2 = s at h ⊢
    have e1 : Int.negSucc n = -((n : Int) + 1) := rfl
    rw [e1, h.1, ← h.2]
    have c1 : ((r + (r + s + 1) * q : Nat) : Int) = (r : Int) + ((r : Int) + (s : Int) + 1) * (q : Int) := rfl
    have c2 : ((r + s + 1 : Nat) : Int) = (r : Int) + (s : Int) + 1 := rfl
    rw [c1, c2]
    lib_int

theorem big (e r r' k : Nat) (hr : r ≤ e) (h : r = r' + (e + 1) * (k + 1)) : False := by
  have a : e + 1 ≤ (e + 1) * (k + 1) := Nat.le_add_left (e + 1) ((e + 1) * k)
  have b : e + 1 ≤ r := by rw [h]; exact Nat.le_trans a (Nat.le_add_left _ _)
  exact Nat.not_succ_le_self e (Nat.le_trans b hr)

/-- **uniqueness of the remainder.** -/
theorem rem_unique (e r r' : Nat) (hr : r ≤ e) (hr' : r' ≤ e) (d : Int)
    (h : (r : Int) = (r' : Int) + ((e + 1 : Nat) : Int) * d) : r = r' := by
  cases d with
  | ofNat k =>
    cases k with
    | zero => exact Int.ofNat.inj h
    | succ k => exact (big e r r' k hr (Int.ofNat.inj h)).elim
  | negSucc k =>
    have h' : (r' : Int) = (r : Int) + ((e + 1 : Nat) : Int) * ((k + 1 : Nat) : Int) := by
      rw [h, show Int.negSucc k = -(((k + 1 : Nat) : Int)) from rfl]
      lib_int
    exact (big e r' r k hr' (Int.ofNat.inj h')).elim

theorem rs_eq (e : Nat) (z : Int) (r : Nat) (hr : r ≤ e) (q : Int) (h : z = (r : Int) + ((e + 1 : Nat) : Int) * q) :
    rs e z = r := by
  have s := rs_spec e z
  refine rem_unique e (rs e z) r (rs_le e z) hr (q - qt e z) ?_
  have t : (r : Int) + ((e + 1 : Nat) : Int) * q = (rs e z : Int) + ((e + 1 : Nat) : Int) * qt e z := h.symm.trans s
  calc (rs e z : Int) = ((rs e z : Int) + ((e + 1 : Nat) : Int) * qt e z) - ((e + 1 : Nat) : Int) * qt e z := by lib_int
    _ = ((r : Int) + ((e + 1 : Nat) : Int) * q) - ((e + 1 : Nat) : Int) * qt e z := by rw [t]
    _ = (r : Int) + ((e + 1 : Nat) : Int) * (q - qt e z) := by lib_int

/-- **the remainder is invariant under shifts by multiples of e + 1.** -/
theorem rs_shift (e : Nat) (a b : Int) : rs e (a + ((e + 1 : Nat) : Int) * b) = rs e a :=
  rs_eq e _ (rs e a) (rs_le e a) (qt e a + b)
    ((congrArg (fun t => t + ((e + 1 : Nat) : Int) * b) (rs_spec e a)).trans (by
      show (rs e a : Int) + ((e + 1 : Nat) : Int) * qt e a + ((e + 1 : Nat) : Int) * b = _
      lib_int))

end ResP

#print axioms ResP.rs
#print axioms ResP.qt
#print axioms ResP.rs_le
#print axioms ResP.rs_spec
#print axioms ResP.big
#print axioms ResP.rem_unique
#print axioms ResP.rs_eq
#print axioms ResP.rs_shift

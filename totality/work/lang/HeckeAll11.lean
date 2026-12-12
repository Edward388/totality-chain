/-
  lang/HeckeAll11 — T51 / G4 (b2), (E1b) complete: **a(k) = [q^k] η(z)²η(11z)² is a T_p-eigen sequence at every
  prime p** (weight w(p) = p for p ≠ 11, w(11) = 0), in the form taken by lang/HeckeEigSeq.eigen_uniq:
    h1   a(p (m + 1)) = a(p) a(m + 1)                for p ∤ m + 1,
    h2   a(p (p n)) = a(p) a(p n) − w(p) a(n)        for every n.
  p = 2: lang/Iso11T2z (t2_odd, t2_even, a(2) = −2); p = 11: lang/Iso11U11z.t11 (a(11 n) = a(n));
  odd p ≠ 11: lang/HeckeOdd11.hecke_odd.
  Lean 4 core only, proofs by hand (lib_int, lib_nat), no axioms.
-/
import lang.HeckeOdd11
import lang.Iso11U11z
import lang.Dich11Grid
import lib.IntRing
import lib.Semi

namespace HeckeAll11

open FTAChain ZMod QRChain
open FiniteRecChain (ite_pos' ite_neg')
open Iso11T2z (a)

/-- the weight character: w(p) = p, except w(11) = 0. -/
def w (p : Nat) : Int := if p = 11 then 0 else (p : Int)

theorem a2 : a 2 = -2 := by
  have h : a 2 = -2 * a 1 := Iso11T2z.t2_odd 0
  rw [h, InertHecke11.a_one]
  first | rfl | skip

theorem a11 : a 11 = 1 := by
  have h : a 11 = a 1 := Iso11U11z.t11 1
  rw [h, InertHecke11.a_one]

theorem w2 : w 2 = 2 := ite_neg' _ _ (fun e => Dich11.ne_lit e rfl)

theorem w11 : w 11 = 0 := ite_pos' _ _ rfl

theorem ne11 (m : Nat) (h11 : md 10 (2 * m + 1 + 1 + 1) ≠ 0) : 2 * m + 1 + 1 + 1 ≠ 11 := fun e =>
  h11 (by rw [e]; rfl)

theorem wp (m : Nat) (h11 : md 10 (2 * m + 1 + 1 + 1) ≠ 0) :
    w (2 * m + 1 + 1 + 1) = ((2 * m + 1 + 1 + 1 : Nat) : Int) :=
  ite_neg' _ _ (ne11 m h11)

/-- every prime l + 2 is 2, 11, or 2m + 3 with 11 ∤ 2m + 3. -/
theorem cases_p (l : Nat) (hpr : ∀ e, Dv e (l + 2) → e = 1 ∨ e = l + 2) :
    l = 0 ∨ l + 2 = 11 ∨ ∃ m, l + 2 = 2 * m + 1 + 1 + 1 ∧ md 10 (2 * m + 1 + 1 + 1) ≠ 0 := by
  cases hp : par l with
  | false =>
    obtain ⟨r, hr⟩ := (par_split l).1 hp
    rcases hpr 2 ⟨r + 1, by rw [hr]; lib_nat⟩ with e | e
    · exact Nat.noConfusion (Nat.succ.inj e)
    · exact Or.inl (Nat.succ.inj (Nat.succ.inj e)).symm
  | true =>
    obtain ⟨r, hr⟩ := (par_split l).2 hp
    have e2 : l + 2 = 2 * r + 1 + 1 + 1 := by rw [hr]; lib_nat
    by_cases h11 : md 10 (l + 2) = 0
    · rcases hpr _ (md_zero_dv 10 (l + 2) h11) with e | e
      · exact Nat.noConfusion (Nat.succ.inj e)
      · exact Or.inr (Or.inl e.symm)
    · refine Or.inr (Or.inr ⟨r, e2, ?_⟩)
      rw [← e2]
      exact h11

/-- (h1) at every prime. -/
theorem h1 (l n : Nat) (hpr : ∀ e, Dv e (l + 2) → e = 1 ∨ e = l + 2) (hd : Dv (l + 2) (n + 1) → False) :
    a ((l + 2) * (n + 1)) = a (l + 2) * a (n + 1) := by
  rcases cases_p l hpr with h0 | h11 | ⟨m, hp, h11⟩
  · rw [h0] at hd ⊢
    show a (2 * (n + 1)) = a 2 * a (n + 1)
    cases hq : par (n + 1) with
    | false =>
      obtain ⟨k, hk⟩ := (par_split (n + 1)).1 hq
      exact (hd ⟨k, by rw [hk]; lib_nat⟩).elim
    | true =>
      obtain ⟨k, hk⟩ := (par_split (n + 1)).2 hq
      have e : n + 1 = 2 * k + 1 := by rw [hk]; lib_nat
      rw [e, Iso11T2z.t2_odd, a2]
  · rw [h11, Iso11U11z.t11, a11]
    generalize a (n + 1) = t
    lib_int
  · rw [hp] at hpr hd ⊢
    exact (HeckeOdd11.hecke_odd m hpr h11).2 (n + 1)
      (fun K e => hd (Dich11Grid.dv_of_int (n + 1) (2 * m + 1 + 1) K e))

/-- (h2) at every prime. -/
theorem h2 (l n : Nat) (hpr : ∀ e, Dv e (l + 2) → e = 1 ∨ e = l + 2) :
    a ((l + 2) * ((l + 2) * n)) = a (l + 2) * a ((l + 2) * n) - w (l + 2) * a n := by
  rcases cases_p l hpr with h0 | h11 | ⟨m, hp, h11⟩
  · rw [h0]
    show a (2 * (2 * n)) = a 2 * a (2 * n) - w 2 * a n
    have t := Iso11T2z.t2_even n
    rw [a2, w2]
    generalize a (2 * (2 * n)) = x at t ⊢
    generalize a (2 * n) = y at t ⊢
    generalize a n = z at t ⊢
    calc x = (x + 2 * z) - 2 * z := by lib_int
      _ = -2 * y - 2 * z := by rw [t]
  · rw [h11, Iso11U11z.t11, Iso11U11z.t11, a11, w11]
    generalize a n = t
    lib_int
  · rw [hp] at hpr ⊢
    have t := (HeckeOdd11.hecke_odd m hpr h11).1 n
    rw [wp m h11]
    generalize a ((2 * m + 1 + 1 + 1) * ((2 * m + 1 + 1 + 1) * n)) = x at t ⊢
    generalize a (2 * m + 1 + 1 + 1) * a ((2 * m + 1 + 1 + 1) * n) = y at t ⊢
    generalize ((2 * m + 1 + 1 + 1 : Nat) : Int) * a n = z at t ⊢
    calc x = (x + z) - z := by lib_int
      _ = y - z := by rw [t]

end HeckeAll11

#print axioms HeckeAll11.w
#print axioms HeckeAll11.a2
#print axioms HeckeAll11.a11
#print axioms HeckeAll11.w2
#print axioms HeckeAll11.w11
#print axioms HeckeAll11.ne11
#print axioms HeckeAll11.wp
#print axioms HeckeAll11.cases_p
#print axioms HeckeAll11.h1
#print axioms HeckeAll11.h2

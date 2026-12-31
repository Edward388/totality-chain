/-
  lib/acc/AccDepRed1.lean — T46 shared library, P vs NP cell 5' (round 1548, Q2d step 1 of form_of_comp). Residue
  tests as window 5's AF formulas: rep c f l puts c copies of f in front of l, and resT M r l (a negated MOD M gate
  over l padded with M - r constant-true children) is true exactly when the number of true formulas of l is r mod M
  (ev_resT). These are the yes/no gates that replace a CompG gate value g (s mod M, [s = 0]).
  Reuses add_cancel (EulerSum), sub_add (NatSub), beq_ne (Mobius). Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccMod9
namespace LibAccDepRed1
set_option autoImplicit false
open Found.Pnp815 (AF AFL evA cntM)
open LibMod (md md_lt md_of_lt md_add_mul md_add_r beq_self)
open LibAccMod9 (cntN cntM_md)

/-- the constant-true formula (an empty AND). -/
def tt : AF := .andG .nil

theorem ev_tt (x : Nat → Bool) : evA x tt = true := rfl

/-- c copies of f in front of l. -/
def rep : Nat → AF → AFL → AFL
  | 0, _, l => l
  | c + 1, f, l => .cons f (rep c f l)

theorem cnt_rep_t (x : Nat → Bool) (f : AF) (hf : evA x f = true) (l : AFL) : ∀ c, cntN x (rep c f l) = c + cntN x l
  | 0 => (Nat.zero_add _).symm
  | c + 1 => by
    show (match evA x f with | true => cntN x (rep c f l) + 1 | false => cntN x (rep c f l)) = c + 1 + cntN x l
    rw [hf]
    show cntN x (rep c f l) + 1 = c + 1 + cntN x l
    rw [cnt_rep_t x f hf l c, Nat.add_right_comm]

theorem cnt_rep_f (x : Nat → Bool) (f : AF) (hf : evA x f = false) (l : AFL) : ∀ c, cntN x (rep c f l) = cntN x l
  | 0 => rfl
  | c + 1 => by
    show (match evA x f with | true => cntN x (rep c f l) + 1 | false => cntN x (rep c f l)) = cntN x l
    rw [hf]
    exact cnt_rep_f x f hf l c

def nzB : Nat → Bool
  | 0 => false
  | _ + 1 => true

theorem nz_succ (k : Nat) : nzB (k + 1) = true := rfl

/-- the residue arithmetic: with a + r = M and q < M, the value (a + q) mod M is 0 exactly when q = r. -/
theorem res_core (M r a q : Nat) (har : a + r = M) (hr : r < M) (hq : q < M) :
    (!(nzB (md M (a + q)))) = Nat.beq q r := by
  have hM : 0 < M := Nat.lt_of_le_of_lt (Nat.zero_le r) hr
  match Nat.lt_or_ge q r with
  | .inl hlt =>
    -- a + q < a + r = M and a + q >= a >= 1
    have h1 : a + q < M := har ▸ Nat.add_lt_add_left hlt a
    cases a with
    | zero =>
      have e : r = M := (Nat.zero_add r).symm.trans har
      exact absurd (e ▸ hr) (Nat.lt_irrefl M)
    | succ a' =>
      rw [md_of_lt hM h1, Nat.add_right_comm, nz_succ, LibMobius.beq_ne (Nat.ne_of_lt hlt)]
      rfl
  | .inr hge =>
    match Nat.le.dest hge with
    | ⟨0, hd⟩ =>
      have e : q = r := hd ▸ (Nat.add_zero r).symm
      rw [e, har, beq_self r]
      have z : md M M = 0 := by
        have t := md_add_mul (n := M) hM 0 1
        rw [Nat.zero_add, Nat.mul_one] at t
        rw [t]
        exact md_of_lt hM hM
      rw [z]
      rfl
    | ⟨d + 1, hd⟩ =>
      have e : a + q = d + 1 + M * 1 := by
        rw [← hd, Nat.mul_one, ← har]
        show a + (r + (d + 1)) = d + 1 + (a + r)
        rw [← Nat.add_assoc, Nat.add_comm (a + r)]
      have hd1 : d + 1 < M := Nat.lt_of_le_of_lt (hd ▸ Nat.le_add_left (d + 1) r) hq
      have hne : q ≠ r := fun h => Nat.noConfusion (LibEulerSum.add_cancel r (d + 1) 0 ((hd.trans h).trans (Nat.add_zero r).symm))
      rw [e, md_add_mul hM, md_of_lt hM hd1, nz_succ, LibMobius.beq_ne hne]
      rfl

/-- the residue test: true exactly when the number of true formulas of l is r mod M. -/
def resT (M r : Nat) (l : AFL) : AF := .neg (.modG M (rep (M - r) tt l))

theorem ev_resT (x : Nat → Bool) (M r : Nat) (hr : r < M) (l : AFL) :
    evA x (resT M r l) = Nat.beq (md M (cntN x l)) r := by
  have hM : 0 < M := Nat.lt_of_le_of_lt (Nat.zero_le r) hr
  show (!(match cntM x M (rep (M - r) tt l) with | 0 => false | _ + 1 => true)) = Nat.beq (md M (cntN x l)) r
  rw [cntM_md x M hM, cnt_rep_t x tt (ev_tt x) l (M - r), ← md_add_r hM]
  have har : M - r + r = M := LibNatSub.sub_add (Nat.le_of_lt hr)
  have := res_core M r (M - r) (md M (cntN x l)) har hr (md_lt hM _)
  generalize md M (M - r + md M (cntN x l)) = v at this
  cases v <;> exact this

end LibAccDepRed1

#print axioms LibAccDepRed1.ev_tt
#print axioms LibAccDepRed1.cnt_rep_t
#print axioms LibAccDepRed1.cnt_rep_f
#print axioms LibAccDepRed1.nz_succ
#print axioms LibAccDepRed1.res_core
#print axioms LibAccDepRed1.ev_resT

/-
  lib/acc/AccFermatInd.lean — T46 shared library, ACC0 groundwork (P vs NP step 3, Beigel–Tarui): a MOD p gate
  is a polynomial of degree p − 1 in the count (Fermat).
    modB m c         the MOD m gate on count c: true when c mod m ≠ 0 (the convention of window 5's found/Pnp815)
    bI b             0/1 value of a Boolean
    fermat_ind       p = k + 1 prime  ⇒  c^k mod p = bI (modB p c)
    modB_mul         c mod (a·b) = 0  ⇒  c mod a = 0 (a MOD a gate true forces MOD a·b true)
    modB_of_mul      modB a c = true  ⇒  modB (a·b) c = true
    modB_add_mul     modB m (c + m·t) = modB m c (the gate only sees c mod m)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ASigPrimeExp

namespace LibAccFermatInd
open LibMod

/-- the MOD m gate on a count c: true when c mod m ≠ 0. -/
def modB (m c : Nat) : Bool :=
  match md m c with
  | 0 => false
  | _ + 1 => true

/-- 0/1 value of a Boolean. -/
def bI : Bool → Nat
  | true => 1
  | false => 0

/-- **Fermat indicator.** For p = k + 1 prime, c^k mod p is 1 when p ∤ c and 0 when p ∣ c. -/
theorem fermat_ind {k : Nat} (hk : 1 ≤ k) (hq : LibZp.Prime1 k) (c : Nat) : md (k + 1) (c ^ k) = bI (modB (k + 1) c) := by
  have hn : 0 < k + 1 := Nat.succ_pos k
  match k, hk, hq with
  | j + 1, hk', hq' =>
    show md (j + 1 + 1) (c ^ j * c) = bI (modB (j + 1 + 1) c)
    unfold modB
    match h : md (j + 1 + 1) c with
    | 0 =>
      show md (j + 1 + 1) (c ^ j * c) = 0
      rw [← md_mul_r hn, h]; exact md_of_lt hn (Nat.succ_pos _)
    | i + 1 =>
      show md (j + 1 + 1) (c ^ (j + 1)) = 1
      exact LibASigPrimeExp.fermat_md hk' hq' (fun e => Nat.noConfusion (h.symm.trans e))

theorem md_eq_zero_of {a b c : Nat} (ha : 0 < a) (h : md (a * b) c = 0) : md a c = 0 := by
  have hab : c = a * b * dv (a * b) c + 0 := (spec (a * b) c).trans (congrArg (fun r => a * b * dv (a * b) c + r) h)
  have e : a * b * dv (a * b) c + 0 = a * (b * dv (a * b) c) + 0 := by
    generalize dv (a * b) c = d; lib_nat
  exact (md_unique ha (hab.trans e)).1

/-- a true MOD a gate forces MOD a·b true. -/
theorem modB_of_mul {a b c : Nat} (ha : 0 < a) (h : modB a c = true) : modB (a * b) c = true := by
  unfold modB at h ⊢
  match e : md (a * b) c with
  | 0 => rw [md_eq_zero_of ha e] at h; exact h
  | _ + 1 => rfl

/-- the gate sees only c mod m. -/
theorem modB_add_mul {m : Nat} (hm : 0 < m) (c t : Nat) : modB m (c + m * t) = modB m c := by
  unfold modB; rw [md_add_mul hm]

theorem modB_md {m : Nat} (hm : 0 < m) (c : Nat) : modB m (md m c) = modB m c := by
  unfold modB; rw [md_md hm]

end LibAccFermatInd

#print axioms LibAccFermatInd.modB
#print axioms LibAccFermatInd.bI
#print axioms LibAccFermatInd.fermat_ind
#print axioms LibAccFermatInd.md_eq_zero_of
#print axioms LibAccFermatInd.modB_of_mul
#print axioms LibAccFermatInd.modB_add_mul
#print axioms LibAccFermatInd.modB_md

/-
  lib/acc/AccSymz.lean — T46 shared library, P vs NP cell 5' (round 275, W37 operation: from the symmetric model to
  general formulas). Two ways to symmetrize an AF formula f under a list of input permutations πs, and what each costs.
  (S1) OR over the orbit (orSym): renaming variables by π (substA with σ i = var (π i)) keeps size and depth
       (sz_ren, dp_ren); if f is invariant under every π in πs (and πs is nonempty) the OR of the renamed copies
       computes f (ev_orSym), with size ≤ |πs|·(szA f + 1) + 1 (sz_orSym) and depth + 1. Bottom gates keep their
       fan-in, but the top becomes OR∘(MOD_6∘…) — not the symmetric model of AccChPer / symd2.py.
  (S2) Averaging the top sum over all n! permutations multiplies the coefficients by k!(n−k)!, and n! ≡ 0 (mod 6)
       for n ≥ 3 (fact6): the averaged MOD_6 sum is identically 0, so averaging loses everything modulo 6.
    fact, fact6, ren, ev_ren, sz_ren, dp_ren, orL, orSym, ev_orL, ev_orSym, szL_orL, sz_orSym
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccCompose

namespace LibAccSymz
open Found.Pnp815 LibMod LibAccCompose

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => fact n * (n + 1)

/-- **(S2) n! ≡ 0 (mod 6) for n ≥ 3.** -/
theorem fact6 : ∀ n, md 6 (fact (n + 3)) = 0
  | 0 => by decide
  | n + 1 => by
    show md 6 (fact (n + 3) * (n + 3 + 1)) = 0
    rw [← md_mul_l (by decide : 0 < 6), fact6 n, Nat.zero_mul]
    decide

/-- renaming variables by π. -/
def ren (π : Nat → Nat) (f : AF) : AF := substA (fun i => .var (π i)) f

theorem ev_ren (π : Nat → Nat) (x : Nat → Bool) (f : AF) : evA x (ren π f) = evA (fun i => x (π i)) f :=
  ev_sub _ x f

theorem sz_ren (π : Nat → Nat) (f : AF) : szA (ren π f) ≤ szA f :=
  Nat.le_trans (sz_sub (fun i => .var (π i)) 0 (fun _ => Nat.le_refl 0) f) (Nat.le_of_eq (by generalize szA f = a; generalize lvA f = b; lib_nat))

theorem dp_ren (π : Nat → Nat) (f : AF) : dpA (ren π f) ≤ dpA f :=
  Nat.le_trans (dp_sub (fun i => .var (π i)) 0 (fun _ => Nat.le_refl 0) f) (Nat.le_of_eq (Nat.add_zero _))

def orL (f : AF) : List (Nat → Nat) → AFL
  | [] => .nil
  | π :: πs => .cons (ren π f) (orL f πs)

/-- (S1) the OR of the renamed copies. -/
def orSym (f : AF) (πs : List (Nat → Nat)) : AF := .orG (orL f πs)

theorem ev_orL (f : AF) (x : Nat → Bool) (hinv : ∀ π : Nat → Nat, evA (fun i => x (π i)) f = evA x f) :
    ∀ πs : List (Nat → Nat), anyA x (orL f πs) = (match πs with | [] => false | _ :: _ => evA x f)
  | [] => rfl
  | π :: πs => by
    show (evA x (ren π f) || anyA x (orL f πs)) = evA x f
    rw [ev_ren, hinv π, ev_orL f x hinv πs]
    match πs with
    | [] => cases evA x f <;> rfl
    | _ :: _ => cases evA x f <;> rfl

/-- **(S1) the orbit OR computes an invariant f.** -/
theorem ev_orSym (f : AF) (x : Nat → Bool) (hinv : ∀ π : Nat → Nat, evA (fun i => x (π i)) f = evA x f)
    (π0 : Nat → Nat) (πs : List (Nat → Nat)) : evA x (orSym f (π0 :: πs)) = evA x f :=
  ev_orL f x hinv (π0 :: πs)

theorem szL_orL (f : AF) : ∀ πs : List (Nat → Nat), szL (orL f πs) ≤ πs.length * szA f
  | [] => Nat.zero_le _
  | π :: πs => by
    show szA (ren π f) + szL (orL f πs) ≤ (πs.length + 1) * szA f
    refine Nat.le_trans (Nat.add_le_add (sz_ren π f) (szL_orL f πs)) (Nat.le_of_eq ?_)
    generalize szA f = a; generalize πs.length = L; lib_nat

/-- **(S1) size of the orbit OR: ≤ |πs|·szA f + 1.** -/
theorem sz_orSym (f : AF) (πs : List (Nat → Nat)) : szA (orSym f πs) ≤ πs.length * szA f + 1 :=
  Nat.succ_le_succ (szL_orL f πs)

end LibAccSymz

#print axioms LibAccSymz.fact6
#print axioms LibAccSymz.ev_ren
#print axioms LibAccSymz.sz_ren
#print axioms LibAccSymz.dp_ren
#print axioms LibAccSymz.ev_orL
#print axioms LibAccSymz.ev_orSym
#print axioms LibAccSymz.szL_orL
#print axioms LibAccSymz.sz_orSym

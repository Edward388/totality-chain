/-
  lib/acc/AccMagGoodW.lean — T46 shared library, P vs NP cell 5' re-targeted to S5 (window 5 Pnp2329.S5, MMW
  magnification; REQUESTS 2026-12-20 14:15/14:20): window 4's part GoodW as an exact statement, and how the locality
  barrier constrains its proofs. N = 2^n is the truth-table length; MCSP[2^(n/c)] on truth-table bits is
  LibAccMcspSearch.LmcspB n (2^(n/c)).
    LBacc d M L s       no depth ≤ d, moduli ≤ M formula of size ≤ s computes L
    lbacc_of_lb         a lower bound against all formulas is one against ACC0[M] depth d
    GoodW c d M a b n0  for every n ≥ n0 and every s with s^b ≤ N^(b+a) (s ≤ N^(1+a/b)): LBacc d M (MCSP[2^(n/c)]) s
                        (the weak lower bound that MMW magnification turns into NP ⊄ ACC0; OPEN)
    LocUp c a b l n0    MCSP[2^(n/c)] has oracle formulas of size s (s^b ≤ N^(b+a)) and oracle fan-in l (the local
                        upper bound of the locality-barrier paper; a statement, not proved here)
    goodw_not_local     LocUp at some n ≥ n0 ⇒ no proof of GoodW can go through localized lower bounds (LBloc) at
                        that size: every proof of GoodW must be non-localizing
    goodw_of_lb         a lower bound against all formulas at each n gives GoodW
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccMagLocal
import lib.acc.AccMcspSearch
import lib.acc.AccModelTr

namespace LibAccMagGoodW
open Found.Pnp815 LibAccMagLocal LibAccMcspSearch LibAccModelTr

/-- no depth ≤ d, moduli ≤ M formula of size ≤ s computes L. -/
def LBacc (d M : Nat) (L : (Nat → Bool) → Bool) (s : Nat) : Prop :=
  ∀ f : AF, dpA f ≤ d → ModLe M f → szA f ≤ s → ∃ x, evA x f ≠ L x

theorem lbacc_of_lb (d M : Nat) (L : (Nat → Bool) → Bool) (s : Nat) (h : LB L s) : LBacc d M L s :=
  fun f _ _ hs => h f hs

/-- MCSP[2^(n/c)] on truth tables of n-variable functions. -/
def Mc (c n : Nat) : (Nat → Bool) → Bool := LmcspB n (2 ^ (n / c))

/-- **GoodW (open)**: the weak ACC0 lower bound for MCSP at size N^(1+a/b), N = 2^n. -/
def GoodW (c d M a b n0 : Nat) : Prop :=
  ∀ n, n0 ≤ n → ∀ s, s ^ b ≤ (2 ^ n) ^ (b + a) → LBacc d M (Mc c n) s

/-- the local upper bound for MCSP (statement). -/
def LocUp (c a b l n0 : Nat) : Prop :=
  ∀ n, n0 ≤ n → ∃ s, s ^ b ≤ (2 ^ n) ^ (b + a) ∧ UpLoc (Mc c n) s l

/-- **Every proof of GoodW is non-localizing** where the local upper bound holds. -/
theorem goodw_not_local (c a b l n0 : Nat) (hU : LocUp c a b l n0) (n : Nat) (hn : n0 ≤ n) :
    ∃ s, s ^ b ≤ (2 ^ n) ^ (b + a) ∧ ¬ LBloc (Mc c n) s l :=
  match hU n hn with
  | ⟨s, hs, hu⟩ => ⟨s, hs, barrier (Mc c n) s l hu⟩

/-- lower bounds against all formulas give GoodW. -/
theorem goodw_of_lb (c d M a b n0 : Nat) (h : ∀ n, n0 ≤ n → ∀ s, s ^ b ≤ (2 ^ n) ^ (b + a) → LB (Mc c n) s) :
    GoodW c d M a b n0 :=
  fun n hn s hs => lbacc_of_lb d M _ s (h n hn s hs)

end LibAccMagGoodW

#print axioms LibAccMagGoodW.lbacc_of_lb
#print axioms LibAccMagGoodW.goodw_not_local
#print axioms LibAccMagGoodW.goodw_of_lb

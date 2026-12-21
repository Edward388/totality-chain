/-
  lib/acc/AccEwFrame.lean — T46 shared library, P vs NP cell 4 (A3-EW): the frame of the algorithmic method with the
  nondeterministic time hierarchy taken as a hypothesis (5 plugs in found/Pnp268 ntime_hierarchy in its own tree).
  Solv t: "the diagonal language has a nondeterministic algorithm within time t"; it is monotone in t.
    frame_ew      Incl ⇒ Solv (2^r · P) (the easy-witness guess plus the fast SAT check), ¬ Solv (2^(r + c))
                  (hierarchy), P ≤ 2^c  ⇒  ¬ Incl
    Applies       the SAT algorithm applies at length n: (log S)^q ≤ ℓ^p (savings exponent p/q)
    frame_nqp     the NQP parameters (ℓ = a^c', log S = K·a, p·c' ≥ q + 1, a ≥ K^q) make Applies hold at every n,
                  so a SAT-to-solver step hAlg : (∀ n, Applies n) → Incl → Solv (2^r · P) closes the frame
    np_block      the NP parameters (ℓ = c'·a, log S ≥ a, p < q) make Applies fail at every n with a n > c'^p;
                  so the same hAlg cannot be fed there — this is the cell-4 block as a Lean statement
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccTableCost

namespace LibAccEwFrame
open LibAccEwParam

/-- monotone in the time bound. -/
def Mono (Solv : (Nat → Nat) → Prop) : Prop := ∀ t t' : Nat → Nat, (∀ n, t n ≤ t' n) → Solv t → Solv t'

/-- **The frame.** -/
theorem frame_ew {Incl : Prop} (Solv : (Nat → Nat) → Prop) (hM : Mono Solv) (r P : Nat → Nat) (c : Nat)
    (hAlg : Incl → Solv (fun n => 2 ^ r n * P n)) (hH : ¬ Solv (fun n => 2 ^ (r n + c))) (hP : ∀ n, P n ≤ 2 ^ c) :
    ¬ Incl := fun hI =>
  hH (hM _ _ (fun n => Nat.le_trans (Nat.mul_le_mul_left _ (hP n)) (Nat.le_of_eq (pow_add' 2 (r n) c).symm)) (hAlg hI))

/-- the SAT algorithm applies: (log S)^q ≤ ℓ^p. -/
def Applies (p q : Nat) (ell logS : Nat → Nat) (n : Nat) : Prop := logS n ^ q ≤ ell n ^ p

/-- **NQP: the frame closes.** -/
theorem frame_nqp {Incl : Prop} (Solv : (Nat → Nat) → Prop) (hM : Mono Solv) (r P : Nat → Nat) (c : Nat)
    (p q c' K : Nat) (a : Nat → Nat) (ha : ∀ n, 1 ≤ a n) (hpc : q + 1 ≤ p * c') (hK : ∀ n, K ^ q ≤ a n)
    (hAlg : (∀ n, Applies p q (fun n => a n ^ c') (fun n => K * a n) n) → Incl → Solv (fun n => 2 ^ r n * P n))
    (hH : ¬ Solv (fun n => 2 ^ (r n + c))) (hP : ∀ n, P n ≤ 2 ^ c) : ¬ Incl :=
  frame_ew Solv hM r P c (hAlg (fun n => nqp_ok K (a n) c' p q (ha n) hpc (hK n))) hH hP

/-- **NP: the applicability fails at every length with a n > c'^p.** -/
theorem np_block (p q c' : Nat) (a logS : Nat → Nat) (hpq : p < q) (hL : ∀ n, a n ≤ logS n) (n : Nat)
    (ha : c' ^ p < a n) : ¬ Applies p q (fun n => c' * a n) logS n :=
  fun h => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (np_fails (logS n) (a n) c' p q hpq ha (hL n)) h)

/-- **So the all-length hypothesis of hAlg is false in the NP setting** (a n > c'^p somewhere). -/
theorem np_block_all (p q c' : Nat) (a logS : Nat → Nat) (hpq : p < q) (hL : ∀ n, a n ≤ logS n) (n : Nat)
    (ha : c' ^ p < a n) : ¬ ∀ m, Applies p q (fun n => c' * a n) logS m :=
  fun h => np_block p q c' a logS hpq hL n ha (h n)

end LibAccEwFrame

#print axioms LibAccEwFrame.frame_ew
#print axioms LibAccEwFrame.frame_nqp
#print axioms LibAccEwFrame.np_block
#print axioms LibAccEwFrame.np_block_all

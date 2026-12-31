/-
  bsd/AnCongr.lean — BSD goal BB-1q-5b-3 (toward a_n(E32) = the Hecke coefficients): the
  multiplicative recursion of the fixed statement's Dirichlet coefficients (Open.BSDF.anAux: a_n = a_{p^k} a_{n/p^k}
  with p = minFac n, k = vp p n) depends only on its local coefficients at primes. For any local coefficient function
  loc, anG loc is the same fuel recursion with loc p k in place of a_{p^k}:
    an_anG      anAux E f n = anG (fun p k => (apkPair E p k).1) f n
    anG_congr   two local functions that agree at every prime give the same coefficients
  (the recursion only ever evaluates loc at p = minFac n, which is prime by bsd/MinFacP.minfac_prime). So a_n(E32)
  equals the Hecke coefficients once the local coefficients agree at every prime (bsd/LocalCoef, bsd/EulerTwo).
  Lean 4 core plus bsd/MinFacP. Proofs by hand.
-/
import bsd.MinFacP

namespace AnCongr
open Open.BSDF

/-- **The coefficient recursion with any local coefficients.** -/
def anG (loc : Nat → Nat → Int) : Nat → Nat → Int
  | 0, _ => 1
  | f + 1, n => if n ≤ 1 then 1 else loc (minFac n) (vp (minFac n) n) * anG loc f (n / minFac n ^ vp (minFac n) n)

/-- **The fixed statement's coefficients are anG of the local Euler-factor coefficients.** -/
theorem an_anG (E : WCurve) : ∀ f n, anAux E f n = anG (fun p k => (apkPair E p k).1) f n
  | 0, _ => rfl
  | f + 1, n => by
    show (if n ≤ 1 then (1 : Int) else (apkPair E (minFac n) (vp (minFac n) n)).1 * anAux E f (n / minFac n ^ vp (minFac n) n))
      = (if n ≤ 1 then (1 : Int) else (apkPair E (minFac n) (vp (minFac n) n)).1 * anG (fun p k => (apkPair E p k).1) f (n / minFac n ^ vp (minFac n) n))
    rw [an_anG E f]

/-- **Agreement at primes is enough.** -/
theorem anG_congr (l1 l2 : Nat → Nat → Int) (h : ∀ p k, LibPrimePow.Prime p → l1 p k = l2 p k) :
    ∀ f n, anG l1 f n = anG l2 f n
  | 0, _ => rfl
  | f + 1, n => by
    show (if n ≤ 1 then (1 : Int) else l1 (minFac n) (vp (minFac n) n) * anG l1 f (n / minFac n ^ vp (minFac n) n))
      = (if n ≤ 1 then (1 : Int) else l2 (minFac n) (vp (minFac n) n) * anG l2 f (n / minFac n ^ vp (minFac n) n))
    match Nat.lt_or_ge 1 n with
    | .inl h2 =>
      have hn : ¬ n ≤ 1 := fun h1 => Nat.lt_irrefl 1 (Nat.lt_of_lt_of_le h2 h1)
      rw [ite_eq_right hn, ite_eq_right hn, h _ _ (MinFacP.minfac_prime n h2).1, anG_congr l1 l2 h f]
    | .inr h1 =>
      rw [ite_eq_left h1, ite_eq_left h1]

end AnCongr

#print axioms AnCongr.anG
#print axioms AnCongr.an_anG
#print axioms AnCongr.anG_congr

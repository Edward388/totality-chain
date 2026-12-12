/-
  lang/G4B2Red — T51 / G4 (b2): **the L-series identity for η(z)²η(11z)² reduces to the primes**.
  If b : ℕ → ℤ is any sequence with b(1) = 1 and the Euler-product shape of L(E, s) for an elliptic curve of conductor 11
  (b(p m) = b(p) b(m) for p ∤ m, b(p² n) = b(p) b(p n) − w(p) b(n), w(p) = p for p ≠ 11, w(11) = 0), then
    a = b on every n ≥ 1   as soon as   a(p) = b(p) for every prime p,
  where a(n) = [q^n] η(z)²η(11z)² (lang/Iso11T2z.a).  The Hecke side of a at every prime is lang/HeckeAll11 (E1b); what
  remains of G4 (b2) is the prime statement a(p) = p + 1 − #E(𝔽_p) (E2).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lang.HeckeAll11
import lang.HeckeEigSeq

namespace G4B2Red

open FTAChain
open Iso11T2z (a)

/-- **reduction of G4 (b2) to the primes.** -/
theorem reduce (b : Nat → Int) (hb1 : b 1 = 1)
    (h1B : ∀ l m, (∀ e, Dv e (l + 2) → e = 1 ∨ e = l + 2) → (Dv (l + 2) (m + 1) → False) →
      b ((l + 2) * (m + 1)) = b (l + 2) * b (m + 1))
    (h2B : ∀ l n, (∀ e, Dv e (l + 2) → e = 1 ∨ e = l + 2) →
      b ((l + 2) * ((l + 2) * n)) = b (l + 2) * b ((l + 2) * n) - HeckeAll11.w (l + 2) * b n)
    (hab : ∀ l, (∀ e, Dv e (l + 2) → e = 1 ∨ e = l + 2) → a (l + 2) = b (l + 2)) :
    ∀ i, a (i + 1) = b (i + 1) :=
  HeckeEigSeq.eigen_uniq a b HeckeAll11.w InertHecke11.a_one hb1
    (fun l m hp hnd => HeckeAll11.h1 l m hp hnd) h1B
    (fun l n hp => HeckeAll11.h2 l n hp) h2B hab

end G4B2Red

#print axioms G4B2Red.reduce

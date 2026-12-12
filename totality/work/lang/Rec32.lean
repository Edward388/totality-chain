/-
  lang/Rec32 — T47/T50, cycle 584: **the Hecke recursion for 32a at every odd prime power**:
    [q^(p^(k+2))] = [q^p]·[q^(p^(k+1))] − p·[q^(p^k)]      (η(4z)²η(8z)², every odd prime p).
  Split p (a primary a + bi of norm p): HeckePrime.hecke_rec; inert p = 4r + 3: HeckeInert.c_inert_rec and [q^p] = 0.
  With Mult32 the eta product is a Hecke eigenform away from 2 at every coefficient (the n < 200 hecke-recursion row for 32a).
  Lean 4 core only, proofs by hand (lib_int, lib_ring), no axioms.
-/
import lang.Mult32
import lang.Ap32i

namespace Hecke32

open FTAChain DetChain HeckeMult GaussUnique

theorem rec32_split (P : Nat) (hp : ∀ d, Dv d (P + 1 + 1) → d = 1 ∨ d = P + 1 + 1) (a b : Int) (hab : a * a + b * b = Int.ofNat (P + 1 + 1))
    (hπ : Prim (a, b)) (k : Nat) :
    etaC ((P + 1 + 1) ^ (k + 2)) = etaC (P + 1 + 1) * etaC ((P + 1 + 1) ^ (k + 1)) - Int.ofNat (P + 1 + 1) * etaC ((P + 1 + 1) ^ k) := by
  rw [etaC_c, etaC_c, etaC_c, etaC_c, HeckePrime.hecke_rec P hp a b hab hπ k, HeckePrime.c_p P hp a b hab hπ]
  show Z.add (Z.add (Z.mul (2 * a) (c ((P + 1 + 1) ^ (k + 1))).1) (Z.neg (Z.mul 0 (c ((P + 1 + 1) ^ (k + 1))).2)))
      (Z.neg (Z.add (Z.mul (Int.ofNat (P + 1 + 1)) (c ((P + 1 + 1) ^ k)).1) (Z.neg (Z.mul 0 (c ((P + 1 + 1) ^ k)).2)))) = _
  show (2 * a * (c ((P + 1 + 1) ^ (k + 1))).1 + -(0 * (c ((P + 1 + 1) ^ (k + 1))).2)) +
      -(Int.ofNat (P + 1 + 1) * (c ((P + 1 + 1) ^ k)).1 + -(0 * (c ((P + 1 + 1) ^ k)).2)) =
    2 * a * (c ((P + 1 + 1) ^ (k + 1))).1 - Int.ofNat (P + 1 + 1) * (c ((P + 1 + 1) ^ k)).1
  lib_int

theorem rec32_inert (r : Nat) (hq : ∀ d, Dv d (2 * (2 * r) + 1 + 1 + 1) → d = 1 ∨ d = 2 * (2 * r) + 1 + 1 + 1) (k : Nat) :
    etaC ((2 * (2 * r) + 1 + 1 + 1) ^ (k + 2)) = etaC (2 * (2 * r) + 1 + 1 + 1) * etaC ((2 * (2 * r) + 1 + 1 + 1) ^ (k + 1))
      - Int.ofNat (2 * (2 * r) + 1 + 1 + 1) * etaC ((2 * (2 * r) + 1 + 1 + 1) ^ k) := by
  rw [etaC_inert r hq, etaC_c ((2 * (2 * r) + 1 + 1 + 1) ^ (k + 2)), etaC_c ((2 * (2 * r) + 1 + 1 + 1) ^ k), HeckeInert.c_inert_rec r hq k]
  show Z.add (Z.mul (-Int.ofNat (2 * (2 * r) + 1 + 1 + 1)) (c ((2 * (2 * r) + 1 + 1 + 1) ^ k)).1)
      (Z.neg (Z.mul 0 (c ((2 * (2 * r) + 1 + 1 + 1) ^ k)).2)) =
    0 * etaC ((2 * (2 * r) + 1 + 1 + 1) ^ (k + 1)) - Int.ofNat (2 * (2 * r) + 1 + 1 + 1) * (c ((2 * (2 * r) + 1 + 1 + 1) ^ k)).1
  show -Int.ofNat (2 * (2 * r) + 1 + 1 + 1) * (c ((2 * (2 * r) + 1 + 1 + 1) ^ k)).1 + -(0 * (c ((2 * (2 * r) + 1 + 1 + 1) ^ k)).2) =
    0 * etaC ((2 * (2 * r) + 1 + 1 + 1) ^ (k + 1)) - Int.ofNat (2 * (2 * r) + 1 + 1 + 1) * (c ((2 * (2 * r) + 1 + 1 + 1) ^ k)).1
  lib_int

end Hecke32

#print axioms Hecke32.rec32_split
#print axioms Hecke32.rec32_inert

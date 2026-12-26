/-
  lang/ArtinSchEt — LGL Shimura step, piece E1 (Artin–Schreier covers are étale). In a commutative ring P with a
  derivation D (additive, Leibniz, D x = 1) the power rule holds:
      D(x^(n+1)) = (n + 1) x^n                                                      (pow_der)
  If p = 0 in P (characteristic p, p = m + 1) and D u = 0, then f = x^p − x − u has D f = −1, so
      0 · f + (−1) · D f = 1,   i.e. f is étale (EtaleAlg.Etale)                    (as_etale)
  the Artin–Schreier extensions y^p − y = u that give the étale Z/p-torsors in characteristic p (the p-part of E1 that
  Kummer theory, lang/KummerEtN, cannot reach).
    natR, powP, natR_succ, pow_der, as_der, as_etale
  Lean 4 core plus lang/EtaleAlg; proofs by hand (lib_ring), no axioms.
-/
import lang.EtaleAlg

namespace ArtinSchEt

open DetChain LibRing EtaleAlg

section
variable {P : Type} (K : CRing P)

/-- the image of n in P. -/
def natR : Nat → P
  | 0 => K.zero
  | n + 1 => K.add (natR n) K.one

/-- x^n. -/
def powP (x : P) : Nat → P
  | 0 => K.one
  | n + 1 => K.mul x (powP x n)

theorem natR_succ (n : Nat) : natR K (n + 1) = K.add (natR K n) K.one := rfl

/-- **power rule: D(x^(n+1)) = (n + 1) x^n when D x = 1.** -/
theorem pow_der (D : P → P) (hD : ∀ a b, D (K.mul a b) = K.add (K.mul (D a) b) (K.mul a (D b))) (x : P)
    (hx : D x = K.one) (h1 : D K.one = K.zero) : ∀ n, D (powP K x (n + 1)) = K.mul (natR K (n + 1)) (powP K x n)
  | 0 => by
    show D (K.mul x K.one) = K.mul (K.add K.zero K.one) K.one
    rw [hD x K.one, hx, h1]
    lib_ring
  | n + 1 => by
    show D (K.mul x (powP K x (n + 1))) = K.mul (K.add (natR K (n + 1)) K.one) (K.mul x (powP K x n))
    rw [hD x (powP K x (n + 1)), hx, pow_der D hD x hx h1 n]
    show K.add (K.mul K.one (K.mul x (powP K x n))) (K.mul x (K.mul (natR K (n + 1)) (powP K x n)))
      = K.mul (K.add (natR K (n + 1)) K.one) (K.mul x (powP K x n))
    lib_ring

/-- **D(x^p − x − u) = −1 in characteristic p when D u = 0.** -/
theorem as_der (D : P → P) (hD : ∀ a b, D (K.mul a b) = K.add (K.mul (D a) b) (K.mul a (D b)))
    (hA : ∀ a b, D (K.add a b) = K.add (D a) (D b)) (hN : ∀ a, D (K.neg a) = K.neg (D a))
    (x u : P) (hx : D x = K.one) (hu : D u = K.zero) (h1 : D K.one = K.zero) (m : Nat) (hp : natR K (m + 1) = K.zero) :
    D (K.add (K.add (powP K x (m + 1)) (K.neg x)) (K.neg u)) = K.neg K.one := by
  rw [hA, hA, hN, hN, pow_der K D hD x hx h1 m, hp, hx, hu]
  lib_ring

/-- **the Artin–Schreier polynomial x^p − x − u is étale in characteristic p.** -/
theorem as_etale (D : P → P) (hD : ∀ a b, D (K.mul a b) = K.add (K.mul (D a) b) (K.mul a (D b)))
    (hA : ∀ a b, D (K.add a b) = K.add (D a) (D b)) (hN : ∀ a, D (K.neg a) = K.neg (D a))
    (x u : P) (hx : D x = K.one) (hu : D u = K.zero) (h1 : D K.one = K.zero) (m : Nat) (hp : natR K (m + 1) = K.zero) :
    Etale K D (K.add (K.add (powP K x (m + 1)) (K.neg x)) (K.neg u)) := by
  refine ⟨K.zero, K.neg K.one, ?_⟩
  rw [as_der K D hD hA hN x u hx hu h1 m hp]
  lib_ring

end

end ArtinSchEt

#print axioms ArtinSchEt.natR
#print axioms ArtinSchEt.powP
#print axioms ArtinSchEt.natR_succ
#print axioms ArtinSchEt.pow_der
#print axioms ArtinSchEt.as_der
#print axioms ArtinSchEt.as_etale

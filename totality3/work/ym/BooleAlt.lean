/-
  ym/BooleAlt — T45, G56e-4b5 (b′): Boole summation for finite alternating sums, one step and iterated.
  With Alt_n(G) = Σ_{i<n} (−1)^i G_i and (ΔG)_i = G_{i+1} − G_i:
      two_alt    2·Alt_n(G) = G_0 − (−1)^n G_n − Alt_n(ΔG)
      boole      2^K·Alt_n(G) = Σ_{k<K} 2^{K−1−k}(−1)^k (Δ^kG_0 − (−1)^n Δ^kG_n) + (−1)^K Alt_n(Δ^K G)
  (exact, any commutative ring). Iterated K = 7 times this gives the alternating tail of G56e-4b5 (b′) as
  explicit leading differences plus a remainder 2^{−7}·Σ|Δ⁷G|.
  Lean 4 core only, no axioms.
-/
import ym.AltSplit

namespace BooleAlt

open YMChain LinkIntegral SU2Char QBinom

variable {R : Type} (K : DetChain.CRing R)

/-- Alt_n(G) = Σ_{i<n} (−1)^i G_i -/
def alt (G : Nat → R) (n : Nat) : R := sumN K (fun i => K.mul (AltSplit.sgn K i) (G i)) n

/-- forward difference -/
def dlt (G : Nat → R) (i : Nat) : R := K.add (G (i + 1)) (K.neg (G i))

/-- iterated forward difference -/
def dltK (G : Nat → R) : Nat → Nat → R
  | 0 => G
  | k + 1 => dlt K (dltK G k)

theorem two_alt (G : Nat → R) : ∀ n,
    K.mul (K.add K.one K.one) (alt K G n)
      = K.add (K.add (G 0) (K.neg (K.mul (AltSplit.sgn K n) (G n)))) (K.neg (alt K (dlt K G) n))
  | 0 => by
    show K.mul (K.add K.one K.one) K.zero = K.add (K.add (G 0) (K.neg (K.mul K.one (G 0)))) (K.neg K.zero)
    lib_ring
  | n + 1 => by
    have ih := two_alt G n
    show K.mul (K.add K.one K.one) (K.add (alt K G n) (K.mul (AltSplit.sgn K n) (G n)))
      = K.add (K.add (G 0) (K.neg (K.mul (AltSplit.sgn K (n + 1)) (G (n + 1)))))
          (K.neg (K.add (alt K (dlt K G) n) (K.mul (AltSplit.sgn K n) (K.add (G (n + 1)) (K.neg (G n))))))
    rw [AltSplit.sgn_succ]
    have e : K.mul (K.add K.one K.one) (K.add (alt K G n) (K.mul (AltSplit.sgn K n) (G n)))
        = K.add (K.mul (K.add K.one K.one) (alt K G n)) (K.mul (K.add K.one K.one) (K.mul (AltSplit.sgn K n) (G n))) := by
      lib_ring
    rw [e, ih]
    generalize alt K (dlt K G) n = A
    generalize AltSplit.sgn K n = t
    lib_ring

/-- 2^K -/
def two (k : Nat) : R := pwR K (K.add K.one K.one) k

/-- the explicit Boole head Σ_{k<K} 2^{K−1−k}(−1)^k (Δ^kG_0 − (−1)^n Δ^kG_n), built recursively in K -/
def head (G : Nat → R) (n : Nat) : Nat → R
  | 0 => K.zero
  | k + 1 => K.add (K.mul (K.add K.one K.one) (head G n k))
      (K.mul (AltSplit.sgn K k) (K.add (dltK K G k 0) (K.neg (K.mul (AltSplit.sgn K n) (dltK K G k n)))))

theorem boole (G : Nat → R) (n : Nat) : ∀ k,
    K.mul (two K k) (alt K G n) = K.add (head K G n k) (K.mul (AltSplit.sgn K k) (alt K (dltK K G k) n))
  | 0 => by
    show K.mul K.one (alt K G n) = K.add K.zero (K.mul K.one (alt K G n))
    lib_ring
  | k + 1 => by
    have ih := boole G n k
    have st := two_alt K (dltK K G k) n
    show K.mul (K.mul (two K k) (K.add K.one K.one)) (alt K G n)
      = K.add (K.add (K.mul (K.add K.one K.one) (head K G n k))
          (K.mul (AltSplit.sgn K k) (K.add (dltK K G k 0) (K.neg (K.mul (AltSplit.sgn K n) (dltK K G k n))))))
        (K.mul (AltSplit.sgn K (k + 1)) (alt K (dlt K (dltK K G k)) n))
    rw [AltSplit.sgn_succ]
    have e : K.mul (K.mul (two K k) (K.add K.one K.one)) (alt K G n)
        = K.mul (K.add K.one K.one) (K.mul (two K k) (alt K G n)) := by lib_ring
    rw [e, ih]
    have e2 : K.mul (K.add K.one K.one) (K.add (head K G n k) (K.mul (AltSplit.sgn K k) (alt K (dltK K G k) n)))
        = K.add (K.mul (K.add K.one K.one) (head K G n k))
            (K.mul (AltSplit.sgn K k) (K.mul (K.add K.one K.one) (alt K (dltK K G k) n))) := by lib_ring
    rw [e2, st]
    generalize alt K (dlt K (dltK K G k)) n = A
    generalize head K G n k = H
    generalize AltSplit.sgn K k = t
    generalize AltSplit.sgn K n = u
    generalize dltK K G k 0 = g0
    generalize dltK K G k n = gn
    lib_ring

end BooleAlt

#print axioms BooleAlt.two_alt
#print axioms BooleAlt.boole

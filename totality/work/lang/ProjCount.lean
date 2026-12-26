/-
  lang/ProjCount — LGL Shimura step, piece E9 (the Lefschetz count of projective space). The Frobenius acts on
  H^(2i)(P^m) by q^i (0 ≤ i ≤ m), so the Lefschetz count over F_(q^n) is
      T_m = Σ_(i≤m) (q^i)^n = Σ_(i≤m) (q^n)^i = G_m(q^n)                         (pow_swap, lef_proj)
  and (x − 1) G_m(x) = x^(m+1) − 1 (geo_mul): #P^m(F_(q^n)) = (q^(n(m+1)) − 1)/(q^n − 1), the point count of
  projective space; the rationality Z(P^m, T) = Π_(i≤m) (1 − q^i T)^(−1) on the level of coefficients.
    one_pow, pow_swap, G, Tsum, lef_proj, geo_mul
  Lean 4 core plus lang/FrobBase; proofs by hand (lib_ring), no axioms.
-/
import lang.FrobBase

namespace ProjCount

open DetChain LibRing FrobTrace2 FrobBase

section
variable {R : Type} (K : CRing R)

theorem one_pow : ∀ n, powR K K.one n = K.one
  | 0 => rfl
  | n + 1 => by
    show K.mul K.one (powR K K.one n) = K.one
    rw [one_pow n]
    lib_ring

/-- **(q^i)^n = (q^n)^i.** -/
theorem pow_swap (q : R) (n : Nat) : ∀ i, powR K (powR K q i) n = powR K (powR K q n) i
  | 0 => one_pow K n
  | i + 1 => by
    show powR K (K.mul q (powR K q i)) n = K.mul (powR K q n) (powR K (powR K q n) i)
    rw [pow_mulB K q (powR K q i) n, pow_swap q n i]

/-- G_m(x) = 1 + x + … + x^m. -/
def G (x : R) : Nat → R
  | 0 => K.one
  | m + 1 => K.add (G x m) (powR K x (m + 1))

/-- the Lefschetz sum Σ_(i≤m) Tr(F^n | H^(2i)) = Σ_(i≤m) (q^i)^n. -/
def Tsum (q : R) (n : Nat) : Nat → R
  | 0 => powR K (powR K q 0) n
  | m + 1 => K.add (Tsum q n m) (powR K (powR K q (m + 1)) n)

/-- **the Lefschetz count of P^m over F_(q^n) is G_m(q^n).** -/
theorem lef_proj (q : R) (n : Nat) : ∀ m, Tsum K q n m = G K (powR K q n) m
  | 0 => (pow_swap K q n 0).trans rfl
  | m + 1 => by
    show K.add (Tsum K q n m) (powR K (powR K q (m + 1)) n) = K.add (G K (powR K q n) m) (powR K (powR K q n) (m + 1))
    rw [lef_proj q n m, pow_swap K q n (m + 1)]

/-- **(x − 1) G_m(x) = x^(m+1) − 1.** -/
theorem geo_mul (x : R) : ∀ m, K.mul (K.add x (K.neg K.one)) (G K x m) = K.add (powR K x (m + 1)) (K.neg K.one)
  | 0 => by
    show K.mul (K.add x (K.neg K.one)) K.one = K.add (K.mul x K.one) (K.neg K.one)
    lib_ring
  | m + 1 => by
    show K.mul (K.add x (K.neg K.one)) (K.add (G K x m) (powR K x (m + 1)))
      = K.add (K.mul x (powR K x (m + 1))) (K.neg K.one)
    have ih := geo_mul x m
    have e : K.mul (K.add x (K.neg K.one)) (K.add (G K x m) (powR K x (m + 1)))
        = K.add (K.mul (K.add x (K.neg K.one)) (G K x m)) (K.mul (K.add x (K.neg K.one)) (powR K x (m + 1))) := by lib_ring
    rw [e, ih]
    lib_ring

end

end ProjCount

#print axioms ProjCount.one_pow
#print axioms ProjCount.pow_swap
#print axioms ProjCount.G
#print axioms ProjCount.Tsum
#print axioms ProjCount.lef_proj
#print axioms ProjCount.geo_mul

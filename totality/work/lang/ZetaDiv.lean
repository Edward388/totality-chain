/-
  lang/ZetaDiv — LGL Shimura step, piece E9 (the coefficients of the zeta function of a genus one curve). With
  Z(T) = (1 − a T + q T²) / ((1 − T)(1 − q T)) and h_n = 1 + q + ⋯ + q^n the coefficients of 1/((1 − T)(1 − q T)),
  the coefficients of Z are b_0 = 1, b_1 = h_1 − a h_0, b_(n+2) = h_(n+2) − a h_(n+1) + q h_n (bC), and
      b_(n+1) = N_1 · h_n,   N_1 = q + 1 − a                                      (zeta_coef)
      (q − 1) h_n = q^(n+1) − 1                                                    (h_geom)
  i.e. there are N_1 (q^(n+1) − 1)/(q − 1) effective divisors of degree n + 1: N_1 divisor classes of each degree,
  each a projective space P^n(F_q) (Riemann–Roch in genus one), so Z(T) is the rational function above.
    hS, bC, zeta_coef, h_geom
  Lean 4 core plus lang/FrobTrace2; proofs by hand (lib_ring), no axioms.
-/
import lang.FrobTrace2

namespace ZetaDiv

open DetChain LibRing FrobTrace2

section
variable {R : Type} (K : CRing R)

/-- h_n = 1 + q + ⋯ + q^n. -/
def hS (q : R) : Nat → R
  | 0 => K.one
  | n + 1 => K.add K.one (K.mul q (hS q n))

/-- the coefficients of (1 − a T + q T²) Σ h_n T^n. -/
def bC (a q : R) : Nat → R
  | 0 => K.one
  | 1 => K.add (hS K q 1) (K.neg (K.mul a (hS K q 0)))
  | n + 2 => K.add (hS K q (n + 2)) (K.add (K.neg (K.mul a (hS K q (n + 1)))) (K.mul q (hS K q n)))

/-- **b_(n+1) = N_1 h_n with N_1 = q + 1 − a.** -/
theorem zeta_coef (a q : R) : ∀ n, bC K a q (n + 1) = K.mul (K.add (K.add q K.one) (K.neg a)) (hS K q n)
  | 0 => by
    show K.add (K.add K.one (K.mul q K.one)) (K.neg (K.mul a K.one)) = K.mul (K.add (K.add q K.one) (K.neg a)) K.one
    lib_ring
  | n + 1 => by
    show K.add (K.add K.one (K.mul q (K.add K.one (K.mul q (hS K q n)))))
        (K.add (K.neg (K.mul a (K.add K.one (K.mul q (hS K q n))))) (K.mul q (hS K q n)))
      = K.mul (K.add (K.add q K.one) (K.neg a)) (K.add K.one (K.mul q (hS K q n)))
    lib_ring

/-- **(q − 1) h_n = q^(n+1) − 1.** -/
theorem h_geom (q : R) : ∀ n, K.mul (K.add q (K.neg K.one)) (hS K q n) = K.add (powR K q (n + 1)) (K.neg K.one)
  | 0 => by
    show K.mul (K.add q (K.neg K.one)) K.one = K.add (K.mul q K.one) (K.neg K.one)
    lib_ring
  | n + 1 => by
    have ih := h_geom q n
    show K.mul (K.add q (K.neg K.one)) (K.add K.one (K.mul q (hS K q n))) = K.add (K.mul q (powR K q (n + 1))) (K.neg K.one)
    have e : K.mul (K.add q (K.neg K.one)) (K.add K.one (K.mul q (hS K q n)))
        = K.add (K.add q (K.neg K.one)) (K.mul q (K.mul (K.add q (K.neg K.one)) (hS K q n))) := by lib_ring
    rw [e, ih]
    lib_ring

end

end ZetaDiv

#print axioms ZetaDiv.hS
#print axioms ZetaDiv.bC
#print axioms ZetaDiv.zeta_coef
#print axioms ZetaDiv.h_geom

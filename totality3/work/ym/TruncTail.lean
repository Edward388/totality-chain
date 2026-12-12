/-
  ym/TruncTail — T45, G2: the truncation of the SU(2) character coefficients is uniformly Cauchy.
  c_n(t) truncated at Kk terms (SU2CharExp.cS) and its termwise bound bnd(k) = t^{n+2k}/(n! k! k!):
    bnd_halve   2 t² ≤ (k+1)²  ⇒  2 bnd(k+1) ≤ bnd(k)
    tail        2 t² ≤ (Kk+1)² ⇒  cS(Kk) ≤ cS(Kk + m) ≤ cS(Kk) + 2 bnd(Kk)   for every m
  (for β = 2t ≤ 8 and Kk = 29: 2t² ≤ 32 ≤ 900). Lean 4 core only, no axioms.
-/
import ym.SU2CharExp

namespace TruncTail

open YMChain LinkIntegral SU2Char SU2CharExp

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) (F : OField.OF K O)

theorem bnd_halve (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (t : R) (ht : O.le K.zero t) (n k : Nat)
    (hk : O.le (K.add (K.mul t t) (K.mul t t)) (cN K ((k + 1) * (k + 1)))) :
    O.le (K.add (bnd K O F t n (k + 1)) (bnd K O F t n (k + 1))) (bnd K O F t n k) := by
  have pX := pos_of_ge_one K O h1 h10 (fact n * fact (k + 1) * fact (k + 1))
    (Nat.mul_le_mul (Nat.mul_le_mul (fact_pos n) (fact_pos _)) (fact_pos _))
  have pY := pos_of_ge_one K O h1 h10 (fact n * fact k * fact k)
    (Nat.mul_le_mul (Nat.mul_le_mul (fact_pos n) (fact_pos _)) (fact_pos _))
  have e2 : K.add (bnd K O F t n (k + 1)) (bnd K O F t n (k + 1))
      = K.mul (K.add (pwR K t (n + 2 * (k + 1))) (pwR K t (n + 2 * (k + 1)))) (F.inv (cN K (fact n * fact (k + 1) * fact (k + 1)))) := by
    show K.add (K.mul _ _) (K.mul _ _) = _; lib_ring
  rw [e2]
  apply frac_le K O F _ _ _ _ pX.1 pX.2 pY.1 pY.2
  have en : n + 2 * (k + 1) = (n + 2 * k) + 2 := by lib_nat
  have ef : fact n * fact (k + 1) * fact (k + 1) = (fact n * fact k * fact k) * ((k + 1) * (k + 1)) := by
    show fact n * (fact k * (k + 1)) * (fact k * (k + 1)) = _; lib_nat
  rw [en, GKS.pwR_add, ef, cN_mul K (fact n * fact k * fact k) ((k + 1) * (k + 1))]
  have pm := AreaLower.pw_nn K O t ht h1 (n + 2 * k)
  have := O.mul_le_mul_right _ _ (K.mul (pwR K t (n + 2 * k)) (cN K (fact n * fact k * fact k))) hk
    (O.mul_nonneg _ _ pm pY.1)
  have eL : K.mul (K.add (K.mul (pwR K t (n + 2 * k)) (pwR K t 2)) (K.mul (pwR K t (n + 2 * k)) (pwR K t 2)))
      (cN K (fact n * fact k * fact k))
      = K.mul (K.add (K.mul t t) (K.mul t t)) (K.mul (pwR K t (n + 2 * k)) (cN K (fact n * fact k * fact k))) := by
    show K.mul (K.add (K.mul _ (K.mul (K.mul K.one t) t)) (K.mul _ (K.mul (K.mul K.one t) t))) _ = _; lib_ring
  have eR : K.mul (pwR K t (n + 2 * k)) (K.mul (cN K (fact n * fact k * fact k)) (cN K ((k + 1) * (k + 1))))
      = K.mul (cN K ((k + 1) * (k + 1))) (K.mul (pwR K t (n + 2 * k)) (cN K (fact n * fact k * fact k))) := by lib_ring
  rw [eL, eR]; exact this

/-- **Uniform tail bound.** -/
theorem tail (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (t : R) (ht : O.le K.zero t) (n Kk : Nat)
    (hK : O.le (K.add (K.mul t t) (K.mul t t)) (cN K ((Kk + 1) * (Kk + 1)))) :
    ∀ m, O.le (cS K O F t n Kk) (cS K O F t n (Kk + m)) ∧
      O.le (K.add (cS K O F t n (Kk + m)) (K.add (bnd K O F t n (Kk + m)) (bnd K O F t n (Kk + m))))
        (K.add (cS K O F t n Kk) (K.add (bnd K O F t n Kk) (bnd K O F t n Kk)))
  | 0 => ⟨O.le_refl _, O.le_refl _⟩
  | m + 1 => by
    obtain ⟨l, u⟩ := tail h1 h10 t ht n Kk hK m
    have hk : O.le (K.add (K.mul t t) (K.mul t t)) (cN K ((Kk + m + 1) * (Kk + m + 1))) :=
      O.le_trans _ _ _ hK (cN_mono K O h1 _ _ (Nat.mul_le_mul (Nat.succ_le_succ (Nat.le_add_right Kk m))
        (Nat.succ_le_succ (Nat.le_add_right Kk m))))
    have hb := bnd_halve K O F h1 h10 t ht n (Kk + m) hk
    have tl := term_le K O F h1 h10 t ht n (Kk + m)
    have tn := term_nn K O F h1 h10 t ht n (Kk + m)
    constructor
    · have := O.add_le_add _ _ _ _ l tn
      rw [DetChain.add_zero'] at this; exact this
    · refine O.le_trans _ _ _ ?_ u
      show O.le (K.add (K.add (cS K O F t n (Kk + m)) (term K O F t n (Kk + m)))
        (K.add (bnd K O F t n (Kk + m + 1)) (bnd K O F t n (Kk + m + 1)))) _
      rw [K.add_assoc]
      exact O.add_le_add _ _ _ _ (O.le_refl _) (O.add_le_add _ _ _ _ tl hb)

end TruncTail

#print axioms TruncTail.bnd_halve
#print axioms TruncTail.tail

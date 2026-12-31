/-
  lib/ZYZAlg.lean — T46 shared library: Euler angles (Z-Y-Z) of SU(2) in exact algebra over a commutative ring
  (agent3 T45C-b5d). Complex numbers are pairs (re, im) with the product rmul of lib/HalfAngleAlg; an SU(2)
  element is [[u, v], [−v̄, ū]], stored as the pair (u, v).
    sumul         [[u, v], [−v̄, ū]] · [[u', v'], [−v̄', ū']] = [[u u' − v v̄', u v' + v ū'], …]
    zyz_prod      exp(α e1) exp(β e2) exp(γ e1) = (cβ · pα pγ, sβ · pα conj(pγ))   (pα = (cos α, sin α), …)
    zyz_chart     |a| = 1, |φ| = 1, a² = φ ψ ⇒ pα := a, pγ := conj(a) φ satisfy pα pγ = φ and pα conj(pγ) = ψ
    zyz_point     hence (cβ φ, sβ ψ) = exp(α e1) exp(β e2) exp(γ e1) with those pα, pγ
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.HalfAngleAlg

namespace LibZYZAlg
open DetChain LibRing LibHalfAngleAlg

variable {R : Type} (K : CRing R)

def conj (p : R × R) : R × R := (p.1, K.neg p.2)

/-- Real scalar times a complex number. -/
def smul (r : R) (p : R × R) : R × R := (K.mul r p.1, K.mul r p.2)

def cadd (p q : R × R) : R × R := (K.add p.1 q.1, K.add p.2 q.2)
def csub (p q : R × R) : R × R := (sub K p.1 q.1, sub K p.2 q.2)

/-- Product of SU(2) elements [[u, v], [−v̄, ū]] stored as (u, v). -/
def sumul (g h : (R × R) × (R × R)) : (R × R) × (R × R) :=
  (csub K (rmul K g.1 h.1) (rmul K g.2 (conj K h.2)), cadd K (rmul K g.1 h.2) (rmul K g.2 (conj K h.1)))

theorem rmul_conj (p : R × R) : rmul K p (conj K p) = (nrm K p, K.zero) :=
  pair_eq (by show sub K (K.mul p.1 p.1) (K.mul p.2 (K.neg p.2)) = K.add (K.mul p.1 p.1) (K.mul p.2 p.2)
              unfold sub; lib_ring)
    (by show K.add (K.mul p.1 (K.neg p.2)) (K.mul p.2 p.1) = K.zero; lib_ring)

theorem conj_mul (p q : R × R) : conj K (rmul K p q) = rmul K (conj K p) (conj K q) :=
  pair_eq (by show sub K (K.mul p.1 q.1) (K.mul p.2 q.2) = sub K (K.mul p.1 q.1) (K.mul (K.neg p.2) (K.neg q.2))
              unfold sub; lib_ring)
    (by show K.neg (K.add (K.mul p.1 q.2) (K.mul p.2 q.1)) = K.add (K.mul p.1 (K.neg q.2)) (K.mul (K.neg p.2) q.1)
        lib_ring)

theorem rmul_real (r : R) (p : R × R) : rmul K (r, K.zero) p = smul K r p :=
  pair_eq (by show sub K (K.mul r p.1) (K.mul K.zero p.2) = K.mul r p.1; unfold sub; lib_ring)
    (by show K.add (K.mul r p.2) (K.mul K.zero p.1) = K.mul r p.2; lib_ring)

theorem one_rmul (p : R × R) : rmul K (K.one, K.zero) p = p := by
  rw [rmul_real]; cases p with
  | mk a b => exact pair_eq (by show K.mul K.one a = a; lib_ring) (by show K.mul K.one b = b; lib_ring)

/-- **Product of the three exponentials.** exp(α e1) = (pα, 0), exp(β e2) = ((cβ, 0), (sβ, 0)). -/
theorem zyz_prod (pa pg : R × R) (cb sb : R) :
    sumul K (sumul K (pa, (K.zero, K.zero)) ((cb, K.zero), (sb, K.zero))) (pg, (K.zero, K.zero))
      = (smul K cb (rmul K pa pg), smul K sb (rmul K pa (conj K pg))) := by
  refine pair_eq (pair_eq ?_ ?_) (pair_eq ?_ ?_) <;> (dsimp only [sumul, rmul, conj, smul, cadd, csub]; unfold sub; lib_ring)

section chart
variable {a φ ψ : R × R} (ha : nrm K a = K.one) (hφ : nrm K φ = K.one) (hsq : rmul K a a = rmul K φ ψ)

include ha in
theorem chart_fst : rmul K a (rmul K (conj K a) φ) = φ := by
  rw [← rmul_assoc, rmul_conj, ha]; exact one_rmul K φ

include hφ hsq in
theorem chart_snd : rmul K a (conj K (rmul K (conj K a) φ)) = ψ := by
  have cc : conj K (conj K a) = a := by
    cases a with
    | mk x y => exact pair_eq rfl (by show K.neg (K.neg y) = y; lib_ring)
  rw [conj_mul, cc, ← rmul_assoc, hsq, rmul_assoc, rmul_comm K ψ (conj K φ), ← rmul_assoc, rmul_conj, hφ]
  exact one_rmul K ψ

include ha hφ hsq in
/-- **Z-Y-Z chart.** With a² = φ ψ (|a| = |φ| = 1), the point (cβ φ, sβ ψ) is exp(α e1) exp(β e2) exp(γ e1)
    for pα = a, pγ = conj(a) φ. -/
theorem zyz_point (cb sb : R) :
    sumul K (sumul K (a, (K.zero, K.zero)) ((cb, K.zero), (sb, K.zero))) (rmul K (conj K a) φ, (K.zero, K.zero))
      = (smul K cb φ, smul K sb ψ) := by
  rw [zyz_prod, chart_fst K ha, chart_snd K hφ hsq]

end chart
end LibZYZAlg

#print axioms LibZYZAlg.rmul_conj
#print axioms LibZYZAlg.conj_mul
#print axioms LibZYZAlg.zyz_prod
#print axioms LibZYZAlg.chart_fst
#print axioms LibZYZAlg.chart_snd
#print axioms LibZYZAlg.zyz_point

#print axioms LibZYZAlg.rmul_real
#print axioms LibZYZAlg.one_rmul

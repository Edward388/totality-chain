/-
  lib/GaugeTorus.lean — T46 shared library: the torus, the Klein bottle, and divisibility of the number of solutions by
  the order of the group (lib/GaugeInt, lib/GaugeFS), over the integers.  m_s = |G| / d_s, ν_s the indicator.
    surf_x       #{Π_(i ≤ g+1) [a_i, b_i] x = 1} = Σ_s m_s (m_s²)^g χ_s(x)
    surf_div     #{Π_(i ≤ g+1) [a_i, b_i] = 1} = |G| Σ_s (m_s²)^g
    torus        #{(a, b) : [a, b] = 1} = |G| (number of characters)
    cross_x      #{a_1² ... a_(k+1)² x = 1} = Σ_s ν_s (ν_s m_s)^k χ_s(x)
    cross_div    #{a_1² ... a_(k+2)² = 1} = |G| Σ_s ν_s² (ν_s m_s)^k
    klein        #{(a, b) : a² b² = 1} = |G| Σ_s ν_s²
    s3_torus, q8_torus, s3_klein, q8_klein   18, 40, 18, 40
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.GaugeFS

namespace LibGaugeTorus
open LibSum LibSemi LibGS LibLegSum LibGroupConv LibGauge2DFin LibGaugeGenus LibGaugeCross LibGaugeInt LibGaugeFS

section Z
variable {G : Type} (Gp : Grp G) (els : List G) [DecidableEq G] {J : Type} (lr : List J) (χ : J → G → Int) (d m ν : J → Int)
  (C : ∀ s x, conv Zs Gp els (χ s) (χ s) x = Zs.mul (m s) (χ s x))
  (A : ∀ s a y, sum Zs (fun b => χ s (Gp.mul (Gp.mul (Gp.mul b a) (Gp.inv b)) y)) els = Zs.mul (m s) (Zs.mul (χ s a) (χ s y)))
  (Q : ∀ s y, sum Zs (fun a => χ s (Gp.mul (Gp.mul a a) y)) els = Zs.mul (ν s * m s) (χ s y))
  (reg : ∀ x, sum Zs (fun s => Zs.mul (d s) (χ s x)) lr = Zs.mul (sum Zs (fun _ => Zs.one) els) (indK Zs (decide (x = Gp.one))))
  (hm : ∀ s, d s * m s = sum Zs (fun _ => Zs.one) els) (hN : sum Zs (fun _ => Zs.one) els ≠ 0)
  (h1 : ∀ s, χ s Gp.one = d s)

include C A reg hm hN in
/-- **Products of commutators with a given value.** -/
theorem surf_x (g : Nat) (x : G) : S Zs Gp els (dlt Zs Gp) (g + 1) x
    = sum Zs (fun s => m s * ipw Zs (m s * m s) g * χ s x) lr := by
  refine cancel _ _ _ hN ?_
  have rg : ∀ x, sum Zs (fun s => Zs.mul (d s) (χ s x)) lr = Zs.mul (sum Zs (fun _ => Zs.one) els) (dlt Zs Gp x) := reg
  have e : Zs.mul (sum Zs (fun _ => Zs.one) els) (S Zs Gp els (dlt Zs Gp) (g + 1) x)
      = sum Zs (fun s => Zs.mul (sum Zs (fun _ => Zs.one) els) (m s * ipw Zs (m s * m s) g * χ s x)) lr := by
    rw [← S_smul, S_congr Zs Gp els _ _ (fun x => (rg x).symm) (g + 1), S_sum Zs Gp els (fun s x => Zs.mul (d s) (χ s x)) lr (g + 1)]
    exact sum_ext Zs _ _ (fun s => by
      rw [S_smul, S_int Zs Gp els (χ s) (m s) (C s) (A s) (g + 1), ← hm s]
      show d s * (ipw Zs (m s * m s) g * (m s * m s) * χ s x) = d s * m s * (m s * ipw Zs (m s * m s) g * χ s x)
      generalize ipw Zs (m s * m s) g = p; generalize d s = a; generalize m s = c; generalize χ s x = y
      lib_int) lr
  exact e.trans (mul_sum Zs _ _ lr).symm

include C A reg hm hN h1 in
/-- **The number of solutions is a multiple of |G|.** -/
theorem surf_div (g : Nat) : S Zs Gp els (dlt Zs Gp) (g + 1) Gp.one
    = Zs.mul (sum Zs (fun _ => Zs.one) els) (sum Zs (fun s => ipw Zs (m s * m s) g) lr) := by
  rw [surf_x Gp els lr χ d m C A reg hm hN g Gp.one, mul_sum]
  exact sum_ext Zs _ _ (fun s => by
    rw [h1, ← hm s]
    show m s * ipw Zs (m s * m s) g * d s = d s * m s * ipw Zs (m s * m s) g
    generalize ipw Zs (m s * m s) g = p; generalize d s = a; generalize m s = c
    lib_int) lr

include C A reg hm hN h1 in
/-- **Commuting pairs: |G| times the number of characters.** -/
theorem torus : S Zs Gp els (dlt Zs Gp) 1 Gp.one = Zs.mul (sum Zs (fun _ => Zs.one) els) (sum Zs (fun _ => Zs.one) lr) :=
  surf_div Gp els lr χ d m C A reg hm hN h1 0

include Q reg hm hN in
/-- **Products of squares with a given value.** -/
theorem cross_x (k : Nat) (x : G) : Cr Zs Gp els (dlt Zs Gp) (k + 1) x
    = sum Zs (fun s => ν s * ipw Zs (ν s * m s) k * χ s x) lr := by
  refine cancel _ _ _ hN ?_
  have rg : ∀ x, sum Zs (fun s => Zs.mul (d s) (χ s x)) lr = Zs.mul (sum Zs (fun _ => Zs.one) els) (dlt Zs Gp x) := reg
  have e : Zs.mul (sum Zs (fun _ => Zs.one) els) (Cr Zs Gp els (dlt Zs Gp) (k + 1) x)
      = sum Zs (fun s => Zs.mul (sum Zs (fun _ => Zs.one) els) (ν s * ipw Zs (ν s * m s) k * χ s x)) lr := by
    rw [← Cr_smul, Cr_congr Zs Gp els _ _ (fun x => (rg x).symm) (k + 1), Cr_sum Zs Gp els (fun s x => Zs.mul (d s) (χ s x)) lr (k + 1)]
    exact sum_ext Zs _ _ (fun s => by
      rw [Cr_smul, Cr_int Zs Gp els (χ s) (ν s * m s) (Q s) (k + 1), ← hm s]
      show d s * (ipw Zs (ν s * m s) k * (ν s * m s) * χ s x) = d s * m s * (ν s * ipw Zs (ν s * m s) k * χ s x)
      generalize ipw Zs (ν s * m s) k = p; generalize d s = a; generalize m s = c; generalize ν s = b; generalize χ s x = y
      lib_int) lr
  exact e.trans (mul_sum Zs _ _ lr).symm

include Q reg hm hN h1 in
/-- **For two or more squares the number of solutions is a multiple of |G|.** -/
theorem cross_div (k : Nat) : Cr Zs Gp els (dlt Zs Gp) (k + 2) Gp.one
    = Zs.mul (sum Zs (fun _ => Zs.one) els) (sum Zs (fun s => ν s * ν s * ipw Zs (ν s * m s) k) lr) := by
  rw [cross_x Gp els lr χ d m ν Q reg hm hN (k + 1) Gp.one, mul_sum]
  exact sum_ext Zs _ _ (fun s => by
    rw [h1, ← hm s]
    show ν s * (ipw Zs (ν s * m s) k * (ν s * m s)) * d s = d s * m s * (ν s * ν s * ipw Zs (ν s * m s) k)
    generalize ipw Zs (ν s * m s) k = p; generalize d s = a; generalize m s = c; generalize ν s = b
    lib_int) lr

include Q reg hm hN h1 in
/-- **The Klein bottle.** -/
theorem klein : Cr Zs Gp els (dlt Zs Gp) 2 Gp.one
    = Zs.mul (sum Zs (fun _ => Zs.one) els) (sum Zs (fun s => ν s * ν s * 1) lr) :=
  cross_div Gp els lr χ d m ν Q reg hm hN h1 0

end Z

theorem s3_torus : S Zs S3 eS3 (dlt Zs S3) 1 S3.one = 18 :=
  torus S3 eS3 [.z, .o, .t] cS3 dS3 mS3 s3_C s3_A s3_reg (fun s => by cases s <;> decide) (by decide) (fun s => by cases s <;> rfl)

theorem q8_torus : S Zs Q8 eQ8 (dlt Zs Q8) 1 Q8.one = 40 :=
  torus Q8 eQ8 lQ8 cQ8 dQ8 mQ8 q8_C q8_A q8_reg (fun s => by cases s <;> rfl) (by decide)
    (fun s => by match s with | none => rfl | some (u, v) => cases u <;> cases v <;> rfl)

theorem s3_klein : Cr Zs S3 eS3 (dlt Zs S3) 2 S3.one = 18 :=
  klein S3 eS3 [.z, .o, .t] cS3 dS3 mS3 (fun _ => 1) (fun s y => by rw [s3_Q]; cases s <;> rfl) s3_reg
    (fun s => by cases s <;> decide) (by decide) (fun s => by cases s <;> rfl)

theorem q8_klein : Cr Zs Q8 eQ8 (dlt Zs Q8) 2 Q8.one = 40 :=
  klein Q8 eQ8 lQ8 cQ8 dQ8 mQ8 nQ8 (fun s y => by rw [q8_Q]; cases s <;> rfl) q8_reg (fun s => by cases s <;> rfl) (by decide)
    (fun s => by match s with | none => rfl | some (u, v) => cases u <;> cases v <;> rfl)

end LibGaugeTorus

#print axioms LibGaugeTorus.surf_x
#print axioms LibGaugeTorus.surf_div
#print axioms LibGaugeTorus.torus
#print axioms LibGaugeTorus.cross_x
#print axioms LibGaugeTorus.cross_div
#print axioms LibGaugeTorus.klein
#print axioms LibGaugeTorus.s3_torus
#print axioms LibGaugeTorus.q8_torus
#print axioms LibGaugeTorus.s3_klein
#print axioms LibGaugeTorus.q8_klein

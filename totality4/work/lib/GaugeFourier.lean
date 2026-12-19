/-
  lib/GaugeFourier.lean — T46 shared library: Fourier inversion for class functions on a finite group, and finite gauge
  theory with an arbitrary class function as plaquette weight (lib/GaugeColumn, lib/GaugeInt).
    Characters have values in a commutative semiring K in which |G| can be cancelled.
    ft f s       Σ_a f(a) χ_s(a⁻¹)
    inversion    |G| f(y) = Σ_s ft f s χ_s(y) for every class function f
    parseval     |G| Σ_a f(a) h(a⁻¹) = Σ_s ft f s (Σ_a χ_s(a) h(a⁻¹))
    ft_unique    class functions with the same transforms are equal
    genus_class  |G| S g f (x) = Σ_s ft f s (m_s²)^g χ_s(x)
    cross_class  the same for k crosscaps with κ_s^k;   punct_class   for punctures
    s3_inversion S_3 over the integers, without hypotheses
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.GaugeColumn

namespace LibGaugeFourier
open LibSum LibSemi LibGS LibLegSum LibRepOps LibGroupConv LibGaugeGenus LibGaugeCross LibGaugePunct LibGaugeDyck LibGaugeInt LibGaugeClass LibGaugeReal LibGaugeAnyR LibGaugeColumn

variable {R : Type} (K : CSemi R) {G : Type} (Gp : Grp G) (els : List G) [DecidableEq G]

/-- Class functions. -/
def Cls (f : G → R) : Prop := ∀ b a, f ((cjA Gp).act b a) = f a

variable {J : Type} (lr : List J) (χ : J → G → R)

/-- The transform. -/
def ft (f : G → R) (s : J) : R := sum K (fun a => K.mul (f a) (χ s (Gp.inv a))) els

section Main
variable (can : ∀ a b, K.mul (sum K (fun _ => K.one) els) a = K.mul (sum K (fun _ => K.one) els) b → a = b) (d m : J → R)
  (A : ∀ s a y, sum K (fun b => χ s (Gp.mul (Gp.mul (Gp.mul b a) (Gp.inv b)) y)) els = K.mul (m s) (K.mul (χ s a) (χ s y)))
  (reg : ∀ x, sum K (fun s => K.mul (d s) (χ s x)) lr = K.mul (sum K (fun _ => K.one) els) (indK K (decide (x = Gp.one))))
  (hm : ∀ s, K.mul (d s) (m s) = sum K (fun _ => K.one) els)
  (hK : ∀ z, OneHotK K els z)

include can A reg hm hK in
/-- **Fourier inversion.** -/
theorem inversion (f : G → R) (hf : Cls Gp f) (y : G) :
    sum K (fun s => K.mul (ft K Gp els χ f s) (χ s y)) lr = K.mul (sum K (fun _ => K.one) els) (f y) := by
  have e1 : ∀ s, K.mul (ft K Gp els χ f s) (χ s y) = sum K (fun a => K.mul (f a) (K.mul (χ s (Gp.inv a)) (χ s y))) els := fun s => by
    unfold ft; rw [sum_mul]; exact sum_ext K _ _ (fun a => K.mul_assoc _ _ _) els
  have inner : ∀ b, sum K (fun a => K.mul (f a) (dlt K Gp (Gp.mul ((cjA Gp).act b (Gp.inv a)) y))) els = f y := fun b => by
    have p : ∀ a, K.mul (f a) (dlt K Gp (Gp.mul ((cjA Gp).act b (Gp.inv a)) y))
        = K.mul (indK K (decide (a = (cjA Gp).act (Gp.inv b) y))) (f a) := fun a => by
      unfold dlt
      rw [K.mul_comm, decide_congr (q := a = (cjA Gp).act (Gp.inv b) y) (fun h => ?_) (fun h => ?_)]
      · have u : ∀ z, (cjA Gp).act (Gp.inv b) ((cjA Gp).act b z) = z := fun z => by
          rw [← (cjA Gp).act_mul, Gp.inv_mul, (cjA Gp).act_one]
        have e := eq_inv Gp _ _ h
        have e2 : (cjA Gp).act b a = y := by
          have t : Gp.inv ((cjA Gp).act b (Gp.inv a)) = (cjA Gp).act b a := by
            show Gp.inv (Gp.mul (Gp.mul b (Gp.inv a)) (Gp.inv b)) = Gp.mul (Gp.mul b a) (Gp.inv b)
            rw [inv_mul_eq, inv_mul_eq, inv_inv, inv_inv, Gp.assoc]
          exact t.symm.trans ((congrArg Gp.inv e).trans (inv_inv Gp y))
        rw [← e2, u]
      · have w : (cjA Gp).act b a = y := by
          rw [h, ← (cjA Gp).act_mul, Gp.mul_inv, (cjA Gp).act_one]
        have t : (cjA Gp).act b (Gp.inv a) = Gp.inv ((cjA Gp).act b a) := by
          show Gp.mul (Gp.mul b (Gp.inv a)) (Gp.inv b) = Gp.inv (Gp.mul (Gp.mul b a) (Gp.inv b))
          rw [inv_mul_eq, inv_mul_eq, inv_inv, Gp.assoc]
        rw [t, w, Gp.inv_mul]
    rw [sum_ext K _ _ p els, pickK K els _ (hK _) f, hf]
  rw [sum_ext K _ _ e1 lr, sum_swap]
  have e2 : ∀ a, sum K (fun s => K.mul (f a) (K.mul (χ s (Gp.inv a)) (χ s y))) lr
      = sum K (fun b => K.mul (f a) (dlt K Gp (Gp.mul ((cjA Gp).act b (Gp.inv a)) y))) els := fun a => by
    rw [← mul_sum, column K Gp els can lr χ d m A reg hm, ← twist, mul_sum]
  rw [sum_ext K _ _ e2 els, sum_swap, sum_ext K _ (fun _ => K.mul K.one (f y)) (fun b => (inner b).trans (K.one_mul _).symm) els, ← sum_mul]

include can A reg hm hK in
/-- **Parseval.** -/
theorem parseval (f h : G → R) (hf : Cls Gp f) : K.mul (sum K (fun _ => K.one) els) (sum K (fun a => K.mul (f a) (h (Gp.inv a))) els)
    = sum K (fun s => K.mul (ft K Gp els χ f s) (sum K (fun a => K.mul (χ s a) (h (Gp.inv a))) els)) lr := by
  rw [mul_sum, sum_ext K _ (fun a => sum K (fun s => K.mul (ft K Gp els χ f s) (K.mul (χ s a) (h (Gp.inv a)))) lr) (fun a => by
      rw [← K.mul_assoc, ← inversion K Gp els lr χ can d m A reg hm hK f hf a, sum_mul]
      exact sum_ext K _ _ (fun s => K.mul_assoc _ _ _) lr) els, sum_swap]
  exact sum_ext K _ _ (fun s => (mul_sum K _ _ els).symm) lr

include can A reg hm hK in
/-- **Uniqueness.** -/
theorem ft_unique (f h : G → R) (hf : Cls Gp f) (hh : Cls Gp h) (e : ∀ s, ft K Gp els χ f s = ft K Gp els χ h s) (y : G) : f y = h y :=
  can _ _ ((inversion K Gp els lr χ can d m A reg hm hK f hf y).symm.trans
    ((sum_ext K _ _ (fun s => by rw [e s]) lr).trans (inversion K Gp els lr χ can d m A reg hm hK h hh y)))

include can A reg hm hK in
/-- **Genus g with an arbitrary class function.** -/
theorem genus_class (C : ∀ s x, conv K Gp els (χ s) (χ s) x = K.mul (m s) (χ s x)) (f : G → R) (hf : Cls Gp f) (g : Nat) (x : G) :
    K.mul (sum K (fun _ => K.one) els) (LibGaugeGenus.S K Gp els f g x)
      = sum K (fun s => K.mul (ft K Gp els χ f s) (K.mul (ipw K (K.mul (m s) (m s)) g) (χ s x))) lr := by
  rw [← S_smul, S_congr K Gp els _ _ (fun y => (inversion K Gp els lr χ can d m A reg hm hK f hf y).symm) g,
    S_sum K Gp els (fun s y => K.mul (ft K Gp els χ f s) (χ s y)) lr g]
  exact sum_ext K _ _ (fun s => by rw [S_smul, S_int K Gp els (χ s) (m s) (C s) (A s) g]) lr

include can A reg hm hK in
/-- **Crosscaps with an arbitrary class function.** -/
theorem cross_class (κ : J → R) (Q : ∀ s y, sum K (fun a => χ s (Gp.mul (Gp.mul a a) y)) els = K.mul (κ s) (χ s y))
    (f : G → R) (hf : Cls Gp f) (k : Nat) (x : G) : K.mul (sum K (fun _ => K.one) els) (Cr K Gp els f k x)
      = sum K (fun s => K.mul (ft K Gp els χ f s) (K.mul (ipw K (κ s) k) (χ s x))) lr := by
  rw [← Cr_smul, Cr_congr K Gp els _ _ (fun y => (inversion K Gp els lr χ can d m A reg hm hK f hf y).symm) k,
    Cr_sum K Gp els (fun s y => K.mul (ft K Gp els χ f s) (χ s y)) lr k]
  exact sum_ext K _ _ (fun s => by rw [Cr_smul, Cr_int K Gp els (χ s) (κ s) (Q s) k]) lr

include can A reg hm hK in
/-- **Punctures with an arbitrary class function.** -/
theorem punct_class (f : G → R) (hf : Cls Gp f) (ts : List G) (x : G) : K.mul (sum K (fun _ => K.one) els) (Pu K Gp els f ts x)
      = sum K (fun s => K.mul (ft K Gp els χ f s) (K.mul (pv K (χ s) (m s) ts) (χ s x))) lr := by
  rw [← Pu_smul, Pu_congr K Gp els _ _ (fun y => (inversion K Gp els lr χ can d m A reg hm hK f hf y).symm) ts,
    Pu_sum K Gp els (fun s y => K.mul (ft K Gp els χ f s) (χ s y)) lr ts]
  exact sum_ext K _ _ (fun s => by rw [Pu_smul, Pu_int K Gp els (χ s) (m s) (A s) ts]) lr

end Main

/-- **S_3 without hypotheses: every class function with integer values is a combination of the three characters.** -/
theorem s3_inversion (f : Z3 × Bool → Int) (hf : Cls S3 f) (y : Z3 × Bool) :
    sum Zs (fun s => Zs.mul (ft Zs S3 eS3 cS3 f s) (cS3 s y)) [.z, .o, .t] = 6 * f y :=
  inversion Zs S3 eS3 [.z, .o, .t] cS3 (fun a b h => LibGaugeFS.cancel 6 a b (by decide) h) dS3 mS3 s3_A s3_reg
    (fun s => by cases s <;> decide) (fun z => by obtain ⟨a, b⟩ := z; cases a <;> cases b <;> rfl) f hf y

end LibGaugeFourier

#print axioms LibGaugeFourier.inversion
#print axioms LibGaugeFourier.parseval
#print axioms LibGaugeFourier.ft_unique
#print axioms LibGaugeFourier.genus_class
#print axioms LibGaugeFourier.cross_class
#print axioms LibGaugeFourier.punct_class
#print axioms LibGaugeFourier.s3_inversion

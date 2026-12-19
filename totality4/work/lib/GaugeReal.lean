/-
  lib/GaugeReal.lean — T46 shared library: the number of real characters equals the number of real conjugacy classes, by
  counting the pairs with a² b² = 1 in two ways: the Klein bottle (lib/GaugeTorus) and orbits (lib/Burnside).
    klein_word   (c a⁻¹)² a² = 1 exactly when a c a⁻¹ = c⁻¹
    flip_stab    when x⁻¹ = g x g⁻¹ for some g, the a with a x a⁻¹ = x⁻¹ are as many as the stabilizer of x
    klein_burn   #{(a, b) : a² b² = 1} = |G| (number of classes closed under inverses)
    num_real     Σ_s ν_s² = number of real classes
    real_check   spot check: cyclic group of order three and S_3
  The counting (klein_burn) holds for every finite group; num_real is for integer-valued characters, where a complete
  family of irreducible characters is automatically real.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.GaugeClass

namespace LibGaugeReal
open LibSum LibSemi LibGS LibLegSum LibGroupConv LibBurnside LibGaugeGenus LibGaugeCross LibGaugeDyck LibGaugeInt LibGaugeFS LibGaugeClass

variable {G : Type} (Gp : Grp G)

theorem eq_inv (x c : G) (h : Gp.mul x c = Gp.one) : x = Gp.inv c :=
  calc x = Gp.mul x (Gp.mul c (Gp.inv c)) := by rw [Gp.mul_inv, Gp.mul_one]
    _ = Gp.mul (Gp.mul x c) (Gp.inv c) := (Gp.assoc _ _ _).symm
    _ = Gp.inv c := by rw [h, Gp.one_mul]

theorem conj_one (a x : G) : (Gp.mul (Gp.mul a x) (Gp.inv a) = Gp.one → x = Gp.one) := fun h => by
  have e : Gp.mul a x = a := (eq_inv Gp _ _ h).trans (inv_inv Gp a)
  exact (canc Gp a x).symm.trans ((congrArg (Gp.mul (Gp.inv a)) e).trans (Gp.inv_mul a))

theorem word_conj (a c : G) : Gp.mul (Gp.mul a (Gp.mul (Gp.mul (Gp.mul c (Gp.inv a)) (Gp.mul c (Gp.inv a))) (Gp.mul (Gp.mul a a) Gp.one))) (Gp.inv a)
    = Gp.mul (Gp.mul (Gp.mul a c) (Gp.inv a)) c := by
  rw [Gp.mul_one]
  have e : Gp.mul (Gp.mul (Gp.mul c (Gp.inv a)) (Gp.mul c (Gp.inv a))) (Gp.mul a a) = Gp.mul (Gp.mul c (Gp.inv a)) (Gp.mul c a) := by
    rw [Gp.assoc (Gp.mul c (Gp.inv a)), Gp.assoc c (Gp.inv a) (Gp.mul a a), canc Gp]
  rw [e, ← Gp.assoc a, ← Gp.assoc a, Gp.assoc _ _ (Gp.inv a), Gp.assoc c a, Gp.mul_inv, Gp.mul_one]

/-- **The Klein bottle relation as a twisted conjugation.** -/
theorem klein_word (a c : G) :
    (Gp.mul (Gp.mul (Gp.mul c (Gp.inv a)) (Gp.mul c (Gp.inv a))) (Gp.mul (Gp.mul a a) Gp.one) = Gp.one → (cjA Gp).act a c = Gp.inv c) ∧
    ((cjA Gp).act a c = Gp.inv c → Gp.mul (Gp.mul (Gp.mul c (Gp.inv a)) (Gp.mul c (Gp.inv a))) (Gp.mul (Gp.mul a a) Gp.one) = Gp.one) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · refine eq_inv Gp _ c ?_
    refine (word_conj Gp a c).symm.trans ?_
    rw [h, Gp.mul_one, Gp.mul_inv]
  · refine conj_one Gp a _ ((word_conj Gp a c).trans ?_)
    exact (congrArg (fun z => Gp.mul z c) h).trans (Gp.inv_mul c)

variable [DecidableEq G]

/-- **Elements that invert x by conjugation.** -/
theorem flip_stab (els : List G) (hG : ∀ z, OneHot els z) (x g : G) (hg : Gp.inv x = (cjA Gp).act g x) :
    LibGS.S (fun a => ind (decide ((cjA Gp).act a x = Gp.inv x))) els = stabN Gp (cjA Gp) els x := by
  rw [← reindex Gp els hG g (fun a => ind (decide ((cjA Gp).act a x = Gp.inv x)))]
  refine S_ext (fun a => congrArg ind (decide_congr (fun h => ?_) (fun h => ?_))) els
  · have e : (cjA Gp).act g ((cjA Gp).act a x) = (cjA Gp).act g x := ((cjA Gp).act_mul g a x).symm.trans (h.trans hg)
    have e2 := congrArg ((cjA Gp).act (Gp.inv g)) e
    have u : ∀ z, (cjA Gp).act (Gp.inv g) ((cjA Gp).act g z) = z := fun z => by
      rw [← (cjA Gp).act_mul, Gp.inv_mul, (cjA Gp).act_one]
    exact (u _).symm.trans (e2.trans (u x))
  · exact ((cjA Gp).act_mul g a x).trans ((congrArg ((cjA Gp).act g) h).trans hg.symm)

/-- **Pairs with a² b² = 1 by orbits; r marks the classes closed under inverses.** -/
theorem klein_burn (orbs : List (List G)) (hG : ∀ z, OneHot (join orbs) z) (hK : ∀ z, OneHotK Zs (join orbs) z)
    (ho : ∀ O, O ∈ orbs → IsOrbit Gp (cjA Gp) O) (r : List G → Bool)
    (r1 : ∀ O, O ∈ orbs → r O = true → ∀ x, x ∈ O → ∃ g, Gp.inv x = (cjA Gp).act g x)
    (r0 : ∀ O, O ∈ orbs → r O = false → ∀ x, x ∈ O → ∀ g, (cjA Gp).act g x ≠ Gp.inv x) :
    Cr Zs Gp (join orbs) (dlt Zs Gp) 2 Gp.one = Int.ofNat (LibGS.S (fun O => ind (r O)) orbs * (join orbs).length) := by
  have e1 : Cr Zs Gp (join orbs) (dlt Zs Gp) 2 Gp.one
      = Int.ofNat (LibGS.S (fun a => LibGS.S (fun c => ind (decide ((cjA Gp).act a c = Gp.inv c))) (join orbs)) (join orbs)) := by
    rw [← cast_sum]
    show sum Zs (fun a => sum Zs (fun b => dlt Zs Gp (Gp.mul (Gp.mul b b) (Gp.mul (Gp.mul a a) Gp.one))) (join orbs)) (join orbs) = _
    refine sum_ext Zs _ _ (fun a => ?_) _
    rw [shr Zs Gp (join orbs) hK (Gp.inv a) (fun b => dlt Zs Gp (Gp.mul (Gp.mul b b) (Gp.mul (Gp.mul a a) Gp.one))), ← cast_sum]
    refine sum_ext Zs _ _ (fun c => ?_) _
    unfold dlt
    rw [decide_congr (klein_word Gp a c).1 (klein_word Gp a c).2]
    cases decide ((cjA Gp).act a c = Gp.inv c) <;> rfl
  rw [e1, S_swap, S_join, ← S_mul_const]
  refine congrArg Int.ofNat (sum_ext_mem natS _ _ orbs (fun O hO => ?_))
  cases e : r O with
  | true =>
    refine Eq.trans (sum_ext_mem natS _ (stabN Gp (cjA Gp) (join orbs)) O (fun x hx => ?_)) ?_
    · exact (r1 O hO e x hx).elim (fun g hg => flip_stab Gp (join orbs) hG x g hg)
    · exact (sum_stab_orbit Gp (cjA Gp) (join orbs) hG O (ho O hO)).trans (show _ = 1 * (join orbs).length by lib_nat)
  | false =>
    refine Eq.trans (sum_ext_mem natS _ (fun _ => 0) O (fun x hx => ?_)) ?_
    · refine Eq.trans (S_ext (fun a => congrArg ind (decide_eq_false (r0 O hO e x hx a))) _) ?_
      exact (S_const 0 _).trans (Nat.mul_zero _)
    · exact (S_const 0 _).trans ((Nat.mul_zero _).trans (show 0 = 0 * (join orbs).length by lib_nat))

/-- **Real characters and real classes.** -/
theorem num_real (orbs : List (List G)) (hG : ∀ z, OneHot (join orbs) z) (hK : ∀ z, OneHotK Zs (join orbs) z)
    (ho : ∀ O, O ∈ orbs → IsOrbit Gp (cjA Gp) O) (r : List G → Bool)
    (r1 : ∀ O, O ∈ orbs → r O = true → ∀ x, x ∈ O → ∃ g, Gp.inv x = (cjA Gp).act g x)
    (r0 : ∀ O, O ∈ orbs → r O = false → ∀ x, x ∈ O → ∀ g, (cjA Gp).act g x ≠ Gp.inv x)
    {J : Type} (lr : List J) (χ : J → G → Int) (d m ν : J → Int)
    (Q : ∀ s y, sum Zs (fun a => χ s (Gp.mul (Gp.mul a a) y)) (join orbs) = Zs.mul (ν s * m s) (χ s y))
    (reg : ∀ x, sum Zs (fun s => Zs.mul (d s) (χ s x)) lr = Zs.mul (sum Zs (fun _ => Zs.one) (join orbs)) (indK Zs (decide (x = Gp.one))))
    (hm : ∀ s, d s * m s = sum Zs (fun _ => Zs.one) (join orbs)) (hN : sum Zs (fun _ => Zs.one) (join orbs) ≠ 0)
    (h1 : ∀ s, χ s Gp.one = d s) :
    sum Zs (fun s => ν s * ν s * 1) lr = Int.ofNat (LibGS.S (fun O => ind (r O)) orbs) := by
  have e := (LibGaugeTorus.klein Gp (join orbs) lr χ d m ν Q reg hm hN h1).symm.trans (klein_burn Gp orbs hG hK ho r r1 r0)
  refine cancel _ _ _ hN (Eq.trans e ?_)
  rw [card (join orbs)]
  generalize LibGS.S (fun O => ind (r O)) orbs = u
  exact congrArg Int.ofNat (show u * (join orbs).length = (join orbs).length * u by lib_nat)

/-- The cyclic group of order three. -/
def C3 : Grp Z3 where
  mul := Z3.add
  inv := Z3.neg
  one := .z
  assoc := fun a b c => by cases a <;> cases b <;> cases c <;> rfl
  one_mul := fun a => by cases a <;> rfl
  mul_one := fun a => by cases a <;> rfl
  inv_mul := fun a => by cases a <;> rfl
  mul_inv := fun a => by cases a <;> rfl

/-- **Spot check: in the cyclic group of order three only the class of 1 is real, and there are 3 = 3 · 1 pairs;
in S_3 all three classes are real, 18 = 6 · 3 pairs.** -/
theorem real_check : Cr Zs C3 [.z, .o, .t] (dlt Zs C3) 2 C3.one = 3 ∧ Cr Zs S3 eS3 (dlt Zs S3) 2 S3.one = 6 * 3 := by decide

end LibGaugeReal

#print axioms LibGaugeReal.eq_inv
#print axioms LibGaugeReal.conj_one
#print axioms LibGaugeReal.word_conj
#print axioms LibGaugeReal.klein_word
#print axioms LibGaugeReal.flip_stab
#print axioms LibGaugeReal.klein_burn
#print axioms LibGaugeReal.num_real
#print axioms LibGaugeReal.real_check

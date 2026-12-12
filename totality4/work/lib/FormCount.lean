/-
  lib/FormCount.lean — T46 shared library (G1547d, two-form Hecke framework): the counting bijection of
  NormP0B.count_pi for an arbitrary pair of binary forms F, G and linear maps A (multiplication by π) and
  B (multiplication by π̄) with
      F ∘ A = p · G,   G ∘ B = p · F,   B ∘ A = p · id,   A ∘ B = p · id,   A linear,   G(kx, ky) = k² G(x, y).
    count_gen    #{(x, y) : F(x, y) = pn, p ∣ B(x, y)} = #{(a, b) : G(a, b) = n}     (boxes pn and n)
  Used with F = G = f₁ (π principal), and F = f₁, G = f₂ (π in the class of I) for discriminant −20.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.Root20

namespace LibFormCount
open LibMod LibGcd LibIntBox LibNormPiA

/-- the divisibility test p ∣ B(x, y) -/
def divB (Bm : Int → Int → Int × Int) (p : Nat) (x y : Int) : Bool := dB p (Bm x y).1 && dB p (Bm x y).2

theorem count_gen (F G : Int → Int → Int) (A Bm : Int → Int → Int × Int) {p : Nat} (hp0 : 0 < p) (n : Nat)
    (hFb : ∀ (m : Nat) x y, F x y = (m : Int) → x.natAbs ≤ m ∧ y.natAbs ≤ m)
    (hGb : ∀ (m : Nat) x y, G x y = (m : Int) → x.natAbs ≤ m ∧ y.natAbs ≤ m)
    (hFA : ∀ x y, F (A x y).1 (A x y).2 = (p : Int) * G x y)
    (hGB : ∀ x y, G (Bm x y).1 (Bm x y).2 = (p : Int) * F x y)
    (hBA1 : ∀ x y, (Bm (A x y).1 (A x y).2).1 = (p : Int) * x)
    (hBA2 : ∀ x y, (Bm (A x y).1 (A x y).2).2 = (p : Int) * y)
    (hAB1 : ∀ x y, (A (Bm x y).1 (Bm x y).2).1 = (p : Int) * x)
    (hAB2 : ∀ x y, (A (Bm x y).1 (Bm x y).2).2 = (p : Int) * y)
    (hA1 : ∀ k a b, (A (k * a) (k * b)).1 = k * (A a b).1)
    (hA2 : ∀ k a b, (A (k * a) (k * b)).2 = k * (A a b).2)
    (hGs : ∀ k a b, G (k * a) (k * b) = k * k * G a b) :
    CntZ (fun x y => ieq (F x y) ((p * n : Nat) : Int) && divB Bm p x y) (p * n)
      = CntZ (fun x y => ieq (G x y) (n : Int)) n := by
  have hpI := natCast_ne hp0
  symm
  refine count_bij_Z _ _ _ _ (fun x y => A x y)
    (fun x y => (dvI p (Bm x y).1, dvI p (Bm x y).2))
    (fun x y _ _ hP => ?_) (fun x y _ _ hQ => ?_)
  · have hn := eq_of_ieq hP
    have hN : F (A x y).1 (A x y).2 = ((p * n : Nat) : Int) := by
      rw [hFA, hn]; rfl
    have hb := hFb (p * n) _ _ hN
    refine ⟨hb.1, hb.2, ?_, ?_⟩
    · show (ieq (F _ _) _ && (dB p _ && dB p _)) = true
      rw [hN, ieq_self, hBA1, hBA2, dB_of hp0 ⟨x, rfl⟩, dB_of hp0 ⟨y, rfl⟩]; rfl
    · show (dvI p (Bm (A x y).1 (A x y).2).1, dvI p (Bm (A x y).1 (A x y).2).2) = (x, y)
      rw [hBA1, hBA2, dvI_mul hp0, dvI_mul hp0]
  · obtain ⟨hN, hpi⟩ := LibTwoSqPiQ.and_split hQ
    have hN' := eq_of_ieq hN
    obtain ⟨h1, h2⟩ := LibTwoSqPiQ.and_split hpi
    have a1 := idv_dvI hp0 (dB_true h1)
    have a2 := idv_dvI hp0 (dB_true h2)
    generalize dvI p (Bm x y).1 = a at a1 ⊢
    generalize dvI p (Bm x y).2 = b at a2 ⊢
    have hab : G a b = (n : Int) := by
      have e : (p : Int) * ((p : Int) * G a b) = (p : Int) * ((p : Int) * (n : Int)) := by
        rw [show (p : Int) * ((p : Int) * G a b) = G ((p : Int) * a) ((p : Int) * b) by rw [hGs]; lib_int,
          ← a1, ← a2, hGB, hN']
        rfl
      exact cancel_int hpI (cancel_int hpI e)
    have hb := hGb n _ _ hab
    refine ⟨hb.1, hb.2, by show ieq _ _ = true; rw [hab, ieq_self], ?_⟩
    have m1 : (A a b).1 = x := cancel_int hpI (by rw [← hA1, ← a1, ← a2, hAB1])
    have m2 : (A a b).2 = y := cancel_int hpI (by rw [← hA2, ← a1, ← a2, hAB2])
    show ((A a b).1, (A a b).2) = (x, y)
    rw [m1, m2]

end LibFormCount

#print axioms LibFormCount.count_gen

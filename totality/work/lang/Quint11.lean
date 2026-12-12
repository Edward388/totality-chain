/-
  lang/Quint11 — T49, cycle 759 (ℓ = 5 symbol project, step 11): **σ₂ on ℤ[ζ₅] and A = ph5(J² σ₂(J))**.
    sig2, sig2_mul, sig2_add, sig2_sum   σ₂ : ζ ↦ ζ² is a ring map of ℤ[ζ₅] (coordinates (a₀ − a₂, a₃ − a₂, a₁ − a₂, −a₂))
    sig2_chi                             σ₂(χ(x)) = χ(x)²
    sig2_J                               σ₂ J(χ, χ) = J(χ², χ²)
    JJ1, JJ2                             J(ψ, ψ) = ph5 J(χ, χ),  J(ψ², ψ²) = ph5 σ₂J(χ, χ)
    quint_A'                             A = J(ψ,ψ)J(ψ²,ψ)J(ψ³,ψ) = ph5(J² · σ₂ J),  J = J(χ, χ) ∈ ℤ[ζ₅]
  So the quintic residue criteria (Quint7–9) are statements about the single element J(χ, χ) of norm p (Quint5).
  Lean 4 core only, proofs by hand (lib_ring, lib_int), no axioms.
-/
import lang.Quint10

namespace Quint11

open FTAChain ZMod YMChain FiniteRecChain DetChain Frobenius CharSumGen

def sig2 (z : Int × Int × Int × Int) : Int × Int × Int × Int := (z.1 + -z.2.2.1, z.2.2.2 + -z.2.2.1, z.2.1 + -z.2.2.1, -z.2.2.1)

theorem sig2_mul : ∀ x y : Int × Int × Int × Int, sig2 ((Cyclo5.cyc5 LibInt.intR).mul x y) = (Cyclo5.cyc5 LibInt.intR).mul (sig2 x) (sig2 y)
  | (a0, a1, a2, a3), (b0, b1, b2, b3) => by
    apply Prod.ext
    · show ((((a0 * b0) + (-(((a1 * b3) + (a2 * b2)) + (a3 * b1)))) + ((a2 * b3) + (a3 * b2))) + (-((((a0 * b2) + (a1 * b1)) + (a2 * b0)) + (-(((a1 * b3) + (a2 * b2)) + (a3 * b1)))))) = ((((a0 + (-a2)) * (b0 + (-b2))) + (-((((a3 + (-a2)) * (-b2)) + ((a1 + (-a2)) * (b1 + (-b2)))) + ((-a2) * (b3 + (-b2)))))) + (((a1 + (-a2)) * (-b2)) + ((-a2) * (b1 + (-b2)))))
      lib_int
    apply Prod.ext
    · show ((((((a0 * b3) + (a1 * b2)) + (a2 * b1)) + (a3 * b0)) + (-(((a1 * b3) + (a2 * b2)) + (a3 * b1)))) + (-((((a0 * b2) + (a1 * b1)) + (a2 * b0)) + (-(((a1 * b3) + (a2 * b2)) + (a3 * b1)))))) = (((((a0 + (-a2)) * (b3 + (-b2))) + ((a3 + (-a2)) * (b0 + (-b2)))) + (-((((a3 + (-a2)) * (-b2)) + ((a1 + (-a2)) * (b1 + (-b2)))) + ((-a2) * (b3 + (-b2)))))) + ((-a2) * (-b2)))
      lib_int
    apply Prod.ext
    · show (((((a0 * b1) + (a1 * b0)) + (-(((a1 * b3) + (a2 * b2)) + (a3 * b1)))) + (a3 * b3)) + (-((((a0 * b2) + (a1 * b1)) + (a2 * b0)) + (-(((a1 * b3) + (a2 * b2)) + (a3 * b1)))))) = (((((a0 + (-a2)) * (b1 + (-b2))) + ((a3 + (-a2)) * (b3 + (-b2)))) + ((a1 + (-a2)) * (b0 + (-b2)))) + (-((((a3 + (-a2)) * (-b2)) + ((a1 + (-a2)) * (b1 + (-b2)))) + ((-a2) * (b3 + (-b2))))))
      lib_int
    · show (-((((a0 * b2) + (a1 * b1)) + (a2 * b0)) + (-(((a1 * b3) + (a2 * b2)) + (a3 * b1))))) = ((((((a0 + (-a2)) * (-b2)) + ((a3 + (-a2)) * (b1 + (-b2)))) + ((a1 + (-a2)) * (b3 + (-b2)))) + ((-a2) * (b0 + (-b2)))) + (-((((a3 + (-a2)) * (-b2)) + ((a1 + (-a2)) * (b1 + (-b2)))) + ((-a2) * (b3 + (-b2))))))
      lib_int

theorem sig2_add : ∀ x y : Int × Int × Int × Int, sig2 ((Cyclo5.cyc5 LibInt.intR).add x y) = (Cyclo5.cyc5 LibInt.intR).add (sig2 x) (sig2 y)
  | (a0, a1, a2, a3), (b0, b1, b2, b3) => by
    apply Prod.ext
    · show ((a0 + b0) + (-(a2 + b2))) = ((a0 + (-a2)) + (b0 + (-b2)))
      lib_int
    apply Prod.ext
    · show ((a3 + b3) + (-(a2 + b2))) = ((a3 + (-a2)) + (b3 + (-b2)))
      lib_int
    apply Prod.ext
    · show ((a1 + b1) + (-(a2 + b2))) = ((a1 + (-a2)) + (b1 + (-b2)))
      lib_int
    · show (-(a2 + b2)) = ((-a2) + (-b2))
      lib_int

theorem sig2_sum {A' : Type} (f : A' → Int × Int × Int × Int) : ∀ l : List A', sig2 (sumK (Cyclo5.cyc5 LibInt.intR) f l) = sumK (Cyclo5.cyc5 LibInt.intR) (fun a => sig2 (f a)) l
  | [] => rfl
  | a :: l => by
    show sig2 ((Cyclo5.cyc5 LibInt.intR).add (f a) (sumK (Cyclo5.cyc5 LibInt.intR) f l)) = (Cyclo5.cyc5 LibInt.intR).add (sig2 (f a)) (sumK (Cyclo5.cyc5 LibInt.intR) (fun a => sig2 (f a)) l)
    rw [sig2_add, sig2_sum f l]

variable (n : Nat)

theorem sig2_chi (hpr : ∀ d, Dv d (2 * (5 * n + 4) + 1 + 1 + 1) → d = 1 ∨ d = 2 * (5 * n + 4) + 1 + 1 + 1) (w : Zp (2 * (5 * n + 4) + 1 + 1)) (hw1 : w ≠ (ring (2 * (5 * n + 4) + 1 + 1)).one) (hw5 : (ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul w w) w) w) w = (ring (2 * (5 * n + 4) + 1 + 1)).one) (x : Zp (2 * (5 * n + 4) + 1 + 1)) : sig2 ((Quint4.chi5 n w) x) = (CharSumGen.psp (Cyclo5.cyc5 LibInt.intR) (2 * (5 * n + 4)) (Quint4.chi5 n w) 2) x := by
  unfold CharSumGen.psp
  by_cases hx : x = (ring (2 * (5 * n + 4) + 1 + 1)).zero
  · rw [hx, Quint4.chi5_zero]; rfl
  match Quint4.exists_i n hpr w hw1 hw5 x hx with
  | ⟨i, hi, ei⟩ =>
    rw [Quint4.val_of n hpr w hw1 hw5 x hx i hi ei]
    match i, hi with
    | 0, _ => rfl
    | 1, _ => rfl
    | 2, _ => rfl
    | 3, _ => rfl
    | 4, _ => rfl
    | k + 5, hk => exact absurd hk (fun h => Nat.lt_irrefl 5 (Nat.lt_of_le_of_lt (Nat.le_add_left 5 k) h))

theorem sig2_J (hpr : ∀ d, Dv d (2 * (5 * n + 4) + 1 + 1 + 1) → d = 1 ∨ d = 2 * (5 * n + 4) + 1 + 1 + 1) (w : Zp (2 * (5 * n + 4) + 1 + 1)) (hw1 : w ≠ (ring (2 * (5 * n + 4) + 1 + 1)).one) (hw5 : (ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul w w) w) w) w = (ring (2 * (5 * n + 4) + 1 + 1)).one) : sig2 (CharSumGen.J2 (Cyclo5.cyc5 LibInt.intR) (2 * (5 * n + 4)) (Quint4.chi5 n w) (Quint4.chi5 n w)) = (CharSumGen.J2 (Cyclo5.cyc5 LibInt.intR) (2 * (5 * n + 4)) (CharSumGen.psp (Cyclo5.cyc5 LibInt.intR) (2 * (5 * n + 4)) (Quint4.chi5 n w) 2) (CharSumGen.psp (Cyclo5.cyc5 LibInt.intR) (2 * (5 * n + 4)) (Quint4.chi5 n w) 2)) := by
  unfold CharSumGen.J2; rw [sig2_sum]
  exact sumK_ext (Cyclo5.cyc5 LibInt.intR) _ _ (fun t => by rw [sig2_mul, sig2_chi n hpr w hw1 hw5, sig2_chi n hpr w hw1 hw5]) _

variable {R : Type} (T : CRing R)

theorem JJ1 (w : Zp (2 * (5 * n + 4) + 1 + 1)) : (CharSumGen.J2 (Cyclo5.cyc5 T) (2 * (5 * n + 4)) (Quint6.psi n T w) (Quint6.psi n T w)) = Quint6.ph5 T (CharSumGen.J2 (Cyclo5.cyc5 LibInt.intR) (2 * (5 * n + 4)) (Quint4.chi5 n w) (Quint4.chi5 n w)) := by
  unfold CharSumGen.J2; rw [Quint6.ph5_sum]
  exact sumK_ext (Cyclo5.cyc5 T) _ _ (fun t => (Quint6.ph5_mul T _ _).symm) _

theorem JJ2 (hpr : ∀ d, Dv d (2 * (5 * n + 4) + 1 + 1 + 1) → d = 1 ∨ d = 2 * (5 * n + 4) + 1 + 1 + 1) (w : Zp (2 * (5 * n + 4) + 1 + 1)) (hw1 : w ≠ (ring (2 * (5 * n + 4) + 1 + 1)).one) (hw5 : (ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul w w) w) w) w = (ring (2 * (5 * n + 4) + 1 + 1)).one) : (CharSumGen.J2 (Cyclo5.cyc5 T) (2 * (5 * n + 4)) (CharSumGen.psp (Cyclo5.cyc5 T) (2 * (5 * n + 4)) (Quint6.psi n T w) 2) (CharSumGen.psp (Cyclo5.cyc5 T) (2 * (5 * n + 4)) (Quint6.psi n T w) 2)) = Quint6.ph5 T (sig2 (CharSumGen.J2 (Cyclo5.cyc5 LibInt.intR) (2 * (5 * n + 4)) (Quint4.chi5 n w) (Quint4.chi5 n w))) := by
  rw [sig2_J n hpr w hw1 hw5]
  unfold CharSumGen.J2; rw [Quint6.ph5_sum]
  exact sumK_ext (Cyclo5.cyc5 T) _ _ (fun t => by unfold CharSumGen.psp; rw [Quint6.ph5_mul, ← Quint6.ph5_pow, ← Quint6.ph5_pow]; rfl) _

/-- **A = ph5(J² σ₂J)**, J = J(χ, χ) ∈ ℤ[ζ₅]. -/
theorem quint_A' (hpr : ∀ d, Dv d (2 * (5 * n + 4) + 1 + 1 + 1) → d = 1 ∨ d = 2 * (5 * n + 4) + 1 + 1 + 1) (w : Zp (2 * (5 * n + 4) + 1 + 1)) (hw1 : w ≠ (ring (2 * (5 * n + 4) + 1 + 1)).one) (hw5 : (ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul w w) w) w) w = (ring (2 * (5 * n + 4) + 1 + 1)).one) : CharSumGen.jpr (Cyclo5.cyc5 T) (2 * (5 * n + 4)) (Quint6.psi n T w) 3 = Quint6.ph5 T ((Cyclo5.cyc5 LibInt.intR).mul ((Cyclo5.cyc5 LibInt.intR).mul (CharSumGen.J2 (Cyclo5.cyc5 LibInt.intR) (2 * (5 * n + 4)) (Quint4.chi5 n w) (Quint4.chi5 n w)) (CharSumGen.J2 (Cyclo5.cyc5 LibInt.intR) (2 * (5 * n + 4)) (Quint4.chi5 n w) (Quint4.chi5 n w))) (sig2 (CharSumGen.J2 (Cyclo5.cyc5 LibInt.intR) (2 * (5 * n + 4)) (Quint4.chi5 n w) (Quint4.chi5 n w)))) := by
  rw [Quint10.quint_A n T hpr w hw1 hw5, JJ1 n T w, JJ2 n T hpr w hw1 hw5, Quint6.ph5_mul, Quint6.ph5_mul]

end Quint11

#print axioms Quint11.sig2_mul
#print axioms Quint11.sig2_add
#print axioms Quint11.sig2_sum
#print axioms Quint11.sig2_chi
#print axioms Quint11.sig2_J
#print axioms Quint11.JJ1
#print axioms Quint11.JJ2
#print axioms Quint11.quint_A'

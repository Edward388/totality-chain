/-
  lib/DirTwist.lean — T46 shared library, cycle 776 (G698, G699): global twist L(χ ⊗ π).

    mult_mul       f, g multiplicative ⇒ f·g multiplicative
    CMult χ        completely multiplicative (χ(1) = 1, χ(ab) = χ(a)χ(b));  cmult_mult, cmult_pow (χ(p^k) = χ(p)^k)
    twist_euler    a_A(p^j) = [X^j]det(I − X·ιA_p)⁻¹, g(p^j) = [X^j]det(I − X·ι(χ(p)A_p))⁻¹, f, g multiplicative
                   ⇒ g = χ·a_A  (all n > 0)
  Lean 4 core only, no axioms.
-/
import lib.DirInverse

namespace LibDirTwist
open DetChain LibRing LibNewton LibTPoly LibTPInv LibTPDirichlet LibPrimePow

variable {R : Type} (K : CRing R)

theorem mult_mul (f g : Nat → R) (hf : LibDirConv.Mult K f) (hg : LibDirConv.Mult K g) :
    LibDirConv.Mult K (fun n => K.mul (f n) (g n)) := by
  intro a b ha hb hc
  show K.mul (f (a * b)) (g (a * b)) = K.mul (K.mul (f a) (g a)) (K.mul (f b) (g b))
  rw [hf a b ha hb hc, hg a b ha hb hc]
  generalize f a = x; generalize f b = y; generalize g a = u; generalize g b = v; lib_ring

def CMult (χ : Nat → R) : Prop := χ 1 = K.one ∧ ∀ a b, χ (a * b) = K.mul (χ a) (χ b)

theorem cmult_mult (χ : Nat → R) (h : CMult K χ) : LibDirConv.Mult K χ := fun a b _ _ _ => h.2 a b

theorem cmult_pow (χ : Nat → R) (h : CMult K χ) (p : Nat) : ∀ k, χ (p ^ k) = pw K (χ p) k
  | 0 => h.1
  | k + 1 => by show χ (p ^ k * p) = K.mul (pw K (χ p) k) (χ p); rw [h.2, cmult_pow χ h p k]

/-- **Global twist: a_{χ(p)A_p} = χ·a_A.** -/
theorem twist_euler (n : Nat) (Ap : Nat → Nat → Nat → R) (χ f g : Nat → R) (hχ : CMult K χ)
    (hf : LibDirConv.Mult K f) (hg : LibDirConv.Mult K g)
    (hfl : ∀ p j, Prime p → f (p ^ j) = coeff K j (tinv K j (Dm K j n (Ap p))) j)
    (hgl : ∀ p j, Prime p → g (p ^ j) = coeff K j (tinv K j (Dm K j n (fun a b => K.mul (χ p) (Ap p a b)))) j) :
    ∀ x, 0 < x → g x = K.mul (χ x) (f x) := fun x hx =>
  LibMultUnique.mult_unique K g (fun x => K.mul (χ x) (f x)) hg (mult_mul K χ f (cmult_mult K χ hχ) hf)
    (fun p k hp => by
      rw [hgl p k hp, LibTPTwist.coeff_inv_twist K (χ p) k n k (Nat.le_refl k) (Ap p), cmult_pow K χ hχ p k, hfl p k hp])
    x x (Nat.le_refl x) hx

end LibDirTwist

#print axioms LibDirTwist.mult_mul
#print axioms LibDirTwist.twist_euler

#print axioms LibDirTwist.cmult_mult
#print axioms LibDirTwist.cmult_pow

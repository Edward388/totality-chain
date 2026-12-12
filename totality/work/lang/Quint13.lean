/-
  lang/Quint13 — T49, cycle 761 (ℓ = 5 symbol project, step 13): **the split case q ≡ 1 (mod 5) in symbol form**.
  For u ∈ T with 1 + u + u² + u³ + u⁴ = 0 (T any commutative ring), ev_u(a₀ + a₁ζ + a₂ζ² + a₃ζ³) = a₀ + a₁u + a₂u² + a₃u³ is a ring
  map T[ζ₅] → T (ev_mul: generated certificate (Π − ev) = Q·Φ₅(u)), ev_u ∘ σ₂ = ev_(u²), ev_u ∘ conj = ev_(u⁴). On Quint12.quint_J_split
  (q = 5(m + 1) + 1, u ∈ 𝔽_q a root of Φ₅, i.e. a prime π | q of ℤ[ζ₅]) with p = J·conj(J) (Quint5):
      quint_sym_split    ev_u ψ(q⁻¹) = (J(u)³ · J(u²) · J(u⁴))^((q−1)/5)       in 𝔽_q,
  i.e. χ̄_p(q) ≡ (J/π)₅³ (J/π₂)₅ (J/π₄)₅ with (X/π_k)₅ = X(u^k)^((q−1)/5), J = J(χ, χ).
  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import lang.Quint12

namespace Quint13

open FTAChain ZMod YMChain FiniteRecChain DetChain Frobenius
open LibRing (castZ castN)

section Gen
variable {R : Type} (T : CRing R) (u : R)

def ev (v : R) (x : R × R × R × R) : R := (T.add (T.add (T.add x.1 (T.mul x.2.1 v)) (T.mul x.2.2.1 (T.mul v v))) (T.mul x.2.2.2 (T.mul (T.mul v v) v)))

theorem ev_add (v : R) : ∀ x y : R × R × R × R, ev T v ((Cyclo5.cyc5 T).add x y) = T.add (ev T v x) (ev T v y)
  | (a0, a1, a2, a3), (b0, b1, b2, b3) => by
    show (T.add (T.add (T.add (T.add a0 b0) (T.mul (T.add a1 b1) v)) (T.mul (T.add a2 b2) (T.mul v v))) (T.mul (T.add a3 b3) (T.mul (T.mul v v) v))) = T.add (T.add (T.add (T.add a0 (T.mul a1 v)) (T.mul a2 (T.mul v v))) (T.mul a3 (T.mul (T.mul v v) v))) (T.add (T.add (T.add b0 (T.mul b1 v)) (T.mul b2 (T.mul v v))) (T.mul b3 (T.mul (T.mul v v) v)))
    lib_ring

theorem ev_mul (hu : (T.add (T.add (T.add (T.add T.one u) (T.mul u u)) (T.mul (T.mul u u) u)) (T.mul (T.mul (T.mul u u) u) u)) = T.zero) : ∀ x y : R × R × R × R, ev T u ((Cyclo5.cyc5 T).mul x y) = T.mul (ev T u x) (ev T u y)
  | (a0, a1, a2, a3), (b0, b1, b2, b3) => by
    show (T.add (T.add (T.add (T.add (T.add (T.mul a0 b0) (T.neg (T.add (T.add (T.mul a1 b3) (T.mul a2 b2)) (T.mul a3 b1)))) (T.add (T.mul a2 b3) (T.mul a3 b2))) (T.mul (T.add (T.add (T.add (T.mul a0 b1) (T.mul a1 b0)) (T.neg (T.add (T.add (T.mul a1 b3) (T.mul a2 b2)) (T.mul a3 b1)))) (T.mul a3 b3)) u)) (T.mul (T.add (T.add (T.add (T.mul a0 b2) (T.mul a1 b1)) (T.mul a2 b0)) (T.neg (T.add (T.add (T.mul a1 b3) (T.mul a2 b2)) (T.mul a3 b1)))) (T.mul u u))) (T.mul (T.add (T.add (T.add (T.add (T.mul a0 b3) (T.mul a1 b2)) (T.mul a2 b1)) (T.mul a3 b0)) (T.neg (T.add (T.add (T.mul a1 b3) (T.mul a2 b2)) (T.mul a3 b1)))) (T.mul (T.mul u u) u))) = T.mul (T.add (T.add (T.add a0 (T.mul a1 u)) (T.mul a2 (T.mul u u))) (T.mul a3 (T.mul (T.mul u u) u))) (T.add (T.add (T.add b0 (T.mul b1 u)) (T.mul b2 (T.mul u u))) (T.mul b3 (T.mul (T.mul u u) u)))
    calc (T.add (T.add (T.add (T.add (T.add (T.mul a0 b0) (T.neg (T.add (T.add (T.mul a1 b3) (T.mul a2 b2)) (T.mul a3 b1)))) (T.add (T.mul a2 b3) (T.mul a3 b2))) (T.mul (T.add (T.add (T.add (T.mul a0 b1) (T.mul a1 b0)) (T.neg (T.add (T.add (T.mul a1 b3) (T.mul a2 b2)) (T.mul a3 b1)))) (T.mul a3 b3)) u)) (T.mul (T.add (T.add (T.add (T.mul a0 b2) (T.mul a1 b1)) (T.mul a2 b0)) (T.neg (T.add (T.add (T.mul a1 b3) (T.mul a2 b2)) (T.mul a3 b1)))) (T.mul u u))) (T.mul (T.add (T.add (T.add (T.add (T.mul a0 b3) (T.mul a1 b2)) (T.mul a2 b1)) (T.mul a3 b0)) (T.neg (T.add (T.add (T.mul a1 b3) (T.mul a2 b2)) (T.mul a3 b1)))) (T.mul (T.mul u u) u))) = T.add (T.mul (T.add (T.add (T.add a0 (T.mul a1 u)) (T.mul a2 (T.mul u u))) (T.mul a3 (T.mul (T.mul u u) u))) (T.add (T.add (T.add b0 (T.mul b1 u)) (T.mul b2 (T.mul u u))) (T.mul b3 (T.mul (T.mul u u) u)))) (T.neg (T.mul (T.add (T.add (T.add (T.add (T.add (T.add (T.add (T.add (T.mul a1 b3) (T.mul a2 b2)) (T.mul a3 b1)) (T.neg (T.mul a2 b3))) (T.neg (T.mul a3 b2))) (T.mul (T.mul a2 b3) u)) (T.mul (T.mul a3 b2) u)) (T.neg (T.mul (T.mul a3 b3) u))) (T.mul (T.mul a3 b3) (T.mul u u))) (T.add (T.add (T.add (T.add T.one u) (T.mul u u)) (T.mul (T.mul u u) u)) (T.mul (T.mul (T.mul u u) u) u)))) := by lib_ring
      _ = T.mul (T.add (T.add (T.add a0 (T.mul a1 u)) (T.mul a2 (T.mul u u))) (T.mul a3 (T.mul (T.mul u u) u))) (T.add (T.add (T.add b0 (T.mul b1 u)) (T.mul b2 (T.mul u u))) (T.mul b3 (T.mul (T.mul u u) u))) := by rw [hu]; lib_ring

theorem ev_one (v : R) : ev T v (Cyclo5.cyc5 T).one = T.one := by
  show (T.add (T.add (T.add T.one (T.mul T.zero v)) (T.mul T.zero (T.mul v v))) (T.mul T.zero (T.mul (T.mul v v) v))) = T.one
  lib_ring

theorem ev_pow (hu : (T.add (T.add (T.add (T.add T.one u) (T.mul u u)) (T.mul (T.mul u u) u)) (T.mul (T.mul (T.mul u u) u) u)) = T.zero) (x : R × R × R × R) : ∀ k, ev T u (pw (Cyclo5.cyc5 T) x k) = pw T (ev T u x) k
  | 0 => ev_one T u
  | k + 1 => by
    show ev T u ((Cyclo5.cyc5 T).mul (pw (Cyclo5.cyc5 T) x k) x) = T.mul (pw T (ev T u x) k) (ev T u x)
    rw [ev_mul T u hu, ev_pow hu x k]

theorem evph_mul (hu : (T.add (T.add (T.add (T.add T.one u) (T.mul u u)) (T.mul (T.mul u u) u)) (T.mul (T.mul (T.mul u u) u) u)) = T.zero) (a b : Int × Int × Int × Int) :
    ev T u (Quint6.ph5 T ((Cyclo5.cyc5 LibInt.intR).mul a b)) = T.mul (ev T u (Quint6.ph5 T a)) (ev T u (Quint6.ph5 T b)) := by
  rw [Quint6.ph5_mul, ev_mul T u hu]

theorem aux_sig2 (hu : (T.add (T.add (T.add (T.add T.one u) (T.mul u u)) (T.mul (T.mul u u) u)) (T.mul (T.mul (T.mul u u) u) u)) = T.zero) (c0 c1 c2 c3 : R) : (T.add (T.add (T.add (T.add c0 (T.neg c2)) (T.mul (T.add c3 (T.neg c2)) u)) (T.mul (T.add c1 (T.neg c2)) (T.mul u u))) (T.mul (T.neg c2) (T.mul (T.mul u u) u))) = (T.add (T.add (T.add c0 (T.mul c1 (T.mul u u))) (T.mul c2 (T.mul (T.mul u u) (T.mul u u)))) (T.mul c3 (T.mul (T.mul (T.mul u u) (T.mul u u)) (T.mul u u)))) := by
  calc (T.add (T.add (T.add (T.add c0 (T.neg c2)) (T.mul (T.add c3 (T.neg c2)) u)) (T.mul (T.add c1 (T.neg c2)) (T.mul u u))) (T.mul (T.neg c2) (T.mul (T.mul u u) u))) = T.add (T.add (T.add (T.add c0 (T.mul c1 (T.mul u u))) (T.mul c2 (T.mul (T.mul u u) (T.mul u u)))) (T.mul c3 (T.mul (T.mul (T.mul u u) (T.mul u u)) (T.mul u u)))) (T.neg (T.mul (T.add (T.add c2 (T.neg (T.mul c3 u))) (T.mul c3 (T.mul u u))) (T.add (T.add (T.add (T.add T.one u) (T.mul u u)) (T.mul (T.mul u u) u)) (T.mul (T.mul (T.mul u u) u) u)))) := by lib_ring
    _ = (T.add (T.add (T.add c0 (T.mul c1 (T.mul u u))) (T.mul c2 (T.mul (T.mul u u) (T.mul u u)))) (T.mul c3 (T.mul (T.mul (T.mul u u) (T.mul u u)) (T.mul u u)))) := by rw [hu]; lib_ring

theorem aux_conj (hu : (T.add (T.add (T.add (T.add T.one u) (T.mul u u)) (T.mul (T.mul u u) u)) (T.mul (T.mul (T.mul u u) u) u)) = T.zero) (c0 c1 c2 c3 : R) : (T.add (T.add (T.add (T.add c0 (T.neg c1)) (T.mul (T.neg c1) u)) (T.mul (T.add c3 (T.neg c1)) (T.mul u u))) (T.mul (T.add c2 (T.neg c1)) (T.mul (T.mul u u) u))) = (T.add (T.add (T.add c0 (T.mul c1 (T.mul (T.mul (T.mul u u) u) u))) (T.mul c2 (T.mul (T.mul (T.mul (T.mul u u) u) u) (T.mul (T.mul (T.mul u u) u) u)))) (T.mul c3 (T.mul (T.mul (T.mul (T.mul (T.mul u u) u) u) (T.mul (T.mul (T.mul u u) u) u)) (T.mul (T.mul (T.mul u u) u) u)))) := by
  calc (T.add (T.add (T.add (T.add c0 (T.neg c1)) (T.mul (T.neg c1) u)) (T.mul (T.add c3 (T.neg c1)) (T.mul u u))) (T.mul (T.add c2 (T.neg c1)) (T.mul (T.mul u u) u))) = T.add (T.add (T.add (T.add c0 (T.mul c1 (T.mul (T.mul (T.mul u u) u) u))) (T.mul c2 (T.mul (T.mul (T.mul (T.mul u u) u) u) (T.mul (T.mul (T.mul u u) u) u)))) (T.mul c3 (T.mul (T.mul (T.mul (T.mul (T.mul u u) u) u) (T.mul (T.mul (T.mul u u) u) u)) (T.mul (T.mul (T.mul u u) u) u)))) (T.neg (T.mul (T.add (T.add (T.add (T.add (T.add (T.add c1 (T.neg (T.mul c3 (T.mul u u)))) (T.mul c3 (T.mul (T.mul u u) u))) (T.neg (T.mul c2 (T.mul (T.mul u u) u)))) (T.mul c2 (T.mul (T.mul (T.mul u u) u) u))) (T.neg (T.mul c3 (T.mul (T.mul (T.mul (T.mul (T.mul (T.mul u u) u) u) u) u) u)))) (T.mul c3 (T.mul (T.mul (T.mul (T.mul (T.mul (T.mul (T.mul u u) u) u) u) u) u) u))) (T.add (T.add (T.add (T.add T.one u) (T.mul u u)) (T.mul (T.mul u u) u)) (T.mul (T.mul (T.mul u u) u) u)))) := by lib_ring
    _ = (T.add (T.add (T.add c0 (T.mul c1 (T.mul (T.mul (T.mul u u) u) u))) (T.mul c2 (T.mul (T.mul (T.mul (T.mul u u) u) u) (T.mul (T.mul (T.mul u u) u) u)))) (T.mul c3 (T.mul (T.mul (T.mul (T.mul (T.mul u u) u) u) (T.mul (T.mul (T.mul u u) u) u)) (T.mul (T.mul (T.mul u u) u) u)))) := by rw [hu]; lib_ring

theorem ev_sig2 (hu : (T.add (T.add (T.add (T.add T.one u) (T.mul u u)) (T.mul (T.mul u u) u)) (T.mul (T.mul (T.mul u u) u) u)) = T.zero) : ∀ z : Int × Int × Int × Int, ev T u (Quint6.ph5 T (Quint11.sig2 z)) = ev T (T.mul u u) (Quint6.ph5 T z)
  | (a0, a1, a2, a3) => by
    show (T.add (T.add (T.add (castZ T (a0 + -a2)) (T.mul (castZ T (a3 + -a2)) u)) (T.mul (castZ T (a1 + -a2)) (T.mul u u))) (T.mul (castZ T (-a2)) (T.mul (T.mul u u) u))) = (T.add (T.add (T.add (castZ T a0) (T.mul (castZ T a1) (T.mul u u))) (T.mul (castZ T a2) (T.mul (T.mul u u) (T.mul u u)))) (T.mul (castZ T a3) (T.mul (T.mul (T.mul u u) (T.mul u u)) (T.mul u u))))
    repeat (first | rw [IntCast.castZ_add] | rw [HasseDavenport.castZ_neg] | rw [HasseDavenport.castZ_mul])
    exact aux_sig2 T u hu _ _ _ _

theorem ev_conj (hu : (T.add (T.add (T.add (T.add T.one u) (T.mul u u)) (T.mul (T.mul u u) u)) (T.mul (T.mul (T.mul u u) u) u)) = T.zero) : ∀ z : Int × Int × Int × Int, ev T u (Quint6.ph5 T (Quint5.conj5 z)) = ev T (T.mul (T.mul (T.mul u u) u) u) (Quint6.ph5 T z)
  | (a0, a1, a2, a3) => by
    show (T.add (T.add (T.add (castZ T (a0 + -a1)) (T.mul (castZ T (-a1)) u)) (T.mul (castZ T (a3 + -a1)) (T.mul u u))) (T.mul (castZ T (a2 + -a1)) (T.mul (T.mul u u) u))) = (T.add (T.add (T.add (castZ T a0) (T.mul (castZ T a1) (T.mul (T.mul (T.mul u u) u) u))) (T.mul (castZ T a2) (T.mul (T.mul (T.mul (T.mul u u) u) u) (T.mul (T.mul (T.mul u u) u) u)))) (T.mul (castZ T a3) (T.mul (T.mul (T.mul (T.mul (T.mul u u) u) u) (T.mul (T.mul (T.mul u u) u) u)) (T.mul (T.mul (T.mul u u) u) u))))
    repeat (first | rw [IntCast.castZ_add] | rw [HasseDavenport.castZ_neg] | rw [HasseDavenport.castZ_mul])
    exact aux_conj T u hu _ _ _ _
end Gen

variable (n m : Nat)

theorem Pp_eq (hpr : ∀ d, Dv d (2 * (5 * n + 4) + 1 + 1 + 1) → d = 1 ∨ d = 2 * (5 * n + 4) + 1 + 1 + 1) (w : Zp (2 * (5 * n + 4) + 1 + 1)) (hw1 : w ≠ (ring (2 * (5 * n + 4) + 1 + 1)).one) (hw5 : (ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul w w) w) w) w = (ring (2 * (5 * n + 4) + 1 + 1)).one) {R : Type} (T : CRing R) : CharSumGen.Pp (Cyclo5.cyc5 T) (2 * (5 * n + 4)) = Quint6.ph5 T ((Cyclo5.cyc5 LibInt.intR).mul (CharSumGen.J2 (Cyclo5.cyc5 LibInt.intR) (2 * (5 * n + 4)) (Quint4.chi5 n w) (Quint4.chi5 n w)) (Quint5.conj5 (CharSumGen.J2 (Cyclo5.cyc5 LibInt.intR) (2 * (5 * n + 4)) (Quint4.chi5 n w) (Quint4.chi5 n w)))) := by
  have h1 : CharSumGen.Pp (Cyclo5.cyc5 T) (2 * (5 * n + 4)) = Quint6.ph5 T (CharSumGen.Pp (Cyclo5.cyc5 LibInt.intR) (2 * (5 * n + 4))) := by
    unfold CharSumGen.Pp; rw [Quint6.ph5_sum]
    exact sumK_ext (Cyclo5.cyc5 T) _ _ (fun _ => (Quint6.ph5_one T).symm) _
  have h2 : CharSumGen.Pp (Cyclo5.cyc5 LibInt.intR) (2 * (5 * n + 4)) = (Int.ofNat (2 * (5 * n + 4) + 1 + 1 + 1), 0, 0, 0) := Quint5.sum_one5 n _
  have h3 : (Cyclo5.cyc5 LibInt.intR).mul (CharSumGen.J2 (Cyclo5.cyc5 LibInt.intR) (2 * (5 * n + 4)) (Quint4.chi5 n w) (Quint4.chi5 n w)) (Quint5.conj5 (CharSumGen.J2 (Cyclo5.cyc5 LibInt.intR) (2 * (5 * n + 4)) (Quint4.chi5 n w) (Quint4.chi5 n w))) = (Int.ofNat (2 * (5 * n + 4) + 1 + 1 + 1), 0, 0, 0) := Quint5.quint_norm n hpr w hw1 hw5
  rw [h1, h2, h3]

/-- **Split case q ≡ 1 (mod 5) in symbol form**: ev_u ψ(q⁻¹) = (J(u)³ J(u²) J(u⁴))^((q−1)/5) in 𝔽_q, J = J(χ, χ). -/
theorem quint_sym_split (hpr : ∀ d, Dv d (2 * (5 * n + 4) + 1 + 1 + 1) → d = 1 ∨ d = 2 * (5 * n + 4) + 1 + 1 + 1) (w : Zp (2 * (5 * n + 4) + 1 + 1)) (hw1 : w ≠ (ring (2 * (5 * n + 4) + 1 + 1)).one) (hw5 : (ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul ((ring (2 * (5 * n + 4) + 1 + 1)).mul w w) w) w) w = (ring (2 * (5 * n + 4) + 1 + 1)).one) (hq : ∀ d, Dv d (5 * m + 4 + 1 + 1) → d = 1 ∨ d = 5 * m + 4 + 1 + 1) (hQ : (nsm (ring (2 * (5 * n + 4) + 1 + 1)) (5 * m + 4 + 1 + 1) (ring (2 * (5 * n + 4) + 1 + 1)).one) ≠ (ring (2 * (5 * n + 4) + 1 + 1)).zero)
    (u : Zp (5 * m + 4 + 1)) (hu : ((ring (5 * m + 4 + 1)).add ((ring (5 * m + 4 + 1)).add ((ring (5 * m + 4 + 1)).add ((ring (5 * m + 4 + 1)).add (ring (5 * m + 4 + 1)).one u) ((ring (5 * m + 4 + 1)).mul u u)) ((ring (5 * m + 4 + 1)).mul ((ring (5 * m + 4 + 1)).mul u u) u)) ((ring (5 * m + 4 + 1)).mul ((ring (5 * m + 4 + 1)).mul ((ring (5 * m + 4 + 1)).mul u u) u) u)) = (ring (5 * m + 4 + 1)).zero) :
    ev (ring (5 * m + 4 + 1)) u (Quint6.psi n (ring (5 * m + 4 + 1)) w (pw (ring (2 * (5 * n + 4) + 1 + 1)) (nsm (ring (2 * (5 * n + 4) + 1 + 1)) (5 * m + 4 + 1 + 1) (ring (2 * (5 * n + 4) + 1 + 1)).one) (2 * (5 * n + 4) + 1)))
      = pw (ring (5 * m + 4 + 1)) ((ring (5 * m + 4 + 1)).mul ((ring (5 * m + 4 + 1)).mul ((ring (5 * m + 4 + 1)).mul (ev (ring (5 * m + 4 + 1)) u (Quint6.ph5 (ring (5 * m + 4 + 1)) (CharSumGen.J2 (Cyclo5.cyc5 LibInt.intR) (2 * (5 * n + 4)) (Quint4.chi5 n w) (Quint4.chi5 n w)))) (ev (ring (5 * m + 4 + 1)) u (Quint6.ph5 (ring (5 * m + 4 + 1)) (CharSumGen.J2 (Cyclo5.cyc5 LibInt.intR) (2 * (5 * n + 4)) (Quint4.chi5 n w) (Quint4.chi5 n w))))) (ev (ring (5 * m + 4 + 1)) u (Quint6.ph5 (ring (5 * m + 4 + 1)) (CharSumGen.J2 (Cyclo5.cyc5 LibInt.intR) (2 * (5 * n + 4)) (Quint4.chi5 n w) (Quint4.chi5 n w))))) ((ring (5 * m + 4 + 1)).mul (ev (ring (5 * m + 4 + 1)) ((ring (5 * m + 4 + 1)).mul u u) (Quint6.ph5 (ring (5 * m + 4 + 1)) (CharSumGen.J2 (Cyclo5.cyc5 LibInt.intR) (2 * (5 * n + 4)) (Quint4.chi5 n w) (Quint4.chi5 n w)))) (ev (ring (5 * m + 4 + 1)) ((ring (5 * m + 4 + 1)).mul ((ring (5 * m + 4 + 1)).mul ((ring (5 * m + 4 + 1)).mul u u) u) u) (Quint6.ph5 (ring (5 * m + 4 + 1)) (CharSumGen.J2 (Cyclo5.cyc5 LibInt.intR) (2 * (5 * n + 4)) (Quint4.chi5 n w) (Quint4.chi5 n w)))))) (m + 1) := by
  have h := Quint12.quint_J_split n m hpr w hw1 hw5 hq hQ
  rw [Pp_eq n hpr w hw1 hw5 (ring (5 * m + 4 + 1)), ← Quint6.ph5_mul] at h
  have e := congrArg (ev (ring (5 * m + 4 + 1)) u) h
  rw [ev_pow (ring (5 * m + 4 + 1)) u hu] at e
  repeat rw [evph_mul (ring (5 * m + 4 + 1)) u hu] at e
  rw [ev_sig2 (ring (5 * m + 4 + 1)) u hu, ev_conj (ring (5 * m + 4 + 1)) u hu] at e
  rw [e]
  apply congrArg (fun x => pw (ring (5 * m + 4 + 1)) x (m + 1))
  lib_ring

end Quint13

#print axioms Quint13.ev_add
#print axioms Quint13.ev_mul
#print axioms Quint13.ev_one
#print axioms Quint13.ev_pow
#print axioms Quint13.evph_mul
#print axioms Quint13.aux_sig2
#print axioms Quint13.aux_conj
#print axioms Quint13.ev_sig2
#print axioms Quint13.ev_conj
#print axioms Quint13.Pp_eq
#print axioms Quint13.quint_sym_split

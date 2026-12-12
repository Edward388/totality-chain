/-
  lang/TExp — the t-adic expansion in the layer under Dedekind's condition (LGL P2d-0, T4, Tr23f-3g, K7c, MG8-c).
  In a commutative ring with t^(e′+1) + ℓ F = 0, F X = 1 + ℓ^N Y (lang/UnitNil) and a test inM for the ideal (ℓ, t)
  (inM z = true ⇒ z = ℓ a + t b), every z and every k satisfy one of
      z = t^j u + ℓ^(N+1) w   with j < k and inM u = false   (u is a unit modulo (ℓ, t))
      z = t^k w + ℓ^(N+1) y                                                                         (t_exp)
  by dividing by t (lang/PiDiv.m_in_t) while the quotient stays in (ℓ, t).
    t_exp
  Lean 4 core plus lang/PiDiv; proofs by hand (lib_ring), no axioms.
-/
import lang.PiDiv
import lib.RingTac

namespace TExp

open DetChain LibRing

section
variable {R : Type} (K : CRing R)

/-- **the t-adic expansion up to ℓ^(N+1).** -/
theorem t_exp (t F l X Y : R) (e' N : Nat) (hG : K.add (pw K t (e' + 1)) (K.mul l F) = K.zero)
    (hX : K.mul F X = K.add K.one (K.mul (pw K l N) Y)) (inM : R → Bool)
    (hin : ∀ z, inM z = true → Exists fun a : R => Exists fun b : R => z = K.add (K.mul l a) (K.mul t b)) :
    ∀ (k : Nat) (z : R), Or
      (Exists fun j : Nat => Exists fun r : Nat => Exists fun u : R => Exists fun w : R =>
        j + r + 1 = k ∧ inM u = false ∧ z = K.add (K.mul (pw K t j) u) (K.mul (pw K l (N + 1)) w))
      (Exists fun w : R => Exists fun y : R => z = K.add (K.mul (pw K t k) w) (K.mul (pw K l (N + 1)) y))
  | 0, z => Or.inr ⟨z, K.zero, by
      show z = K.add (K.mul K.one z) (K.mul (pw K l (N + 1)) K.zero)
      lib_ring⟩
  | k + 1, z =>
    match t_exp t F l X Y e' N hG hX inM hin k z with
    | Or.inl ⟨j, r, u, w, hk, hu, hz⟩ => Or.inl ⟨j, r + 1, u, w, congrArg (· + 1) hk, hu, hz⟩
    | Or.inr ⟨w, y, hz⟩ => by
      cases hb : inM w with
      | false => exact Or.inl ⟨k, 0, w, y, rfl, hb, hz⟩
      | true =>
        obtain ⟨a, b, hab⟩ := hin w hb
        have hw := PiDiv.m_in_t K t F l X Y w a b e' N hG hX hab
        refine Or.inr ⟨K.add b (K.neg (K.mul (K.mul (pw K t e') X) a)),
          K.add (K.mul (pw K t k) (K.neg (K.mul Y a))) y, ?_⟩
        rw [hz, hw]
        show K.add (K.mul (pw K t k) (K.add (K.mul t (K.add b (K.neg (K.mul (K.mul (pw K t e') X) a))))
            (K.mul (pw K l (N + 1)) (K.neg (K.mul Y a))))) (K.mul (pw K l (N + 1)) y)
          = K.add (K.mul (K.mul (pw K t k) t) (K.add b (K.neg (K.mul (K.mul (pw K t e') X) a))))
            (K.mul (pw K l (N + 1)) (K.add (K.mul (pw K t k) (K.neg (K.mul Y a))) y))
        lib_ring

end

end TExp

#print axioms TExp.t_exp

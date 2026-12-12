/-
  lang/UnitDen — removing the unit part of a denominator modulo m (LGL P2d-0, T4, Tr23f-3g, K7c, MG9c-4). After
  lang/DenomIC has cleared the ℓ-part of a denominator d = u ℓ^k, the remaining unit u is inverted modulo m = ℓ^N:
  if u′ u = 1 + m t, then for the homogenised polynomial Q(w; u) = w^n + c_0 u w^(n−1) + … + c_(n−1) u^n (HomVal.hq)
      u′^n Q(w; u) = Q(u′ w; 1) + m E          for some E                                         (unit_root)
  so u′ w is a root of the monic polynomial Q(−; 1) modulo m whenever Q(w; u) ≡ 0 modulo m.
      (1 + m t)^n = 1 + m T                                                                       (pw_one_mod)
      Q(z; 1 + m t) ≡ Q(z; 1) modulo m, accumulators allowed to differ by a multiple of m        (hq_mod)
    pw_one, pw_one_mod, hq_mod, unit_root
  Lean 4 core plus lang/SatIC; proofs by hand (lib_ring), no axioms.
-/
import lang.SatIC

namespace UnitDen

open DetChain LibRing HomVal SatIC

section
variable {R : Type} (K : CRing R)

theorem pw_one : ∀ n, pw K K.one n = K.one
  | 0 => rfl
  | n + 1 => by
    show K.mul (pw K K.one n) K.one = K.one
    rw [pw_one n]
    lib_ring

/-- (1 + m t)^n = 1 + m T. -/
theorem pw_one_mod (m t : R) : ∀ n, Exists fun T : R => pw K (K.add K.one (K.mul m t)) n = K.add K.one (K.mul m T)
  | 0 => ⟨K.zero, by show K.one = K.add K.one (K.mul m K.zero); lib_ring⟩
  | n + 1 => by
    obtain ⟨T, hT⟩ := pw_one_mod m t n
    refine ⟨K.add (K.add T t) (K.mul m (K.mul T t)), ?_⟩
    show K.mul (pw K (K.add K.one (K.mul m t)) n) (K.add K.one (K.mul m t)) = _
    rw [hT]
    lib_ring

/-- **Q(z; 1 + m t) ≡ Q(z; 1) modulo m.** -/
theorem hq_mod (z m t : R) : ∀ (cs : List R) (k : Nat) (acc acc' D : R), acc' = K.add acc (K.mul m D) →
    Exists fun E : R => hq K z (K.add K.one (K.mul m t)) k cs acc' = K.add (hq K z K.one k cs acc) (K.mul m E)
  | [], _, _, _, D, h => ⟨D, h⟩
  | c :: cs, k, acc, acc', D, h => by
    obtain ⟨T, hT⟩ := pw_one_mod K m t (k + 1)
    show Exists fun E : R =>
      hq K z (K.add K.one (K.mul m t)) (k + 1) cs
          (K.add (K.mul acc' z) (K.mul c (pw K (K.add K.one (K.mul m t)) (k + 1))))
        = K.add (hq K z K.one (k + 1) cs (K.add (K.mul acc z) (K.mul c (pw K K.one (k + 1))))) (K.mul m E)
    refine hq_mod z m t cs (k + 1) _ _ (K.add (K.mul D z) (K.mul c T)) ?_
    rw [hT, pw_one K, h]
    lib_ring

/-- **inverting the unit part of a denominator modulo m.** -/
theorem unit_root (w u u' m t : R) (cs : List R) (h : K.mul u' u = K.add K.one (K.mul m t)) :
    Exists fun E : R => K.mul (pw K u' cs.length) (hq K w u 0 cs K.one)
      = K.add (hq K (K.mul u' w) K.one 0 cs K.one) (K.mul m E) := by
  have hs := hq_scale K u' w u cs 0 K.one
  rw [h] at hs
  obtain ⟨E, hE⟩ := hq_mod K (K.mul u' w) m t cs 0 K.one (K.mul (pw K u' 0) K.one) K.zero
    (by show K.mul K.one K.one = K.add K.one (K.mul m K.zero); lib_ring)
  refine ⟨E, ?_⟩
  have e0 : 0 + cs.length = cs.length := by lib_nat
  rw [e0] at hs
  rw [← hs, hE]

end

end UnitDen

#print axioms UnitDen.pw_one
#print axioms UnitDen.pw_one_mod
#print axioms UnitDen.hq_mod
#print axioms UnitDen.unit_root

/-
  lang/ConjRoot — a conjugate root in the layer, modulo ℓ^r (LGL P2d-0, T4, Tr23f-3g, K7c, MG9c-5). In a ring R with
  ℓ not a zero divisor and integrally closed at ℓ, let z0 be the numerator of a conjugate z0/d, d = u ℓ^k, with the
  transported relation of lang/HqMap.rel_transfer
      Q(z0; u ℓ^k) = (ℓ^k)^n ℓ^r E        (Q the homogenised polynomial of HomVal.hq, n = deg),
  and u′ u = 1 + ℓ^r t. Then z0 = ℓ^k w (lang/DenomIC), Q(w; u) = ℓ^r E (homogeneity, cancelling ℓ^(kn)), and
  u′ w is a root of the monic Q(−; 1) modulo ℓ^r (lang/UnitDen):
      ∃ w F, z0 = ℓ^k w ∧ Q(u′ w; 1) = ℓ^r F                                                     (conj_root)
    conj_root
  Lean 4 core plus lang/DenomIC, lang/UnitDen; proofs by hand (lib_ring), no axioms.
-/
import lang.DenomIC
import lang.UnitDen

namespace ConjRoot

open DetChain LibRing HomVal SatIC

section
variable {R : Type} (K : CRing R)

/-- **the conjugate z0/d gives a root of the monic polynomial modulo ℓ^r.** -/
theorem conj_root (l : R) (hnzd : ∀ x, K.mul l x = K.zero → x = K.zero)
    (IC : ∀ (z c c0 : R) (cs : List R), hq K z l 0 (c0 :: cs) K.one = K.mul (pw K l (cs.length + 1)) c →
      Exists fun a : R => z = K.mul l a)
    (k r : Nat) (u u' t z0 E c0 : R) (cs : List R)
    (h : hq K z0 (K.mul u (pw K l k)) 0 (c0 :: cs) K.one
      = K.mul (pw K (pw K l k) (cs.length + 1)) (K.mul (pw K l r) E))
    (hu : K.mul u' u = K.add K.one (K.mul (pw K l r) t)) :
    Exists fun w : R => Exists fun F : R => z0 = K.mul (pw K l k) w ∧
      hq K (K.mul u' w) K.one 0 (c0 :: cs) K.one = K.mul (pw K l r) F := by
  obtain ⟨w, hw⟩ := DenomIC.denom_ic K l hnzd IC k u z0 _ c0 cs h
  refine ⟨w, ?_⟩
  -- Q(w; u) = ℓ^r E
  have hs := hq_scale K (pw K l k) w u (c0 :: cs) 0 K.one
  have hacc : K.mul (pw K (pw K l k) 0) K.one = K.one := by
    show K.mul K.one K.one = K.one
    lib_ring
  have e0 : 0 + (c0 :: cs).length = cs.length + 1 := show 0 + (cs.length + 1) = cs.length + 1 by lib_nat
  rw [hacc, e0] at hs
  have hc : K.mul u (pw K l k) = K.mul (pw K l k) u := K.mul_comm _ _
  rw [hw, hc, hs, pw_pw] at h
  have hwu : hq K w u 0 (c0 :: cs) K.one = K.mul (pw K l r) E := cancel_eq K l hnzd _ _ _ h
  -- invert u modulo ℓ^r
  obtain ⟨E2, hE2⟩ := UnitDen.unit_root K w u u' (pw K l r) t (c0 :: cs) hu
  rw [hwu] at hE2
  refine ⟨K.add (K.mul (pw K u' (c0 :: cs).length) E) (K.neg E2), hw, ?_⟩
  calc hq K (K.mul u' w) K.one 0 (c0 :: cs) K.one
      = K.add (K.add (hq K (K.mul u' w) K.one 0 (c0 :: cs) K.one) (K.mul (pw K l r) E2))
          (K.neg (K.mul (pw K l r) E2)) := by lib_ring
    _ = K.add (K.mul (pw K u' (c0 :: cs).length) (K.mul (pw K l r) E)) (K.neg (K.mul (pw K l r) E2)) := by
        rw [← hE2]
    _ = K.mul (pw K l r) (K.add (K.mul (pw K u' (c0 :: cs).length) E) (K.neg E2)) := by lib_ring

end

end ConjRoot

#print axioms ConjRoot.conj_root

/-
  lib/TlatOldEig.lean — T46 shared library: the U_p-eigenbasis g_α, g_β of the p-oldform span ⟨g, B_p g⟩
  (lib/TlatStab.stab) and eigenvalue constraints on the span.
    comb_basis     δ (α − β) = 1 ⇒ x g + y B_p g = δ (x + β y) g_α − δ (x + α y) g_β
    up_basis       α, β roots of X² − a X + p c ⇒ U_p (s g_α + t g_β) = α s g_α + β t g_β
    up_eig_comb    g, B_p g independent, U_p (comb x y) = λ comb x y ⇒ (λ² − a λ + p c) x = 0 = (…) y
    wp_eig_comb    g, B_p g independent, comb x y ∘ W_p = ε comb x y ⇒ (ε² − c) x = 0 = (ε² − c) y
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.TlatOldSpan
import lib.TlatHeckePoly

namespace LibTlatOldEig
open DetChain LibRing LibHamSplit LibSL2Z LibSum LibSemi LibHeckeLattice LibGamma0 LibHeckeAct LibCastZ LibHeckePPs
  LibTlatBd LibTlatUp LibTlatAL LibTlatStab LibTlatHeckePoly LibTlatOldMat LibTlatTrTn

section
variable {V : Type} (K : CRing V)

theorem comb_basis (q : Nat) (α β δ x y : V) (hδ : K.mul δ (K.add α (K.neg β)) = K.one) (g : V × V → V) (ω : V × V) :
    comb K q x y g ω = K.add (K.mul (K.mul δ (K.add x (K.mul β y))) (stab K q α g ω))
      (K.mul (K.neg (K.mul δ (K.add x (K.mul α y)))) (stab K q β g ω)) := by
  rw [show K.add (K.mul (K.mul δ (K.add x (K.mul β y))) (stab K q α g ω))
        (K.mul (K.neg (K.mul δ (K.add x (K.mul α y)))) (stab K q β g ω))
      = K.add (K.mul (K.mul x (K.mul δ (K.add α (K.neg β)))) (g ω))
        (K.mul (K.mul y (K.mul δ (K.add α (K.neg β)))) (Bd K (q + 2) g ω)) by unfold stab; lib_ring, hδ]
  unfold comb; lib_ring

theorem up_basis (q : Nat) (hP : ∀ d, d ∣ q + 2 → d = 1 ∨ d = q + 2) (N : Int) (g : V × V → V)
    (hg : ∀ γ, G0 Z N γ → ∀ ω, g (actC K γ ω) = g ω)
    (c a α β s t : V) (hc : ∀ ω, g (scl K (castZ K ((q + 2 : Nat) : Int)) ω) = K.mul c (g ω))
    (hT : ∀ ω, Tlat K (q + 1) g ω = K.mul a (g ω))
    (hα : K.add (K.add (K.mul α α) (K.neg (K.mul a α))) (K.mul (castZ K ((q + 2 : Nat) : Int)) c) = K.zero)
    (hβ : K.add (K.add (K.mul β β) (K.neg (K.mul a β))) (K.mul (castZ K ((q + 2 : Nat) : Int)) c) = K.zero)
    (ω : V × V) :
    Up K q (fun w => K.add (K.mul s (stab K q α g w)) (K.mul t (stab K q β g w))) ω
      = K.add (K.mul (K.mul α s) (stab K q α g ω)) (K.mul (K.mul β t) (stab K q β g ω)) := by
  have e : Up K q (fun w => K.add (K.mul s (stab K q α g w)) (K.mul t (stab K q β g w))) ω
      = K.add (Up K q (fun w => K.mul s (stab K q α g w)) ω) (Up K q (fun w => K.mul t (stab K q β g w)) ω) :=
    sum_add (toSemi K) _ _ _
  rw [e, up_smul, up_smul, up_stab K q hP N g hg c a α hc hT hα ω, up_stab K q hP N g hg c a β hc hT hβ ω]
  lib_ring

/-- **U_p eigenvectors in the oldform span** satisfy the Hecke polynomial. -/
theorem up_eig_comb (q : Nat) (hP : ∀ d, d ∣ q + 2 → d = 1 ∨ d = q + 2) (N : Int) (g : V × V → V)
    (hg : ∀ γ, G0 Z N γ → ∀ ω, g (actC K γ ω) = g ω)
    (c a x y l : V) (hc : ∀ ω, g (scl K (castZ K ((q + 2 : Nat) : Int)) ω) = K.mul c (g ω))
    (hT : ∀ ω, Tlat K (q + 1) g ω = K.mul a (g ω))
    (hI : ∀ x' y' : V, (∀ ω, comb K q x' y' g ω = K.zero) → x' = K.zero ∧ y' = K.zero)
    (hl : ∀ ω, Up K q (comb K q x y g) ω = K.mul l (comb K q x y g ω)) :
    K.mul (K.add (K.add (K.mul l l) (K.neg (K.mul a l))) (K.mul (castZ K ((q + 2 : Nat) : Int)) c)) x = K.zero
      ∧ K.mul (K.add (K.add (K.mul l l) (K.neg (K.mul a l))) (K.mul (castZ K ((q + 2 : Nat) : Int)) c)) y = K.zero := by
  have h0 := hI (K.add (K.add (K.mul a x) (K.mul (K.mul (castZ K ((q + 2 : Nat) : Int)) c) y)) (K.neg (K.mul l x)))
    (K.add (K.neg x) (K.neg (K.mul l y))) (fun ω => by
      have e := hl ω
      rw [up_comb K q hP N g hg c a x y hc hT ω] at e
      unfold comb at e ⊢
      rw [show K.add (K.mul (K.add (K.add (K.mul a x) (K.mul (K.mul (castZ K ((q + 2 : Nat) : Int)) c) y)) (K.neg (K.mul l x)))
            (g ω)) (K.mul (K.add (K.neg x) (K.neg (K.mul l y))) (Bd K (q + 2) g ω))
          = K.add (K.add (K.mul (K.add (K.mul a x) (K.mul (K.mul (castZ K ((q + 2 : Nat) : Int)) c) y)) (g ω))
              (K.neg (K.mul x (Bd K (q + 2) g ω))))
            (K.neg (K.mul l (K.add (K.mul x (g ω)) (K.mul y (Bd K (q + 2) g ω))))) by lib_ring, e]
      lib_ring)
  obtain ⟨E1, E2⟩ := h0
  constructor
  · rw [show K.mul (K.add (K.add (K.mul l l) (K.neg (K.mul a l))) (K.mul (castZ K ((q + 2 : Nat) : Int)) c)) x
        = K.add (K.neg (K.mul l (K.add (K.add (K.mul a x) (K.mul (K.mul (castZ K ((q + 2 : Nat) : Int)) c) y))
            (K.neg (K.mul l x)))))
          (K.neg (K.mul (K.mul (castZ K ((q + 2 : Nat) : Int)) c) (K.add (K.neg x) (K.neg (K.mul l y))))) by lib_ring,
      E1, E2]
    lib_ring
  · rw [show K.mul (K.add (K.add (K.mul l l) (K.neg (K.mul a l))) (K.mul (castZ K ((q + 2 : Nat) : Int)) c)) y
        = K.add (K.add (K.add (K.mul a x) (K.mul (K.mul (castZ K ((q + 2 : Nat) : Int)) c) y)) (K.neg (K.mul l x)))
          (K.mul (K.add a (K.neg l)) (K.add (K.neg x) (K.neg (K.mul l y)))) by lib_ring,
      E1, E2]
    lib_ring

/-- **W_p eigenvectors in the oldform span**: (ε² − c) x = 0 = (ε² − c) y. -/
theorem wp_eig_comb (q : Nat) (N x' y' z w : Int)
    (hd : sub Z (Z.mul (Z.mul ((q + 2 : Nat) : Int) x') w) (Z.mul (Z.mul y' N) z) = Z.one) (g : V × V → V)
    (hg : ∀ γ, G0 Z N γ → ∀ ω, g (actC K γ ω) = g ω)
    (c x y ε : V) (hc : ∀ ω, g (scl K (castZ K ((q + 2 : Nat) : Int)) ω) = K.mul c (g ω))
    (hI : ∀ x'' y'' : V, (∀ ω, comb K q x'' y'' g ω = K.zero) → x'' = K.zero ∧ y'' = K.zero)
    (he : ∀ ω, comb K q x y g (actC K (WQ ((q + 2 : Nat) : Int) N x' y' z w) ω) = K.mul ε (comb K q x y g ω)) :
    K.mul (K.add (K.mul ε ε) (K.neg c)) x = K.zero ∧ K.mul (K.add (K.mul ε ε) (K.neg c)) y = K.zero := by
  have h0 := hI (K.add (K.mul c y) (K.neg (K.mul ε x))) (K.add x (K.neg (K.mul ε y))) (fun ω => by
    have e := he ω
    rw [wp_comb K q N x' y' z w hd g hg c x y hc ω] at e
    unfold comb at e ⊢
    rw [show K.add (K.mul (K.add (K.mul c y) (K.neg (K.mul ε x))) (g ω)) (K.mul (K.add x (K.neg (K.mul ε y))) (Bd K (q + 2) g ω))
        = K.add (K.add (K.mul (K.mul c y) (g ω)) (K.mul x (Bd K (q + 2) g ω)))
          (K.neg (K.mul ε (K.add (K.mul x (g ω)) (K.mul y (Bd K (q + 2) g ω))))) by lib_ring, e]
    lib_ring)
  obtain ⟨E1, E2⟩ := h0
  constructor
  · rw [show K.mul (K.add (K.mul ε ε) (K.neg c)) x
        = K.add (K.neg (K.mul ε (K.add (K.mul c y) (K.neg (K.mul ε x))))) (K.neg (K.mul c (K.add x (K.neg (K.mul ε y)))))
        by lib_ring, E1, E2]
    lib_ring
  · rw [show K.mul (K.add (K.mul ε ε) (K.neg c)) y
        = K.add (K.neg (K.add (K.mul c y) (K.neg (K.mul ε x)))) (K.neg (K.mul ε (K.add x (K.neg (K.mul ε y)))))
        by lib_ring, E1, E2]
    lib_ring
end

end LibTlatOldEig

#print axioms LibTlatOldEig.comb_basis
#print axioms LibTlatOldEig.up_basis
#print axioms LibTlatOldEig.up_eig_comb
#print axioms LibTlatOldEig.wp_eig_comb

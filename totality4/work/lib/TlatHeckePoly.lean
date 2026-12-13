/-
  lib/TlatHeckePoly.lean — T46 shared library: the Hecke polynomial X² − a X + p c of U_p on the p-oldforms of a
  T_p-eigenfunction g (Gamma_0(N)-invariant, g(p ω) = c g(ω), T_p g = a g, p = q + 2 prime), and Tr ∘ U_p.
    stab_sub       g_α − g_β = (α − β) g
    stab_comb      β g_α − α g_β = (α − β) B_p g
    up_smul        U_p (s f) = s U_p f
    up_poly_g      U_p² g − a U_p g + p c g = 0
    up_poly_bg     U_p² (B_p g) − a U_p (B_p g) + p c B_p g = 0
    castZ_succ     castZ (n + 1) = castZ n + 1
    tr_up          (p, N) = 1 ⇒ Tr (U_p g) = p T_p g
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.TlatStab
import lib.TlatTrTn
import lib.TlatG0
import lib.TlatNewTn2

namespace LibTlatHeckePoly
open DetChain LibRing LibHamSplit LibSL2Z LibSum LibSemi LibHeckeLattice LibGamma0 LibHeckeAct LibCastZ LibHeckePPs
  LibTlatBd LibTlatUp LibTlatTrace2 LibTlatTrConst LibTlatTrBp LibTlatTrOld LibTlatNewSp LibTlatOldUp2 LibTlatStab
  LibTlatTrTn LibTlatG0 LibCRTList LibTlatNewTn2

section
variable {V : Type} (K : CRing V)

theorem stab_sub (q : Nat) (α β : V) (g : V × V → V) (w : V × V) :
    K.add (stab K q α g w) (K.neg (stab K q β g w)) = K.mul (K.add α (K.neg β)) (g w) := by
  unfold stab; lib_ring

theorem stab_comb (q : Nat) (α β : V) (g : V × V → V) (w : V × V) :
    K.add (K.mul β (stab K q α g w)) (K.neg (K.mul α (stab K q β g w)))
      = K.mul (K.add α (K.neg β)) (Bd K (q + 2) g w) := by
  unfold stab; lib_ring

theorem up_smul (q : Nat) (s : V) (f : V × V → V) (ω : V × V) :
    Up K q (fun w => K.mul s (f w)) ω = K.mul s (Up K q f ω) :=
  (mul_sum (toSemi K) s _ (rng (q + 2))).symm

/-- **Hecke polynomial on g**: U_p² g − a U_p g + p c g = 0. -/
theorem up_poly_g (q : Nat) (hP : ∀ d, d ∣ q + 2 → d = 1 ∨ d = q + 2) (N : Int) (g : V × V → V)
    (hg : ∀ γ, G0 Z N γ → ∀ ω, g (actC K γ ω) = g ω)
    (c a : V) (hc : ∀ ω, g (scl K (castZ K ((q + 2 : Nat) : Int)) ω) = K.mul c (g ω))
    (hT : ∀ ω, Tlat K (q + 1) g ω = K.mul a (g ω)) (ω : V × V) :
    K.add (K.add (Up K q (Up K q g) ω) (K.neg (K.mul a (Up K q g ω))))
      (K.mul (K.mul (castZ K ((q + 2 : Nat) : Int)) c) (g ω)) = K.zero := by
  have e : ∀ w, Up K q g w = K.add (K.mul a (g w)) (K.neg (Bd K (q + 2) g w)) := fun w => by
    rw [up_g K q hP g w, hT]
  rw [up_ext K q _ _ e, up_lin, up_bp K q N g hg c hc ω, e]
  lib_ring

/-- **Hecke polynomial on B_p g**. -/
theorem up_poly_bg (q : Nat) (hP : ∀ d, d ∣ q + 2 → d = 1 ∨ d = q + 2) (N : Int) (g : V × V → V)
    (hg : ∀ γ, G0 Z N γ → ∀ ω, g (actC K γ ω) = g ω)
    (c a : V) (hc : ∀ ω, g (scl K (castZ K ((q + 2 : Nat) : Int)) ω) = K.mul c (g ω))
    (hT : ∀ ω, Tlat K (q + 1) g ω = K.mul a (g ω)) (ω : V × V) :
    K.add (K.add (Up K q (Up K q (Bd K (q + 2) g)) ω) (K.neg (K.mul a (Up K q (Bd K (q + 2) g) ω))))
      (K.mul (K.mul (castZ K ((q + 2 : Nat) : Int)) c) (Bd K (q + 2) g ω)) = K.zero := by
  have e : ∀ w, Up K q (Bd K (q + 2) g) w = K.mul (K.mul (castZ K ((q + 2 : Nat) : Int)) c) (g w) := fun w => by
    rw [up_bp K q N g hg c hc w]; lib_ring
  rw [up_ext K q _ _ e, up_smul, up_g K q hP g ω, hT, e]
  lib_ring

theorem castZ_succ (n : Nat) : castZ K ((n + 1 : Nat) : Int) = K.add (castZ K (n : Int)) K.one := by
  rw [show ((n + 1 : Nat) : Int) = (n : Int) + 1 from rfl, castZ_add]
  show K.add _ (K.add K.one K.zero) = _; lib_ring

/-- **Trace of U_p**: Tr (U_p g) = p T_p g when (p, N) = 1. -/
theorem tr_up (q Nl : Nat) (hP : ∀ d, d ∣ q + 2 → d = 1 ∨ d = q + 2) (hc : cop (q + 1 + 1) Nl) (u v : Int)
    (h1 : Z.add (Z.mul (Nl : Int) u) (Z.neg (Z.mul ((q + 2 : Nat) : Int) v)) = Z.one) (g : V × V → V)
    (hg : ∀ γ, G0 Z (Nl : Int) γ → ∀ ω, g (actC K γ ω) = g ω) (ω : V × V) :
    Tr2 K q (Z.mul (Nl : Int) u) (Up K q g) ω = K.mul (castZ K ((q + 2 : Nat) : Int)) (Tlat K (q + 1) g ω) := by
  rw [tr_ext K q _ _ (fun w => K.add (Tlat K (q + 1) g w) (K.neg (Bd K (q + 2) g w))) (fun w => up_g K q hP g w),
    tr_add, tr_neg, tr_const K q (Nl : Int) u _ (fun γ hγ ω' => hecke_lattice_G0 K (q + 1) Nl hc g hg γ hγ ω') ω,
    tr_bp K q hP (Nl : Int) u v h1 g hg ω, castZ_succ]
  lib_ring
end

end LibTlatHeckePoly

#print axioms LibTlatHeckePoly.stab_sub
#print axioms LibTlatHeckePoly.stab_comb
#print axioms LibTlatHeckePoly.up_smul
#print axioms LibTlatHeckePoly.up_poly_g
#print axioms LibTlatHeckePoly.up_poly_bg
#print axioms LibTlatHeckePoly.castZ_succ
#print axioms LibTlatHeckePoly.tr_up

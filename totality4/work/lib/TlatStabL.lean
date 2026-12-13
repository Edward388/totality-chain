/-
  lib/TlatStabL.lean — T46 shared library: a second prime l = r + 2 acting on the p-stabilisation
  g_α = α g − B_p g (lib/TlatStab.stab), p = q + 2.
    up_stab_l      (p, l) = 1 (p a' − l s = 1), g translation-invariant ⇒ U_l g_α = (U_l g)_α
    stab_homog     g(t ω) = c g(ω) for all ω ⇒ g_α(t ω) = c g_α(ω)
    stab_smul      (λ g)_α = λ g_α
    stab_ext       g = h pointwise ⇒ g_α = h_α
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.TlatStab
import lib.TlatOldUp
import lib.TlatHomog

namespace LibTlatStabL
open DetChain LibRing LibHamSplit LibSL2Z LibSL2Elem LibHeckeLattice LibGamma0 LibHeckeAct LibCastZ LibHeckePPs
  LibTlatBd LibTlatUp LibTlatStab LibTlatOldUp LibTlatHomog

section
variable {V : Type} (K : CRing V)

theorem up_stab_l (q r : Nat) (a' s : Int)
    (hd : Z.add (Z.mul ((q + 2 : Nat) : Int) a') (Z.neg (Z.mul ((r + 2 : Nat) : Int) s)) = Z.one)
    (α : V) (g : V × V → V) (hgT : ∀ t ω, g (actC K (e12 Z t) ω) = g ω) (ω : V × V) :
    Up K r (stab K q α g) ω = stab K q α (Up K r g) ω := by
  show Up K r (fun w => K.add (K.mul α (g w)) (K.neg (Bd K (q + 2) g w))) ω = _
  rw [up_lin, up_bd_comm K r (q + 2) a' s hd g hgT ω]; rfl

theorem stab_homog (q : Nat) (α t c : V) (g : V × V → V) (hc : ∀ ω, g (scl K t ω) = K.mul c (g ω)) (ω : V × V) :
    stab K q α g (scl K t ω) = K.mul c (stab K q α g ω) := by
  unfold stab Bd
  rw [hc, actC_scl, hc]; lib_ring

theorem stab_smul (q : Nat) (α l : V) (g : V × V → V) (ω : V × V) :
    stab K q α (fun w => K.mul l (g w)) ω = K.mul l (stab K q α g ω) := by
  show K.add (K.mul α (K.mul l (g ω))) (K.neg (K.mul l (g (actC K (U (q + 2) 0 1) ω))))
    = K.mul l (K.add (K.mul α (g ω)) (K.neg (g (actC K (U (q + 2) 0 1) ω))))
  lib_ring

theorem stab_ext (q : Nat) (α : V) (g h : V × V → V) (e : ∀ w, g w = h w) (ω : V × V) :
    stab K q α g ω = stab K q α h ω := by
  unfold stab Bd; rw [e, e]
end

end LibTlatStabL

#print axioms LibTlatStabL.up_stab_l
#print axioms LibTlatStabL.stab_homog
#print axioms LibTlatStabL.stab_smul
#print axioms LibTlatStabL.stab_ext

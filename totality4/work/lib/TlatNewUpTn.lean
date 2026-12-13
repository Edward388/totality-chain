/-
  lib/TlatNewUpTn.lean — T46 shared library: U_p and T_n (n + 1 coprime to p) together on p-new lattice functions.
    up_eig_tn      U_p f = λ f (f Gamma_0(M)-invariant)  ⇒  U_p (T_n f) = λ T_n f
    newp_up_tn     f p-new ⇒ U_p (T_n f) = T_n (U_p f), and both T_n f and U_p (T_n f) are p-new
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.TlatNewWp
import lib.TlatUpTn5

namespace LibTlatNewUpTn
open DetChain LibRing LibHamSplit LibSL2Z LibGamma0 LibHeckeLattice LibCastZ LibHeckePPs LibTlatTrace2
  LibTlatUp LibTlatAL LibTlatLin LibTlatUpTn5 LibTlatNewSp LibTlatNewTn2 LibTlatNewWp LibTlatHomog LibTlatG0 LibCRTList

section
variable {V : Type} (K : CRing V)

/-- **T_n preserves U_p eigenvectors.** -/
theorem up_eig_tn (q n : Nat) (hc : cop (n + 1) (q + 2)) (M : Int) (f : V × V → V)
    (hf : ∀ γ, G0 Z M γ → ∀ ω, f (actC K γ ω) = f ω) (l : V) (hl : ∀ ω, Up K q f ω = K.mul l (f ω)) (ω : V × V) :
    Up K q (Tlat K n f) ω = K.mul l (Tlat K n f ω) :=
  (up_tn K q n hc M f hf ω).trans ((tlat_ext K n _ _ hl ω).trans (tlat_smul K n l f ω))

/-- **U_p and T_n on p-new functions.** -/
theorem newp_up_tn (q n Nl : Nat) (u v x y z w u' v' : Int)
    (h1 : Z.add (Z.mul (Nl : Int) u) (Z.neg (Z.mul ((q + 2 : Nat) : Int) v)) = Z.one)
    (hd : sub Z (Z.mul (Z.mul ((q + 2 : Nat) : Int) x) w) (Z.mul (Z.mul y (Nl : Int)) z) = Z.one)
    (hc : cop (n + 1) (Nl * (q + 2))) (hcp : cop (n + 1) (q + 2))
    (huv : Z.add (Z.mul u' ((n + 1 : Nat) : Int)) (Z.mul v' (Z.mul ((q + 2 : Nat) : Int) (Nl : Int))) = Z.one)
    (f : V × V → V) (hf : ∀ γ, G0 Z (Z.mul (Nl : Int) ((q + 2 : Nat) : Int)) γ → ∀ ω, f (actC K γ ω) = f ω)
    (c : V) (hcf : ∀ ω, f (scl K (castZ K ((q + 2 : Nat) : Int)) ω) = K.mul c (f ω))
    (hcan : ∀ a b : V, K.mul c a = K.mul c b → a = b)
    (hN : NewP K q (Nl : Int) u x y z w f) :
    (∀ ω, Up K q (Tlat K n f) ω = Tlat K n (Up K q f) ω)
      ∧ NewP K q (Nl : Int) u x y z w (Tlat K n f) ∧ NewP K q (Nl : Int) u x y z w (Up K q (Tlat K n f)) := by
  have hT := newp_tn K q n Nl u v x y z w u' v' h1 hd hc hcp huv f hf c hcf hcan hN
  have hTf : ∀ γ, G0 Z (Z.mul (Nl : Int) ((q + 2 : Nat) : Int)) γ → ∀ ω, Tlat K n f (actC K γ ω) = Tlat K n f ω :=
    fun γ hγ ω => hecke_lattice_G0 K n (Nl * (q + 2)) hc f hf γ hγ ω
  have hTc : ∀ ω, Tlat K n f (scl K (castZ K ((q + 2 : Nat) : Int)) ω) = K.mul c (Tlat K n f ω) := fun ω =>
    tlat_homog K n f _ c hcf ω
  exact ⟨fun ω => up_tn K q n hcp _ f hf ω, hT, newp_up K q (Nl : Int) u v x y z w h1 hd _ hTf c hTc hcan hT⟩
end

end LibTlatNewUpTn

#print axioms LibTlatNewUpTn.up_eig_tn
#print axioms LibTlatNewUpTn.newp_up_tn

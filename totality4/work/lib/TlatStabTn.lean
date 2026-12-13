/-
  lib/TlatStabTn.lean — T46 shared library: T_n with n + 1 prime to p commutes with the p-stabilisation
  (lib/TlatStab.stab): T_n (α g − B_p g) = α T_n g − B_p (T_n g) (lib/TlatTnComm.tn_bd), so a T_n-eigenfunction g
  gives a T_n-eigenfunction g_α with the same eigenvalue.
    tn_stab        T_n g_α = (T_n g)_α
    tn_stab_eig    T_n g = λ g  ⇒  T_n g_α = λ g_α
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.TlatStab
import lib.TlatOldTn

namespace LibTlatStabTn
open DetChain LibRing LibHamSplit LibSL2Z LibSL2Elem LibHeckeLattice LibGamma0 LibHeckeAct LibTlatBd LibTlatLin
  LibTlatTnComm LibTlatOldTn LibTlatStab

section
variable {V : Type} (K : CRing V)

theorem tn_stab (q n : Nat) (hc : LibCRTList.cop (q + 2) (n + 1)) (N : Int) (α : V) (g : V × V → V)
    (hg : ∀ γ, G0 Z N γ → ∀ ω, g (actC K γ ω) = g ω) (ω : V × V) :
    Tlat K n (stab K q α g) ω = stab K q α (Tlat K n g) ω := by
  show Tlat K n (fun w => K.add (K.mul α (g w)) (K.neg (Bd K (q + 2) g w))) ω = _
  rw [tlat_add, tlat_smul,
    tlat_ext K n (fun w => K.neg (Bd K (q + 2) g w)) (fun w => K.mul (K.neg K.one) (Bd K (q + 2) g w))
      (fun w => by lib_ring), tlat_smul,
    tn_bd K n (q + 2) hc g (fun b ω' => hg _ (e12_G0 N b) ω')]
  unfold stab; lib_ring

theorem tn_stab_eig (q n : Nat) (hc : LibCRTList.cop (q + 2) (n + 1)) (N : Int) (α l : V) (g : V × V → V)
    (hg : ∀ γ, G0 Z N γ → ∀ ω, g (actC K γ ω) = g ω) (hl : ∀ ω, Tlat K n g ω = K.mul l (g ω)) (ω : V × V) :
    Tlat K n (stab K q α g) ω = K.mul l (stab K q α g ω) := by
  rw [tn_stab K q n hc N α g hg ω]
  unfold stab Bd
  rw [hl, hl]; lib_ring
end

end LibTlatStabTn

#print axioms LibTlatStabTn.tn_stab
#print axioms LibTlatStabTn.tn_stab_eig

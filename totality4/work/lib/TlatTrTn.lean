/-
  lib/TlatTrTn.lean — T46 shared library: the trace from Gamma_0(N p) to Gamma_0(N) commutes with T_n for n + 1
  coprime to N p. With c the scaling factor f(p ω) = c f(ω):
    c Tr (T_n f) = U_p ((T_n f) ∘ W_p) + c T_n f          (lib/TlatTrWp.up_wp_tr)
                 = U_p (T_n (f ∘ W_p)) + c T_n f          (lib/TlatALTn.tn_al)
                 = T_n (U_p (f ∘ W_p)) + c T_n f          (lib/TlatUpTn5.up_tn)
                 = T_n (U_p (f ∘ W_p) + c f) = c T_n (Tr f).
    up_ext      U_p respects pointwise equality
    tr_tn       c Tr (T_n f) = c T_n (Tr f)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.TlatUpTn5
import lib.TlatTrWp2
import lib.TlatALTn
import lib.TlatG0
import lib.TlatLin

namespace LibTlatTrTn
open DetChain LibRing LibHamSplit LibSL2Z LibSum LibSemi LibGamma0 LibHeckeLattice LibCastZ LibHeckePPs LibTlatTrace2
  LibTlatUp LibTlatAL LibTlatTrWp LibTlatTrWp2 LibTlatUpTn5 LibTlatALTn LibTlatG0 LibTlatLin LibTlatHomog LibCRTList

section
variable {V : Type} (K : CRing V)

theorem up_ext (q : Nat) (f g : V × V → V) (h : ∀ w, f w = g w) (ω : V × V) : Up K q f ω = Up K q g ω :=
  sum_ext (toSemi K) _ _ (fun _ => h _) _

/-- **Trace and T_n commute** (up to the scaling factor c). -/
theorem tr_tn (q n Nl : Nat) (u v x y z w u' v' : Int)
    (h1 : Z.add (Z.mul (Nl : Int) u) (Z.neg (Z.mul ((q + 2 : Nat) : Int) v)) = Z.one)
    (hd : sub Z (Z.mul (Z.mul ((q + 2 : Nat) : Int) x) w) (Z.mul (Z.mul y (Nl : Int)) z) = Z.one)
    (hc : cop (n + 1) (Nl * (q + 2))) (hcp : cop (n + 1) (q + 2))
    (huv : Z.add (Z.mul u' ((n + 1 : Nat) : Int)) (Z.mul v' (Z.mul ((q + 2 : Nat) : Int) (Nl : Int))) = Z.one)
    (f : V × V → V) (hf : ∀ γ, G0 Z (Z.mul (Nl : Int) ((q + 2 : Nat) : Int)) γ → ∀ ω, f (actC K γ ω) = f ω)
    (c : V) (hcf : ∀ ω, f (scl K (castZ K ((q + 2 : Nat) : Int)) ω) = K.mul c (f ω)) (ω : V × V) :
    K.mul c (Tr2 K q (Z.mul (Nl : Int) u) (Tlat K n f) ω) = K.mul c (Tlat K n (Tr2 K q (Z.mul (Nl : Int) u) f) ω) := by
  have hf' : ∀ γ, G0 Z (Z.mul ((q + 2 : Nat) : Int) (Nl : Int)) γ → ∀ ω, f (actC K γ ω) = f ω := fun γ hγ ω =>
    hf γ (g0_comm _ _ γ hγ) ω
  -- T_n f is Gamma_0(N p)-invariant and homogeneous
  have hT : ∀ γ, G0 Z (Z.mul (Nl : Int) ((q + 2 : Nat) : Int)) γ → ∀ ω, Tlat K n f (actC K γ ω) = Tlat K n f ω :=
    fun γ hγ ω => hecke_lattice_G0 K n (Nl * (q + 2)) hc f hf γ hγ ω
  have hTc : ∀ ω, Tlat K n f (scl K (castZ K ((q + 2 : Nat) : Int)) ω) = K.mul c (Tlat K n f ω) := fun ω =>
    tlat_homog K n f _ c hcf ω
  -- f ∘ W_p is Gamma_0(N p)-invariant
  have hW : ∀ γ, G0 Z (Z.mul (Nl : Int) ((q + 2 : Nat) : Int)) γ → ∀ ω,
      f (actC K (WQ ((q + 2 : Nat) : Int) (Nl : Int) x y z w) (actC K γ ω))
        = f (actC K (WQ ((q + 2 : Nat) : Int) (Nl : Int) x y z w) ω) :=
    fun γ hγ ω => al_G0 K _ _ x y z w hd f hf' γ (g0_comm _ _ γ hγ) ω
  have hWc : ∀ ω, f (actC K (WQ ((q + 2 : Nat) : Int) (Nl : Int) x y z w) (scl K (castZ K ((q + 2 : Nat) : Int)) ω))
      = K.mul c (f (actC K (WQ ((q + 2 : Nat) : Int) (Nl : Int) x y z w) ω)) := fun ω => by rw [actC_scl, hcf]
  -- left side
  have eL := up_wp_tr K q (Nl : Int) u v x y z w h1 hd (Tlat K n f) hT c hTc ω
  -- U_p ((T_n f) ∘ W_p) = T_n (U_p (f ∘ W_p))
  have eU : Up K q (fun w' => Tlat K n f (actC K (WQ ((q + 2 : Nat) : Int) (Nl : Int) x y z w) w')) ω
      = Tlat K n (Up K q (fun w' => f (actC K (WQ ((q + 2 : Nat) : Int) (Nl : Int) x y z w) w'))) ω := by
    refine (up_ext K q _ (Tlat K n (fun w' => f (actC K (WQ ((q + 2 : Nat) : Int) (Nl : Int) x y z w) w')))
      (fun w' => (tn_al K n (q + 2) (Nat.zero_lt_succ _) (Nl : Int) x y z w u' v' hd huv f hf' w').symm) ω).trans ?_
    exact up_tn K q n hcp _ _ hW ω
  -- right side: c Tr f = U_p (f ∘ W_p) + c f pointwise
  have eR : ∀ w', K.mul c (Tr2 K q (Z.mul (Nl : Int) u) f w')
      = K.add (Up K q (fun w'' => f (actC K (WQ ((q + 2 : Nat) : Int) (Nl : Int) x y z w) w'')) w') (K.mul c (f w')) :=
    fun w' => (up_wp_tr K q (Nl : Int) u v x y z w h1 hd f hf c hcf w').symm
  rw [← eL, eU]
  calc _ = K.add (Tlat K n (Up K q (fun w'' => f (actC K (WQ ((q + 2 : Nat) : Int) (Nl : Int) x y z w) w''))) ω)
        (Tlat K n (fun w' => K.mul c (f w')) ω) := by rw [tlat_smul]
    _ = Tlat K n (fun w' => K.add (Up K q (fun w'' => f (actC K (WQ ((q + 2 : Nat) : Int) (Nl : Int) x y z w) w'')) w')
          (K.mul c (f w'))) ω := (tlat_add K n _ _ ω).symm
    _ = Tlat K n (fun w' => K.mul c (Tr2 K q (Z.mul (Nl : Int) u) f w')) ω := tlat_ext K n _ _ (fun w' => (eR w').symm) ω
    _ = _ := tlat_smul K n c _ ω
end

end LibTlatTrTn

#print axioms LibTlatTrTn.up_ext
#print axioms LibTlatTrTn.tr_tn

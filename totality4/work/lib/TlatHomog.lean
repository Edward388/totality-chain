/-
  lib/TlatHomog.lean — T46 shared library: Hecke operators on lattice functions commute with scaling the basis, so
  homogeneity f(s ω) = c f(ω) is preserved by every T_n.
    actC_scl      actC M (s ω) = s (actC M ω)
    tlat_scl      (T_n f)(s ω) = T_n (f(s ·))(ω)
    tlat_homog    f(s ω) = c f(ω) for all ω ⇒ (T_n f)(s ω) = c (T_n f)(ω)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.HeckePPs
import lib.TlatLin

namespace LibTlatHomog
open DetChain LibRing LibSum LibSemi LibLegSum LibHeckeBox LibHeckeSum LibHeckeLattice LibHeckePPs LibHamSplit

variable {V : Type} (K : CRing V)

theorem actC_scl (M : M2 Int) (s : V) (ω : V × V) : actC K M (scl K s ω) = scl K s (actC K M ω) := by
  refine Prod.ext ?_ ?_
  · show K.add (K.mul (castZ K M.m00) (K.mul s ω.1)) (K.mul (castZ K M.m01) (K.mul s ω.2))
      = K.mul s (K.add (K.mul (castZ K M.m00) ω.1) (K.mul (castZ K M.m01) ω.2))
    lib_ring
  · show K.add (K.mul (castZ K M.m10) (K.mul s ω.1)) (K.mul (castZ K M.m11) (K.mul s ω.2))
      = K.mul s (K.add (K.mul (castZ K M.m10) ω.1) (K.mul (castZ K M.m11) ω.2))
    lib_ring

theorem tlat_scl (n : Nat) (f : V × V → V) (s : V) (ω : V × V) :
    Tlat K n f (scl K s ω) = Tlat K n (fun w => f (scl K s w)) ω := by
  unfold Tlat
  exact sum_ext (toSemi K) _ _ (fun x => by rw [actC_scl]) _

/-- **Homogeneity is preserved by Hecke operators.** -/
theorem tlat_homog (n : Nat) (f : V × V → V) (s c : V) (hc : ∀ ω, f (scl K s ω) = K.mul c (f ω)) (ω : V × V) :
    Tlat K n f (scl K s ω) = K.mul c (Tlat K n f ω) := by
  rw [tlat_scl, LibTlatLin.tlat_ext K n _ _ hc, LibTlatLin.tlat_smul]

end LibTlatHomog

#print axioms LibTlatHomog.actC_scl
#print axioms LibTlatHomog.tlat_scl
#print axioms LibTlatHomog.tlat_homog

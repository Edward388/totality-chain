/-
  ns/ZeroExtB.lean — T37 (goal G795b-j, piece b): the energies over L of the zero extension equal those of the
  original sequence:
    zl_ext   Z_L(B′_t) = Z_L(B_t),   al_ext   A_L(B′_t) = A_L(B_t),   bl_ext   Σ_L w³|B′_t|² = Σ_L w³|B_t|²,
  so the window hypotheses for the small truncation (hEB of WindowShift.large_chain) can be read off from the
  results for B′ (which steps at every mode, ZeroExt.step_ext).

  Lean 4 core plus ns/ZeroExt.
-/
import ns.ZeroExt

namespace ZeroExtB
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge FourierGalerkin GalerkinForce ForceBound ForceSob
  ModeCount CubeCount ForceUniform NormCompare EnstStep EnstGlobal EnstGalerkin ForceTwoScale ForceBilin EnstDiff
  ForceDiff TruncError TruncBound RestrStep GronwallSource EnstGronwall WeightSplit LatticeSum TruncCauchy TruncRate
  ZeroExt

section Gen
variable {R : Type} (K : CRing R) {I : Type}

theorem weighted_ext (memb : I → Bool) (L : List I) (hm : ∀ r, r ∈ L → memb r = true) (B : Nat → I → V3 R)
    (t : Nat) (w : I → R) :
    lsum K (fun p => K.mul (w p) (dot3 K (ext K memb B t p) (ext K memb B t p))) L
      = lsum K (fun p => K.mul (w p) (dot3 K (B t p) (B t p))) L :=
  lsum_ext_on K L (fun p hp => by
    show K.mul (w p) (dot3 K (ext K memb B t p) (ext K memb B t p)) = K.mul (w p) (dot3 K (B t p) (B t p))
    rw [ext_on K memb L hm B t p hp])

theorem zl_ext (memb : I → Bool) (L : List I) (hm : ∀ r, r ∈ L → memb r = true) (B : Nat → I → V3 R)
    (kz : I → Mode) (t : Nat) : Zl K kz L (ext K memb B t) = Zl K kz L (B t) :=
  weighted_ext K memb L hm B t (wt K kz)

theorem al_ext (memb : I → Bool) (L : List I) (hm : ∀ r, r ∈ L → memb r = true) (B : Nat → I → V3 R)
    (kz : I → Mode) (t : Nat) : Al K kz L (ext K memb B t) = Al K kz L (B t) :=
  weighted_ext K memb L hm B t (fun p => K.mul (wt K kz p) (wt K kz p))

theorem bl_ext (memb : I → Bool) (L : List I) (hm : ∀ r, r ∈ L → memb r = true) (B : Nat → I → V3 R)
    (kz : I → Mode) (t : Nat) :
    lsum K (fun p => K.mul (K.mul (K.mul (wt K kz p) (wt K kz p)) (wt K kz p)) (dot3 K (ext K memb B t p) (ext K memb B t p))) L
      = lsum K (fun p => K.mul (K.mul (K.mul (wt K kz p) (wt K kz p)) (wt K kz p)) (dot3 K (B t p) (B t p))) L :=
  weighted_ext K memb L hm B t (fun p => K.mul (K.mul (wt K kz p) (wt K kz p)) (wt K kz p))

end Gen

end ZeroExtB

#print axioms ZeroExtB.weighted_ext
#print axioms ZeroExtB.zl_ext
#print axioms ZeroExtB.al_ext
#print axioms ZeroExtB.bl_ext

/-
  lang/GalQl — the absolute Galois group G_(ℚ_ℓ) as automorphisms of an AlgClos tower, and its action on
  O_(Q̄_ℓ)/ℓ^k, O♭, A_inf and the representatives of B_dR^+ (item P2d-5 (a)(b) of the LGL model table).
  σ is given levelwise: y_m ↦ s m (an ℓ-adic root sequence of h_m in K_m), compatible with the fixed embeddings
  j_m (σ_(m+1) ∘ j_m = j_m ∘ σ_m). A field endomorphism of a finite extension is bijective, so no inverse is
  required; every automorphism of Q̄_ℓ over ℚ_ℓ restricts to such a family because each K_m is Galois.
    GalQl T              σ = (s m), roots of h_m in K_m, compatible with j
    actK σ k x           σ on O/ℓ^k: substitute s at the level of x
    actT, actA           componentwise on O♭ and on Witt vectors over O♭
    actPM                on representatives a/ℓ^d of (A_inf/ξ^m)[1/ℓ]
  σ(ξ) = [σ(ℓ♭)] − ℓ generates the same ideal ker θ (θ is G-equivariant), so equalities modulo ξ^m are compared
  with the fixed ξ after acting on representatives.
  Lean 4 core plus lang/BdR; definitions, no axioms.
-/
import lang.BdR

namespace GalQl

open NumField GalFin GalRepW AlgClos Tilt ThetaL BdR

/-- **an element of G_(ℚ_ℓ)**: levelwise images s m N of y_m (mod ℓ^N), roots of h_m, compatible with j. -/
structure GalQl {ℓ : Nat} (T : Tower ℓ) where
  s : Nat → Nat → ZP
  root : ∀ m, RootSeq ℓ (T.h m) (T.h m) (s m)
  emb : ∀ m N, EqW (T.h (m + 1)) (Int.ofNat (ℓ ^ N))
    (hcomp (T.j m N) (s (m + 1) N) 1) (hcomp (s m N) (T.j m N) 1)

/-- σ on O_(Q̄_ℓ)/ℓ^k. -/
def actK {ℓ : Nat} {T : Tower ℓ} (σ : GalQl T) (k : Nat) (x : EltK T k) : EltK T k :=
  ⟨x.lev, hcomp x.a (σ.s x.lev k) 1⟩

/-- σ on O♭ (componentwise). -/
def actT {ℓ : Nat} {T : Tower ℓ} (σ : GalQl T) (x : TiltElt T) : TiltElt T := fun n => actK σ 1 (x n)

/-- σ on A_inf (on each Witt component). -/
def actA {ℓ : Nat} {T : Tower ℓ} (σ : GalQl T) (a : AinfElt T) : AinfElt T := fun i => actT σ (a i)

/-- σ on a representative a/ℓ^d. -/
def actPM {ℓ : Nat} {T : Tower ℓ} (σ : GalQl T) (x : BPlusM T) : BPlusM T := ⟨x.d, actA σ x.a⟩

/-- σ is the identity (fixes every y_m modulo every ℓ^N). -/
def IsId {ℓ : Nat} {T : Tower ℓ} (σ : GalQl T) : Prop :=
  ∀ m N, EqW (T.h m) (Int.ofNat (ℓ ^ N)) (σ.s m N) [0, 1]

end GalQl

#print axioms GalQl.GalQl
#print axioms GalQl.actK
#print axioms GalQl.actT
#print axioms GalQl.actA
#print axioms GalQl.actPM
#print axioms GalQl.IsId

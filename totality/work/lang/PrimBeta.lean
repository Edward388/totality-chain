/-
  lang/PrimBeta — the primitive element theorem, field step (TowerExists step T4). Let K, T be fields
  (lang/ResEuclid.FieldT, 1 ≠ 0 in T), φ : K → T a ring map, γ, c ∈ K, f, g ∈ K[x] with g ≠ 0, β ∈ T, and
  write ℓ(x) = φ(γ) − φ(c) x. Suppose
      φ(g) = (x − β) Π_j (x − β_j),   φ(g)(β) = 0,   φ(f)(ℓ(β)) = 0,   φ(f)(ℓ(β_j)) ≠ 0 for all j
  (α = ℓ(β) = γ − cβ is the root of f; the last condition is the choice of c, lang/PrimC). Then β and α lie in
  φ(K): with h = f ∘ (γ − c x) (lib/PolyComp) the gcd of g and h is linear (lang/GcdBeta).
    lin_ev, nz_list, prim_beta
  Lean 4 core plus lang/GcdBeta and lang/CompMap; proofs by hand (lib_ring), no axioms.
-/
import lang.GcdBeta
import lang.CompMap

namespace PrimBeta

open DetChain (CRing)
open LibPoly (ev)
open LibPolyComp (compP)
open Found.Mot55 (RHom)
open Found.Mot60 (mk polRing)
open ResEuclid (FieldT)
open DvdStrip (lprod)
open GcdLinT (lin AllNZ)

variable {S T : Type} (K : CRing S) (L : CRing T) (φ : RHom K L) (F : FieldT K) (FL : FieldT L)

/-- the linear polynomial γ − c x evaluates to φ(γ) − φ(c) x. -/
theorem lin_ev (γ c : S) (x : T) :
    ev L ([γ, K.neg c].map φ.f) x = L.add (φ.f γ) (L.neg (L.mul (φ.f c) x)) := by
  show L.add (φ.f γ) (L.mul x (L.add (φ.f (K.neg c)) (L.mul x L.zero))) = _
  rw [φ.neg]
  lib_ring

/-- the nonvanishing condition on the other roots, transported to h = f ∘ (γ − c x). -/
theorem nz_list (f : List S) (γ c : S) : ∀ bs : List T,
    (∀ b, b ∈ bs → FL.Z.isZ (ev L (f.map φ.f) (L.add (φ.f γ) (L.neg (L.mul (φ.f c) b)))) = false) →
    AllNZ L FL ((compP K [γ, K.neg c] f).map φ.f) bs
  | [], _ => True.intro
  | b :: bs, h => by
    refine And.intro ?_ (nz_list f γ c bs (fun b' hb' => h b' (List.Mem.tail b hb')))
    rw [CompMap.ev_map_comp K L φ, lin_ev K L φ γ c b]
    exact h b (List.Mem.head bs)

/-- **β and α = γ − cβ lie in φ(K)**. -/
theorem prim_beta (h10 : L.one = L.zero → False) (f g : List S) (γ c : S)
    (hgz : mk K F.Z g = (polRing K F.Z).zero → False) (β : T) (bs : List T)
    (hsplit : mk L FL.Z (g.map φ.f) = (polRing L FL.Z).mul (lin L FL β) (lprod (polRing L FL.Z) (bs.map (lin L FL))))
    (hg0 : ev L (g.map φ.f) β = L.zero)
    (hf0 : ev L (f.map φ.f) (L.add (φ.f γ) (L.neg (L.mul (φ.f c) β))) = L.zero)
    (hnz : ∀ b, b ∈ bs → FL.Z.isZ (ev L (f.map φ.f) (L.add (φ.f γ) (L.neg (L.mul (φ.f c) b)))) = false) :
    Exists fun e : S => β = φ.f e ∧ L.add (φ.f γ) (L.neg (L.mul (φ.f c) β)) = φ.f (K.add γ (K.neg (K.mul c e))) :=
  have hh0 : ev L ((compP K [γ, K.neg c] f).map φ.f) β = L.zero := by
    rw [CompMap.ev_map_comp K L φ, lin_ev K L φ γ c β]; exact hf0
  match GcdBeta.beta_in K L φ F FL h10 (compP K [γ, K.neg c] f).length g (compP K [γ, K.neg c] f)
      (Nat.le_refl _) hgz β bs hsplit (nz_list K L φ FL f γ c bs hnz) hg0 hh0 with
  | ⟨e0, e1, _, hb⟩ =>
    ⟨K.neg (K.mul (F.inv e1) e0), hb, by
      rw [φ.add, φ.neg, φ.mul, ← hb]⟩

end PrimBeta

#print axioms PrimBeta.lin_ev
#print axioms PrimBeta.nz_list
#print axioms PrimBeta.prim_beta

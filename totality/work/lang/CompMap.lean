/-
  lang/CompMap — composition of polynomials along a ring map (TowerExists step T4, primitive element: the
  polynomial h(x) = f(γ − c x) of lang/GcdBeta). For φ : K → T (found/Mot55.RHom) and the Horner composition
  compP of lib/PolyComp (lib_shared copy):
    map_addP, map_mulC, map_mulP    φ commutes with addP, mulC, mulP of lib/Poly (as lists)
    map_comp                        φ(p ∘ q) = φ(p) ∘ φ(q)
    ev_map_comp                     φ(p ∘ q)(x) = φ(p)(φ(q)(x))
  So with q = γ − c x: φ(h)(β) = φ(f)(γ − cβ) — h(β) = 0 when α = γ − cβ is a root of f, and h(β_j) ≠ 0 exactly
  when γ − cβ_j is not a root of f (the choice of c, lang/PrimC).
  Lean 4 core plus lib/PolyComp and found/Mot55; proofs by hand, no axioms.
-/
import lib.PolyComp
import found.Mot55

namespace CompMap

open DetChain (CRing)
open LibPoly (ev addP mulC mulP)
open LibPolyComp (compP ev_comp)
open Found.Mot55 (RHom)

variable {S T : Type} (K : CRing S) (L : CRing T) (φ : RHom K L)

theorem map_addP : ∀ a b : List S, (addP K a b).map φ.f = addP L (a.map φ.f) (b.map φ.f)
  | [], _ => rfl
  | _ :: _, [] => rfl
  | a :: p, b :: q => by
    show φ.f (K.add a b) :: (addP K p q).map φ.f = L.add (φ.f a) (φ.f b) :: addP L (p.map φ.f) (q.map φ.f)
    rw [φ.add, map_addP p q]

theorem map_mulC (c : S) : ∀ p : List S, (mulC K c p).map φ.f = mulC L (φ.f c) (p.map φ.f)
  | [] => rfl
  | a :: p => by
    show φ.f (K.mul c a) :: (mulC K c p).map φ.f = L.mul (φ.f c) (φ.f a) :: mulC L (φ.f c) (p.map φ.f)
    rw [φ.mul, map_mulC c p]

theorem map_mulP (q : List S) : ∀ p : List S, (mulP K p q).map φ.f = mulP L (p.map φ.f) (q.map φ.f)
  | [] => rfl
  | a :: p => by
    show (addP K (mulC K a q) (K.zero :: mulP K p q)).map φ.f
      = addP L (mulC L (φ.f a) (q.map φ.f)) (L.zero :: mulP L (p.map φ.f) (q.map φ.f))
    rw [map_addP, map_mulC]
    show addP L _ (φ.f K.zero :: (mulP K p q).map φ.f) = _
    rw [φ.zero, map_mulP q p]

/-- **composition commutes with φ**. -/
theorem map_comp (q : List S) : ∀ p : List S, (compP K q p).map φ.f = compP L (q.map φ.f) (p.map φ.f)
  | [] => rfl
  | c :: p => by
    show (addP K [c] (mulP K q (compP K q p))).map φ.f
      = addP L [φ.f c] (mulP L (q.map φ.f) (compP L (q.map φ.f) (p.map φ.f)))
    rw [map_addP, map_mulP, map_comp q p]
    rfl

/-- **evaluation of a mapped composition**. -/
theorem ev_map_comp (q p : List S) (x : T) :
    ev L ((compP K q p).map φ.f) x = ev L (p.map φ.f) (ev L (q.map φ.f) x) := by
  rw [map_comp]
  exact ev_comp L _ x _

end CompMap

#print axioms CompMap.map_addP
#print axioms CompMap.map_mulC
#print axioms CompMap.map_mulP
#print axioms CompMap.map_comp
#print axioms CompMap.ev_map_comp

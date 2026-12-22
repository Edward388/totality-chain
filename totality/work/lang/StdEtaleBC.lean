/-
  lang/StdEtaleBC — LGL Shimura step, piece E1 (base change): étale certificates are preserved by every ring map.
  For a ring map φ : R → S (found/Mot55.RHom) acting on coefficient lists (mapP), φ commutes with sums, scalar
  multiples, products, derivatives and negatives of polynomials (map_addP, map_mulC, map_mulP, map_derP, map_negP)
  and sends vanishing coefficient lists to vanishing ones (map_allZ). Hence a certificate a f + b f' = 1 for
  R[x]/(f) gives one for S[x]/(φ f) (cert_map): standard étale algebras are stable under base change.
    mapP, map_addP, map_mulC, map_mulP, map_derP, map_negP, map_allZ, map_one, cert_map
  Lean 4 core plus lang/StdEtale, found/Mot55; proofs by hand, no axioms.
-/
import lang.StdEtale
import found.Mot55

namespace StdEtaleBC

open DetChain LibRing LibPoly StdEtale
open Found.Mot55 (RHom)

section
variable {R S : Type} (K : CRing R) (L : CRing S) (φ : RHom K L)

/-- φ on coefficient lists. -/
def mapP (p : List R) : List S := p.map φ.f

theorem map_addP : ∀ p q : List R, mapP K L φ (addP K p q) = addP L (mapP K L φ p) (mapP K L φ q)
  | [], _ => rfl
  | _ :: _, [] => rfl
  | a :: p, b :: q => by
    show φ.f (K.add a b) :: mapP K L φ (addP K p q) = L.add (φ.f a) (φ.f b) :: addP L (mapP K L φ p) (mapP K L φ q)
    rw [φ.add, map_addP p q]

theorem map_mulC (c : R) : ∀ p : List R, mapP K L φ (mulC K c p) = mulC L (φ.f c) (mapP K L φ p)
  | [] => rfl
  | a :: p => by
    show φ.f (K.mul c a) :: mapP K L φ (mulC K c p) = L.mul (φ.f c) (φ.f a) :: mulC L (φ.f c) (mapP K L φ p)
    rw [φ.mul, map_mulC c p]

theorem map_mulP : ∀ p q : List R, mapP K L φ (mulP K p q) = mulP L (mapP K L φ p) (mapP K L φ q)
  | [], _ => rfl
  | a :: p, q => by
    show mapP K L φ (addP K (mulC K a q) (K.zero :: mulP K p q))
      = addP L (mulC L (φ.f a) (mapP K L φ q)) (L.zero :: mulP L (mapP K L φ p) (mapP K L φ q))
    rw [map_addP K L φ, map_mulC K L φ]
    show addP L (mulC L (φ.f a) (mapP K L φ q)) (φ.f K.zero :: mapP K L φ (mulP K p q)) = _
    rw [φ.zero, map_mulP p q]

theorem map_derP : ∀ p : List R, mapP K L φ (derP K p) = derP L (mapP K L φ p)
  | [] => rfl
  | _ :: p => by
    show mapP K L φ (addP K p (K.zero :: derP K p)) = addP L (mapP K L φ p) (L.zero :: derP L (mapP K L φ p))
    rw [map_addP K L φ]
    show addP L (mapP K L φ p) (φ.f K.zero :: mapP K L φ (derP K p)) = _
    rw [φ.zero, map_derP p]

theorem map_negP : ∀ p : List R, mapP K L φ (negP K p) = negP L (mapP K L φ p)
  | [] => rfl
  | c :: p => by
    show φ.f (K.neg c) :: mapP K L φ (negP K p) = L.neg (φ.f c) :: negP L (mapP K L φ p)
    rw [φ.neg, map_negP p]

theorem map_allZ : ∀ p : List R, AllZ K p → AllZ L (mapP K L φ p)
  | [], _ => trivial
  | c :: p, h => ⟨by
      show φ.f c = L.zero
      rw [h.1]
      exact φ.zero, map_allZ p h.2⟩

theorem map_one : mapP K L φ [K.one] = [L.one] := by
  show [φ.f K.one] = [L.one]
  rw [φ.one]

/-- **base change of an étale certificate: a f + b f' = 1 over R gives φa φf + φb (φf)' = 1 over S.** -/
theorem cert_map (f a b : List R) (h : Cert K f a b) :
    Cert L (mapP K L φ f) (mapP K L φ a) (mapP K L φ b) := by
  have e : mapP K L φ (addP K (addP K (mulP K a f) (mulP K b (derP K f))) (negP K [K.one]))
      = addP L (addP L (mulP L (mapP K L φ a) (mapP K L φ f)) (mulP L (mapP K L φ b) (derP L (mapP K L φ f))))
          (negP L [L.one]) := by
    rw [map_addP K L φ, map_addP K L φ, map_mulP K L φ, map_mulP K L φ, map_derP K L φ, map_negP K L φ,
      map_one K L φ]
  have h2 := map_allZ K L φ _ h
  rw [e] at h2
  exact h2

end

end StdEtaleBC

#print axioms StdEtaleBC.mapP
#print axioms StdEtaleBC.map_addP
#print axioms StdEtaleBC.map_mulC
#print axioms StdEtaleBC.map_mulP
#print axioms StdEtaleBC.map_derP
#print axioms StdEtaleBC.map_negP
#print axioms StdEtaleBC.map_allZ
#print axioms StdEtaleBC.map_one
#print axioms StdEtaleBC.cert_map

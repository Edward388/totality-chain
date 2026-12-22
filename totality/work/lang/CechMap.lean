/-
  lang/CechMap — LGL Shimura step, pieces E2–E3 (morphisms of presheaves): an additive map φ : F → G compatible with
  restriction (φ ∘ res^F = res^G ∘ φ) commutes with the Čech differentials, φ(δ0 c) = δ0(φ c) and φ(δ1 c) = δ1(φ c)
  (d0_map, d1_map), so it maps cocycles to cocycles and coboundaries to coboundaries (cocycle_map, cob_map): the
  Čech construction is functorial, the first step towards long exact sequences of sheaf cohomology.
    d0_map, d1_map, cocycle_map, cob_map
  Lean 4 core plus lang/CechCx; proofs by hand, no axioms.
-/
import lang.CechCx

namespace CechMap

open DetChain CechCx

section
variable {R S : Type} (K : CRing R) (L : CRing S)

theorem d0_map (resF : List Nat → List Nat → R → R) (resG : List Nat → List Nat → S → S) (φ : R → S)
    (hφa : ∀ x y, φ (K.add x y) = L.add (φ x) (φ y)) (hφn : ∀ x, φ (K.neg x) = L.neg (φ x))
    (hφr : ∀ s t x, φ (resF s t x) = resG s t (φ x)) (c : Nat → R) (i j : Nat) :
    φ (d0 K resF c i j) = d0 L resG (fun n => φ (c n)) i j := by
  show φ (K.add (resF [j] [i, j] (c j)) (K.neg (resF [i] [i, j] (c i))))
    = L.add (resG [j] [i, j] (φ (c j))) (L.neg (resG [i] [i, j] (φ (c i))))
  rw [hφa, hφn, hφr, hφr]

theorem d1_map (resF : List Nat → List Nat → R → R) (resG : List Nat → List Nat → S → S) (φ : R → S)
    (hφa : ∀ x y, φ (K.add x y) = L.add (φ x) (φ y)) (hφn : ∀ x, φ (K.neg x) = L.neg (φ x))
    (hφr : ∀ s t x, φ (resF s t x) = resG s t (φ x)) (c : Nat → Nat → R) (i j k : Nat) :
    φ (d1 K resF c i j k) = d1 L resG (fun a b => φ (c a b)) i j k := by
  show φ (K.add (K.add (resF [j, k] [i, j, k] (c j k)) (K.neg (resF [i, k] [i, j, k] (c i k)))) (resF [i, j] [i, j, k] (c i j)))
    = L.add (L.add (resG [j, k] [i, j, k] (φ (c j k))) (L.neg (resG [i, k] [i, j, k] (φ (c i k))))) (resG [i, j] [i, j, k] (φ (c i j)))
  rw [hφa, hφa, hφn, hφr, hφr, hφr]

/-- **φ maps 1-cocycles to 1-cocycles.** -/
theorem cocycle_map (resF : List Nat → List Nat → R → R) (resG : List Nat → List Nat → S → S) (φ : R → S)
    (hφa : ∀ x y, φ (K.add x y) = L.add (φ x) (φ y)) (hφn : ∀ x, φ (K.neg x) = L.neg (φ x))
    (hφ0 : φ K.zero = L.zero) (hφr : ∀ s t x, φ (resF s t x) = resG s t (φ x)) (c : Nat → Nat → R)
    (hc : ∀ i j k, d1 K resF c i j k = K.zero) (i j k : Nat) : d1 L resG (fun a b => φ (c a b)) i j k = L.zero := by
  rw [← d1_map K L resF resG φ hφa hφn hφr c i j k, hc i j k, hφ0]

/-- **φ maps coboundaries to coboundaries.** -/
theorem cob_map (resF : List Nat → List Nat → R → R) (resG : List Nat → List Nat → S → S) (φ : R → S)
    (hφa : ∀ x y, φ (K.add x y) = L.add (φ x) (φ y)) (hφn : ∀ x, φ (K.neg x) = L.neg (φ x))
    (hφr : ∀ s t x, φ (resF s t x) = resG s t (φ x)) (c : Nat → Nat → R) (b : Nat → R)
    (hb : ∀ i j, c i j = d0 K resF b i j) (i j : Nat) : φ (c i j) = d0 L resG (fun n => φ (b n)) i j := by
  rw [hb i j, d0_map K L resF resG φ hφa hφn hφr b i j]

end

end CechMap

#print axioms CechMap.d0_map
#print axioms CechMap.d1_map
#print axioms CechMap.cocycle_map
#print axioms CechMap.cob_map

/-
  ym/S2cMask — T27, cycle 30 (S2c, step 1): the ℤ₂ surface sum G as an explicit sum over plaquette subsets (Bool masks).
    masks k        all 2^k Bool lists of length k (true = the plaquette is in S)
    GM t n P m     the term of the subset m: t^|m| · [n + Σ_{q ∈ m} q even]
    G_eq           G t n P = Σ_{m ∈ masks |P|} GM t n P m
  The masks index plaquette subsets without duplicates even when P repeats a plaquette — the base for the component
  reindexing S ↦ (C, R) of S2c (YM_LOG cycles 28, 29).
  Lean 4 core only, proofs by hand, no axioms.
-/
import ym.StrongZ2

namespace S2cMask

open YMChain LinkIntegral GKS StrongZ2

variable {R : Type} (K : DetChain.CRing R)

def masks : Nat → List (List Bool)
  | 0 => [[]]
  | k + 1 => (masks k).map (fun m => false :: m) ++ (masks k).map (fun m => true :: m)

def GM (t : R) : List Nat → List (List Nat) → List Bool → R
  | n, [], _ => if evenAll n = true then K.one else K.zero
  | _, _ :: _, [] => K.zero
  | n, q :: P, b :: m => if b = true then K.mul t (GM t (zadd n q) P m) else GM t n P m

theorem G_eq (t : R) : ∀ (P : List (List Nat)) (n : List Nat), G K t n P = sumK K (fun m => GM K t n P m) (masks P.length)
  | [], n => by
    show (if evenAll n = true then K.one else K.zero) = K.add (if evenAll n = true then K.one else K.zero) K.zero
    exact (DetChain.add_zero' K _).symm
  | q :: P, n => by
    show K.add (G K t n P) (K.mul t (G K t (zadd n q) P)) = sumK K (fun m => GM K t n (q :: P) m)
      ((masks P.length).map (fun m => false :: m) ++ (masks P.length).map (fun m => true :: m))
    rw [sumK_append, sumK_map, sumK_map, G_eq t P n, G_eq t P (zadd n q), mul_sumK]
    rfl

end S2cMask

#print axioms S2cMask.masks
#print axioms S2cMask.GM
#print axioms S2cMask.G_eq

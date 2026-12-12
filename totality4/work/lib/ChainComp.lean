/-
  lib/ChainComp.lean — T46 shared library: chain maps compose (notation of lib/CochainMap; squares in action form).
    sq_comp     d' f = f2 d and d'' g = g2 d', with h acting as g ∘ f and h2 as g2 ∘ f2  ⇒  d'' h = h2 d
    sq_id       a matrix acting as the identity on both ends commutes with d
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.CochainMap

namespace LibChainComp
open DetChain LibSemi LibSum LibLegSum LibMat LibModFin LibCochainMap

variable {R : Type} (K : CRing R)

/-- **Composition of commuting squares.** Spots R^n →d R^m, R^n' →d' R^m', R^n'' →d'' R^m''. -/
theorem sq_comp (m n m' n' m'' n'' : Nat) (d d' d'' f f2 g g2 h h2 : Nat → Nat → R)
    (sqf : ∀ x i, i < m' → mvec (toSemi K) n' d' (mvec (toSemi K) n f x) i
      = mvec (toSemi K) m f2 (mvec (toSemi K) n d x) i)
    (sqg : ∀ y i, i < m'' → mvec (toSemi K) n'' d'' (mvec (toSemi K) n' g y) i
      = mvec (toSemi K) m' g2 (mvec (toSemi K) n' d' y) i)
    (hh : ∀ x j, j < n'' → mvec (toSemi K) n h x j = mvec (toSemi K) n' g (mvec (toSemi K) n f x) j)
    (hh2 : ∀ z i, i < m'' → mvec (toSemi K) m h2 z i = mvec (toSemi K) m' g2 (mvec (toSemi K) m f2 z) i)
    (x : Nat → R) (i : Nat) (hi : i < m'') :
    mvec (toSemi K) n'' d'' (mvec (toSemi K) n h x) i = mvec (toSemi K) m h2 (mvec (toSemi K) n d x) i := by
  rw [mvec_congr K n'' d'' _ _ (fun j hj => hh x j hj) i, sqg _ i hi,
    mvec_congr K m' g2 _ _ (fun j hj => sqf x j hj) i, hh2 _ i hi]

/-- **The identity is a chain map.** -/
theorem sq_id (m n : Nat) (d I I2 : Nat → Nat → R)
    (hI : ∀ x j, j < n → mvec (toSemi K) n I x j = x j)
    (hI2 : ∀ z i, i < m → mvec (toSemi K) m I2 z i = z i)
    (x : Nat → R) (i : Nat) (hi : i < m) :
    mvec (toSemi K) n d (mvec (toSemi K) n I x) i = mvec (toSemi K) m I2 (mvec (toSemi K) n d x) i := by
  rw [mvec_congr K n d _ _ (fun j hj => hI x j hj) i, hI2 _ i hi]

end LibChainComp

#print axioms LibChainComp.sq_comp
#print axioms LibChainComp.sq_id

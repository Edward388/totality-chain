/-
  ym/VGoodPair — T45, G69: every pair minor of a v-good list is nonnegative.
  With y = chi_1 x (y_0 = x_1, y_{u+1} = x_u + x_{u+2}) and D(u,v) = x_u y_v - x_v y_u:
    adjacent D(u,u+1) >= 0 is exactly the base condition (u = 0) or VV (u >= 1);
    the Pluecker identity x_v D(u,v+1) = x_u D(v,v+1) + x_{v+1} D(u,v) and x_v > 0 (v < length)
  give D(u,v) >= 0 for all u < v <= length. These are the atoms of the CB-M certificates.
  Lean 4 core only, no axioms.
-/
import ym.VGoodLC

namespace VGoodPair

open YMChain SU2Char HeatPair MigdalCone LinkIntegral

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- y = chi_1 x -/
def yv (X : List R) : Nat → R
  | 0 => co K X 1
  | u + 1 => K.add (co K X u) (co K X (u + 2))

/-- the pair minor D(u,v) = x_u y_v - x_v y_u -/
def dp (X : List R) (u v : Nat) : R :=
  K.add (K.mul (co K X u) (yv K X v)) (K.neg (K.mul (co K X v) (yv K X u)))

theorem adj_nn (X : List R) (hg : L1Full.Good K O X) : ∀ u, O.le K.zero (dp K X u (u + 1))
  | 0 => by
    have h := HeatV.sub_nn K O _ _ hg.2.2.2
    refine O.le_trans _ _ _ h (TripleE.le_of_eq' K O _ _ ?_)
    show _ = K.add (K.mul (co K X 0) (K.add (co K X 0) (co K X 2))) (K.neg (K.mul (co K X 1) (co K X 1)))
    lib_ring
  | m + 1 => by
    have h := HeatV.sub_nn K O _ _ (hg.2.2.1 m)
    refine O.le_trans _ _ _ h (TripleE.le_of_eq' K O _ _ ?_)
    show _ = K.add (K.mul (co K X (m + 1)) (K.add (co K X (m + 1)) (co K X (m + 3))))
      (K.neg (K.mul (co K X (m + 2)) (K.add (co K X m) (co K X (m + 2)))))
    lib_ring

/-- Pluecker: x_v D(u,v+1) = x_u D(v,v+1) + x_{v+1} D(u,v) -/
theorem pluecker (X : List R) (u v : Nat) :
    K.mul (dp K X u (v + 1)) (co K X v)
      = K.add (K.mul (co K X u) (dp K X v (v + 1))) (K.mul (co K X (v + 1)) (dp K X u v)) := by
  unfold dp
  lib_ring

/-- **pair minors of v-good lists**: D(u, u+k+1) >= 0 whenever u + k + 1 <= length -/
theorem pair_nn (X : List R) (hg : L1Full.Good K O X) :
    ∀ (k u : Nat), u + k + 1 ≤ X.length → O.le K.zero (dp K X u (u + k + 1))
  | 0, u, _ => adj_nn K O X hg u
  | k + 1, u, h => by
    have hv : u + k + 1 < X.length := h
    have ih := pair_nn X hg k u (Nat.le_of_lt hv)
    have ad := adj_nn K O X hg (u + k + 1)
    have xv0 := hg.1 (u + k + 1)
    have xvne := hg.2.1 (u + k + 1) hv
    have rhs : O.le K.zero (K.add (K.mul (co K X u) (dp K X (u + k + 1) (u + k + 1 + 1)))
        (K.mul (co K X (u + k + 1 + 1)) (dp K X u (u + k + 1)))) :=
      TopLC.add_nn K O _ _ (O.mul_nonneg _ _ (hg.1 u) ad) (O.mul_nonneg _ _ (hg.1 _) ih)
    rw [← pluecker K X u (u + k + 1)] at rhs
    apply O.pos_cancel _ _ _ xv0 xvne
    refine O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_) rhs
    lib_ring

end VGoodPair

#print axioms VGoodPair.adj_nn
#print axioms VGoodPair.pluecker
#print axioms VGoodPair.pair_nn

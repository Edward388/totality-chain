/-
  ym/DimPoly — T45C-CL1-G-c step 4: polynomial dimension growth gives the level hypothesis of ym/DimLev.
  If at level l there are n_l ≤ (l+1)^r irreducibles, each of dimension 0 ≤ d_{l,j} ≤ (l+1)^p (Weyl's formula gives
  such r, p for every compact simple group: r = rank, p = number of positive roots), then
      Σ_{j<n_l} d_{l,j}²  ≤  (2^{r+2p})^l,
  which is the hypothesis Σ_j d_{l,j}² ≤ B w^l of ym/DimLev.cone_lev with B = 1, w = 2^{r+2p}.
    sumR_const   Σ_{j<n} b = n b
    poly_geo     (l+1)^q ≤ (2^q)^l
    lev_poly     the bound above
  Lean 4 core only, no axioms.
-/
import ym.DimLev
import ym.Migdal

namespace DimPoly

open YMChain LinkIntegral ExpProdE SU2Char

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem sumR_const (b : R) : ∀ n, sumR K (fun _ => b) n = K.mul (cN K n) b
  | 0 => by show K.zero = K.mul K.zero b; lib_ring
  | n + 1 => by
    show K.add (sumR K (fun _ => b) n) b = K.mul (cN K (n + 1)) b
    rw [sumR_const b n, SU2Char.cN_add K n 1, SU2CharExp.cN_one K]
    generalize cN K n = c; lib_ring

theorem poly_geo (h1 : O.le K.zero K.one) (q l : Nat) :
    O.le (pwR K (cN K (l + 1)) q) (pwR K (pwR K (SU2Strong4D.two K) q) l) := by
  have m := GapWilsonLim.pw_mono' K O h1 (cN K (l + 1)) (pwR K (SU2Strong4D.two K) l)
    (SU2CharExp.cN_nn K O h1 (l + 1)) (ConeBound.cN_le_pow2 K O h1 l) q
  rw [Migdal.pw_pw K] at m
  rw [Migdal.pw_pw K, Nat.mul_comm q l]
  exact m

theorem lev_poly (h1 : O.le K.zero K.one) (r p l nl : Nat) (d : Nat → R) (hd0 : ∀ j, O.le K.zero (d j))
    (hd : ∀ j, O.le (d j) (pwR K (cN K (l + 1)) p)) (hn : O.le (cN K nl) (pwR K (cN K (l + 1)) r)) :
    O.le (sumR K (fun j => K.mul (d j) (d j)) nl) (pwR K (pwR K (SU2Strong4D.two K) (r + (p + p))) l) := by
  have x0 := SU2CharExp.cN_nn K O h1 (l + 1)
  have P := AreaLower.pw_nn K O _ x0 h1 p
  have s1 := FusionCone.sumR_mono K O (fun j => K.mul (d j) (d j))
    (fun _ => K.mul (pwR K (cN K (l + 1)) p) (pwR K (cN K (l + 1)) p))
    (fun j => ConeGap.le_mul_both K O _ _ _ _ P (hd0 j) (hd j) (hd j)) nl
  rw [sumR_const K _ nl] at s1
  have s2 := O.mul_le_mul_right _ _ _ hn (O.mul_nonneg _ _ P P)
  have e : K.mul (pwR K (cN K (l + 1)) r) (K.mul (pwR K (cN K (l + 1)) p) (pwR K (cN K (l + 1)) p)) =
      pwR K (cN K (l + 1)) (r + (p + p)) := by
    rw [GKS.pwR_add K _ r (p + p), GKS.pwR_add K _ p p]
  rw [e] at s2
  exact O.le_trans _ _ _ s1 (O.le_trans _ _ _ s2 (poly_geo K O h1 (r + (p + p)) l))

end DimPoly

#print axioms DimPoly.sumR_const
#print axioms DimPoly.poly_geo
#print axioms DimPoly.lev_poly

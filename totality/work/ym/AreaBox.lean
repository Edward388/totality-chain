/-
  ym/AreaBox — T27, cycle 72: **the ℤ₂ lattice gauge theory area law on the hypercubic box, no hypotheses but strong coupling**.
  Box n^(k+2) in d ≥ 2 directions with all its plaquettes (PB), R×T loop with corner 0 :: 0 :: r (R, T < n), D = 2(d − 1),
  s = 2^(4D)·t, s + s ≤ 1:
      N_W ≤ 2^(D|supp W|+1) · (s^(RT) + s^(RT)) · Z,   i.e.  ⟨W_{R×T}⟩ ≤ 2^(D|supp W|+2) (2^(8(d−1)) t)^(RT)
  uniformly in the box size n.
  Lean 4 core only, proofs by hand, no axioms.
-/
import ym.BoxDeg

namespace AreaBox

open YMChain LinkIntegral GKS StrongZ2 LatEnc LoopDot AreaRT PlaqSize BoxPlaq BoxDeg AnimalDeg AnimalArea AreaExp

section Main
variable {R' : Type} (K : DetChain.CRing R') (O : ORing K)

/-- **⟨W_{R×T}⟩ ≤ 2^(D|supp W|+2) (2^(4D) t)^(RT) on the full box, D = 2(d − 1).** -/
theorem area_box (h1 : O.le K.zero K.one) (t : R') (ht : O.le K.zero t) (n d k R T D : Nat) (r : List Nat)
    (hR : R + 1 ≤ n) (hT : T + 1 ≤ n) (hr : r.length = k) (hrv : allLt n r) (hd : 2 ≤ d) (hD : D + 2 = d + d)
    (hs : O.le (K.add (K.mul (nsm K (2 ^ (D * 4)) K.one) t) (K.mul (nsm K (2 ^ (D * 4)) K.one) t)) K.one) :
    O.le (N K t (Lt n d k) (Wv n d k R T r) (PB n d k))
      (K.mul (K.mul (nsm K (2 ^ (D * nz (Wv n d k R T r) + 1)) K.one)
        (K.add (pwR K (K.mul (nsm K (2 ^ (D * 4)) K.one) t) (R * T)) (pwR K (K.mul (nsm K (2 ^ (D * 4)) K.one) t) (R * T))))
        (N K t (Lt n d k) (StrongZ2.zl (Lt n d k)) (PB n d k))) :=
  area_RT4 K O h1 t ht n d k R T r hR hT hr hrv hd (PB n d k) (PB_plaq n d k) D
    (box_degV n d k D (Nat.le_trans (Nat.le_succ 1) hd) hD) hs

end Main

end AreaBox

#print axioms AreaBox.area_box

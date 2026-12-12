/-
  bsd/TorStep2.lean — T39 goal G906a4-3b⁶: the E[2]-translation height bound in squared form for T = (0, 0) and
  T = (−n, 0), over the integers (bsd/TorStep has T = (n, 0)). For x(P) = u/d² with u², d⁴ ≤ M and x(P + T) = U/D²
  in lowest terms:
    T = (0, 0):   U·u = −n²d²·D²                 ⇒  (D²)² ≤ M,             U² ≤ n⁴·M
    T = (−n, 0):  U·(u + nd²) = −n(u − nd²)·D²     ⇒  (D²)² ≤ 2(1 + n²)M,    U² ≤ 2n²(1 + n²)M
  Lean 4 core plus bsd/TorStep, bsd/TorInt.
-/
import bsd.TorStep
import bsd.TorInt

namespace TorStep2
open DetChain NSChain LibGcd LibInt IntOrd DyadicLarge TorStep

theorem tor0_den_sq (u d n U D s t M : Int) (q c : Nat) (hc : s * U + t * D = 1)
    (h : U * u = -(n * n * (d * d)) * (D * D))
    (hD : D * D = Int.ofNat q ∨ D * D = -Int.ofNat q) (ha : u = Int.ofNat c ∨ u = -Int.ofNat c) (hc0 : 0 < c)
    (hu : Le intR intCone (u * u) M) : Le intR intCone ((D * D) * (D * D)) M :=
  le_trans' intR intCone _ _ _ (sq_le_of_dvd (D * D) u q c (TorInt.tor0_den u d n U D s t hc h) hD ha hc0) hu

theorem tor0_num_sq (u d n U D s t M : Int) (q c : Nat) (hc : s * U + t * D = 1)
    (h : U * u = -(n * n * (d * d)) * (D * D))
    (hU : U = Int.ofNat q ∨ U = -Int.ofNat q)
    (hb : n * n * (d * d) = Int.ofNat c ∨ n * n * (d * d) = -Int.ofNat c) (hc0 : 0 < c)
    (he : Le intR intCone ((d * d) * (d * d)) M) :
    Le intR intCone (U * U) (intR.mul (intR.mul (intR.mul n n) (intR.mul n n)) M) := by
  have l1 := sq_le_of_dvd U _ q c (TorInt.tor0_num u d n U D s t hc h) hU hb hc0
  have l2 := TorHeight.numO_le intR intCone n (d * d) M he
  have e : n * n * (d * d) * (n * n * (d * d))
      = intR.mul (intR.neg (intR.mul (intR.mul n n) (d * d))) (intR.neg (intR.mul (intR.mul n n) (d * d))) := by
    show n * n * (d * d) * (n * n * (d * d)) = (-(n * n * (d * d))) * (-(n * n * (d * d)))
    lib_int
  rw [e] at l1
  exact le_trans' intR intCone _ _ _ l1 l2

theorem torM_den_sq (u d n U D s t M : Int) (q c : Nat) (hc : s * U + t * D = 1)
    (h : U * (u + n * (d * d)) = -(n * (u - n * (d * d))) * (D * D))
    (hD : D * D = Int.ofNat q ∨ D * D = -Int.ofNat q)
    (ha : u + n * (d * d) = Int.ofNat c ∨ u + n * (d * d) = -Int.ofNat c) (hc0 : 0 < c)
    (hu : Le intR intCone (u * u) M) (he : Le intR intCone ((d * d) * (d * d)) M) :
    Le intR intCone ((D * D) * (D * D)) (intR.mul (intR.add intR.one intR.one) (intR.add M (intR.mul (intR.mul n n) M))) := by
  have l1 := sq_le_of_dvd (D * D) _ q c (TorIntN.cross_div U D _ _ s t hc h).1 hD ha hc0
  have l2 := TorHeight.denB_le intR intCone n u (d * d) M hu he
  exact le_trans' intR intCone _ _ _ l1 l2

theorem torM_num_sq (u d n U D s t M : Int) (q c : Nat) (hc : s * U + t * D = 1)
    (h : U * (u + n * (d * d)) = -(n * (u - n * (d * d))) * (D * D))
    (hU : U = Int.ofNat q ∨ U = -Int.ofNat q)
    (hb : -(n * (u - n * (d * d))) = Int.ofNat c ∨ -(n * (u - n * (d * d))) = -Int.ofNat c) (hc0 : 0 < c)
    (hu : Le intR intCone (u * u) M) (he : Le intR intCone ((d * d) * (d * d)) M) :
    Le intR intCone (U * U)
      (intR.mul (intR.add (intR.mul n n) (intR.mul n n)) (intR.add M (intR.mul (intR.mul n n) M))) := by
  have l1 := sq_le_of_dvd U _ q c (TorIntN.cross_div U D _ _ s t hc h).2 hU hb hc0
  have l2 := TorHeight.numB_le intR intCone n u (d * d) M hu he
  have e : -(n * (u - n * (d * d))) * -(n * (u - n * (d * d)))
      = intR.mul (intR.mul n (intR.add (intR.mul n (d * d)) (intR.neg u)))
          (intR.mul n (intR.add (intR.mul n (d * d)) (intR.neg u))) := by
    show -(n * (u - n * (d * d))) * -(n * (u - n * (d * d))) = (n * (n * (d * d) + -u)) * (n * (n * (d * d) + -u))
    lib_int
  rw [e] at l1
  exact le_trans' intR intCone _ _ _ l1 l2

end TorStep2

#print axioms TorStep2.tor0_den_sq
#print axioms TorStep2.tor0_num_sq
#print axioms TorStep2.torM_den_sq
#print axioms TorStep2.torM_num_sq

/-
  bsd/TorStep.lean — T39 goal G906a4-3b⁵: the E[2]-translation height bound on E_n in squared form, over the integers.
  For x(P) = u/d² with u², d⁴ ≤ M and x(P + T) = U/D² in lowest terms:
    T = (n, 0):  U·(u − nd²) = n(u + nd²)·D²  ⇒  (D²)² ≤ 2(1 + n²)M  and  U² ≤ 2n²(1 + n²)M,
  using bsd/TorIntN (D² ∣ u − nd², U ∣ n(u + nd²)), divisibility to squared size, and bsd/TorHeight (denA_le, numA_le).
  Signs are given as ofNat cases (|a| = c > 0).
    sq_mono       0 ≤ q ≤ c  ⇒  q² ≤ c²
    sq_le_of_dvd  x ∣ a, a ≠ 0  ⇒  x² ≤ a²
    torN_den_sq, torN_num_sq
  Lean 4 core plus bsd/TorIntN, bsd/TorSize, bsd/TorHeight.
-/
import bsd.TorIntN
import bsd.TorSize
import bsd.TorHeight

namespace TorStep
open DetChain NSChain LibGcd LibInt IntOrd DyadicLarge

theorem sq_mono (q c : Nat) (h : Le intR intCone (Int.ofNat q) (Int.ofNat c)) :
    Le intR intCone (Int.ofNat q * Int.ofNat q) (Int.ofNat c * Int.ofNat c) := by
  cases h with
  | intro d hd =>
    cases hd.1 with
    | intro k hk =>
      refine ⟨Int.ofNat q * d + Int.ofNat q * d + d * d, ?_, ?_⟩
      · rw [hk]
        exact ⟨q * k + q * k + k * k, rfl⟩
      · have e : Int.ofNat c = Int.ofNat q + d := hd.2.symm
        show Int.ofNat q * Int.ofNat q + (Int.ofNat q * d + Int.ofNat q * d + d * d) = Int.ofNat c * Int.ofNat c
        rw [e]
        lib_int

theorem sq_ofNat (x : Int) (q : Nat) (h : x = Int.ofNat q ∨ x = -Int.ofNat q) : x * x = Int.ofNat q * Int.ofNat q := by
  cases h with
  | inl e => rw [e]
  | inr e => rw [e]; lib_int

theorem sq_le_of_dvd (x a : Int) (q c : Nat) (h : IDv x a) (hx : x = Int.ofNat q ∨ x = -Int.ofNat q)
    (ha : a = Int.ofNat c ∨ a = -Int.ofNat c) (hc : 0 < c) : Le intR intCone (x * x) (a * a) := by
  have l := TorSize.abs_dvd_le x a q c h hx ha hc
  rw [sq_ofNat x q hx, sq_ofNat a c ha]
  exact sq_mono q c l

theorem torN_den_sq (u d n U D s t M : Int) (q c : Nat) (hc : s * U + t * D = 1)
    (h : U * (u - n * (d * d)) = n * (u + n * (d * d)) * (D * D))
    (hD : D * D = Int.ofNat q ∨ D * D = -Int.ofNat q)
    (ha : u - n * (d * d) = Int.ofNat c ∨ u - n * (d * d) = -Int.ofNat c) (hc0 : 0 < c)
    (hu : Le intR intCone (u * u) M) (he : Le intR intCone ((d * d) * (d * d)) M) :
    Le intR intCone ((D * D) * (D * D)) (intR.mul (intR.add intR.one intR.one) (intR.add M (intR.mul (intR.mul n n) M))) := by
  have l1 := sq_le_of_dvd (D * D) _ q c (TorIntN.torN_den u d n U D s t hc h) hD ha hc0
  have l2 := TorHeight.denA_le intR intCone n u (d * d) M hu he
  have e : (u - n * (d * d)) * (u - n * (d * d))
      = intR.mul (intR.add u (intR.neg (intR.mul n (d * d)))) (intR.add u (intR.neg (intR.mul n (d * d)))) := by
    show (u - n * (d * d)) * (u - n * (d * d)) = (u + -(n * (d * d))) * (u + -(n * (d * d)))
    lib_int
  rw [e] at l1
  exact le_trans' intR intCone _ _ _ l1 l2

theorem torN_num_sq (u d n U D s t M : Int) (q c : Nat) (hc : s * U + t * D = 1)
    (h : U * (u - n * (d * d)) = n * (u + n * (d * d)) * (D * D))
    (hU : U = Int.ofNat q ∨ U = -Int.ofNat q)
    (hb : n * (u + n * (d * d)) = Int.ofNat c ∨ n * (u + n * (d * d)) = -Int.ofNat c) (hc0 : 0 < c)
    (hu : Le intR intCone (u * u) M) (he : Le intR intCone ((d * d) * (d * d)) M) :
    Le intR intCone (U * U)
      (intR.mul (intR.add (intR.mul n n) (intR.mul n n)) (intR.add M (intR.mul (intR.mul n n) M))) := by
  have l1 := sq_le_of_dvd U _ q c (TorIntN.torN_num u d n U D s t hc h) hU hb hc0
  have l2 := TorHeight.numA_le intR intCone n u (d * d) M hu he
  exact le_trans' intR intCone _ _ _ l1 l2

end TorStep

#print axioms TorStep.sq_mono
#print axioms TorStep.sq_ofNat
#print axioms TorStep.sq_le_of_dvd
#print axioms TorStep.torN_den_sq
#print axioms TorStep.torN_num_sq

/-
  bsd/TorSize.lean — T39 goal G906a4-3b⁗: divisibility to size for the translated point. Signs are written out:
  an integer a with |a| = c is a = ofNat c or a = −ofNat c.
    idv_neg_r     x ∣ −y  ⇒  x ∣ y
    idv_neg_l     −x ∣ y  ⇒  x ∣ y
    sq_dvd_le     D² ∣ a, |a| = c > 0  ⇒  D² ≤ c          (denominator of x(P + T))
    abs_dvd_le    U ∣ b, |U| = q, |b| = c > 0  ⇒  q ≤ c   (numerator of x(P + T))
  With bsd/TorInt (T = (0,0): D² ∣ u, U ∣ n²d²) and bsd/TorIntN (T = (±n,0): D² ∣ u ∓ nd², U ∣ n(u ± nd²)) this gives
  H(P + T) ≤ (|n| + n²)·H(P) once |u ∓ nd²| ≤ |u| + |n|d².
  Lean 4 core plus bsd/DescInt.
-/
import bsd.DescInt

namespace TorSize
open DetChain NSChain LibGcd LibInt IntOrd

theorem idv_neg_r {x y : Int} (h : IDv x (-y)) : IDv x y := by
  cases h with
  | intro k hk => exact ⟨-k, by
      have e : y = -(-y) := by lib_int
      rw [e, hk]
      lib_int⟩

theorem idv_neg_l {x y : Int} (h : IDv (-x) y) : IDv x y := by
  cases h with
  | intro k hk => exact ⟨-k, by rw [hk]; lib_int⟩

theorem sq_dvd_le (D a : Int) (c : Nat) (h : IDv (D * D) a) (ha : a = Int.ofNat c ∨ a = -Int.ofNat c)
    (hc : 0 < c) : Le intR intCone (D * D) (Int.ofNat c) := by
  cases nn_sq' D with
  | intro q hq =>
    have h' : IDv (Int.ofNat q) (Int.ofNat c) := by
      rw [← hq]
      cases ha with
      | inl e => rw [e] at h; exact h
      | inr e =>
        rw [e] at h
        exact idv_neg_r h
    rw [hq]
    exact DescInt.int_dvd_le h' hc

theorem abs_dvd_le (U b : Int) (q c : Nat) (h : IDv U b) (hU : U = Int.ofNat q ∨ U = -Int.ofNat q)
    (hb : b = Int.ofNat c ∨ b = -Int.ofNat c) (hc : 0 < c) : Le intR intCone (Int.ofNat q) (Int.ofNat c) := by
  have h1 : IDv (Int.ofNat q) b := by
    cases hU with
    | inl e => rw [e] at h; exact h
    | inr e => rw [e] at h; exact idv_neg_l h
  have h2 : IDv (Int.ofNat q) (Int.ofNat c) := by
    cases hb with
    | inl e => rw [e] at h1; exact h1
    | inr e => rw [e] at h1; exact idv_neg_r h1
  exact DescInt.int_dvd_le h2 hc

end TorSize

#print axioms TorSize.idv_neg_r
#print axioms TorSize.idv_neg_l
#print axioms TorSize.sq_dvd_le
#print axioms TorSize.abs_dvd_le

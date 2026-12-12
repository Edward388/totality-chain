/-
  lang/TeichUnits — T49 (O3') (i'): **differences of distinct powers of a Teichmüller root are units in ℤ/p^k**.
  M + 1 = p·k', (p·1)^n = 0 in ℤ/M, z ∈ ℤ/M with red(z) of exact order ℓ = m + 3 in 𝔽_p. For 0 ≤ a < b < ℓ:
    red_ne     red(z^a) ≠ red(z^b)                  (SymProdZ.small_eq)
    diff_unit  z^a − z^b is a unit                   (UnitPk.unit_pk)
  This gives UnitRoots.UDist for the points z^c (PtsDist) and the unit z^c − 1 (a = 0) for GsUnit.
  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import lang.UnitPk
import lang.SymProdZ
import lang.RedPN

namespace TeichUnits

open FTAChain ZMod YMChain FiniteRecChain DetChain Frobenius

variable (J M k' n m : Nat) (hpr : ∀ d, Dv d (J + 1 + 1) → d = 1 ∨ d = J + 1 + 1)
  (hk : M + 1 = (J + 1 + 1) * k') (hPn : pw (ring M) (ExactP2.P J M) n = (ring M).zero)
  (z : Zp M) (hz : OrdMul.Ord (ring (J + 1)) (RedP2.red J M z) (m + 1 + 1 + 1))

include hk hz in
theorem red_ne (a b : Nat) (hab : a < b) (hb : b < m + 1 + 1 + 1) :
    RedP2.red J M ((ring M).add (pw (ring M) z a) ((ring M).neg (pw (ring M) z b))) ≠ (ring (J + 1)).zero := by
  intro h
  have hneg : ∀ v : Zp M, RedP2.red J M ((ring M).neg v) = (ring (J + 1)).neg (RedP2.red J M v) := fun v => by
    have h0 := RedP2.red_add J M k' hk v ((ring M).neg v)
    rw [show (ring M).add v ((ring M).neg v) = (ring M).zero by lib_ring, RedP2.red_zero J M k' hk] at h0
    calc RedP2.red J M ((ring M).neg v)
        = (ring (J + 1)).add (ring (J + 1)).zero ((ring (J + 1)).neg (RedP2.red J M v)) := by rw [h0]; lib_ring
      _ = _ := by lib_ring
  rw [RedP2.red_add J M k' hk, hneg, RedPN.r_pw J M k' hk, RedPN.r_pw J M k' hk] at h
  have he : pw (ring (J + 1)) (RedP2.red J M z) a = pw (ring (J + 1)) (RedP2.red J M z) b := by
    calc pw (ring (J + 1)) (RedP2.red J M z) a
        = (ring (J + 1)).add ((ring (J + 1)).add (pw (ring (J + 1)) (RedP2.red J M z) a)
            ((ring (J + 1)).neg (pw (ring (J + 1)) (RedP2.red J M z) b))) (pw (ring (J + 1)) (RedP2.red J M z) b) := by
          lib_ring
      _ = (ring (J + 1)).add (ring (J + 1)).zero (pw (ring (J + 1)) (RedP2.red J M z) b) := by rw [h]
      _ = _ := by lib_ring
  have := SymProdZ.small_eq m (ring (J + 1)) _ hz a b hb (Nat.le_of_lt hab) he
  rw [this] at hab
  exact Nat.lt_irrefl b hab

include hpr hk hPn hz in
/-- **z^a − z^b is a unit in ℤ/p^k** (0 ≤ a < b < ℓ). -/
theorem diff_unit (a b : Nat) (hab : a < b) (hb : b < m + 1 + 1 + 1) :
    ∃ w, (ring M).mul ((ring M).add (pw (ring M) z a) ((ring M).neg (pw (ring M) z b))) w = (ring M).one :=
  UnitPk.unit_pk J M k' n hpr hk hPn _ (red_ne J M k' m hk z hz a b hab hb)

end TeichUnits

#print axioms TeichUnits.red_ne
#print axioms TeichUnits.diff_unit

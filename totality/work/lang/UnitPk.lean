/-
  lang/UnitPk — T49 (O3') (i') (c): **units of ℤ/p^k**: red(x) ≠ 0 in 𝔽_p ⇒ x is a unit in ℤ/M whenever
  M + 1 = p·k' and (p·1)^n = 0 in ℤ/M (e.g. M + 1 = p^n).
    one_add_unit   P^n = 0 ⇒ (1 + P t)·Σ_(i<n) (−P t)^i = 1     (CycEis.gs_mul with w = −Pt)
    unit_pk        red(x) ≠ 0 ⇒ x·w = 1 for some w            (lift of red(x)^(−1), then one_add_unit)
  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import lang.ExactP2
import lang.GsUnit

namespace UnitPk

open FTAChain ZMod YMChain FiniteRecChain DetChain Frobenius

theorem one_add_unit {S : Type} (E : CRing S) (P t : S) (n : Nat) (hP : pw E P n = E.zero) :
    E.mul (E.add E.one (E.mul P t)) (CycChar.gs E (E.neg (E.mul P t)) n) = E.one := by
  have h := CycEis.gs_mul E (E.neg (E.mul P t)) n
  have hn : pw E (E.neg (E.mul P t)) n = E.zero := by
    rw [show E.neg (E.mul P t) = E.mul P (E.neg t) by lib_ring, pw_mul, hP]
    lib_ring
  rw [hn] at h
  calc E.mul (E.add E.one (E.mul P t)) (CycChar.gs E (E.neg (E.mul P t)) n)
      = E.neg (E.mul (E.add (E.neg (E.mul P t)) (E.neg E.one)) (CycChar.gs E (E.neg (E.mul P t)) n)) := by lib_ring
    _ = E.neg (E.add E.zero (E.neg E.one)) := by rw [h]
    _ = E.one := by lib_ring

/-- **red(x) ≠ 0 ⇒ x is a unit in ℤ/M** (M + 1 = p·k', (p·1)^n = 0). -/
theorem unit_pk (J M k' n : Nat) (hpr : ∀ d, Dv d (J + 1 + 1) → d = 1 ∨ d = J + 1 + 1)
    (hk : M + 1 = (J + 1 + 1) * k') (hPn : pw (ring M) (ExactP2.P J M) n = (ring M).zero)
    (x : Zp M) (hx : RedP2.red J M x ≠ (ring (J + 1)).zero) : ∃ w, (ring M).mul x w = (ring M).one := by
  have hinv := inv_exists J hpr (RedP2.red J M x) hx
  let y : Zp M := mk M (pw (ring (J + 1)) (RedP2.red J M x) J).val
  have hy : RedP2.red J M y = pw (ring (J + 1)) (RedP2.red J M x) J := Subtype.ext (by
    show md (J + 1) (md M (pw (ring (J + 1)) (RedP2.red J M x) J).val) = (pw (ring (J + 1)) (RedP2.red J M x) J).val
    rw [RedP2.mdmd J M k' hk]
    exact md_small (J + 1) _ (pw (ring (J + 1)) (RedP2.red J M x) J).property)
  have hneg : ∀ v : Zp M, RedP2.red J M ((ring M).neg v) = (ring (J + 1)).neg (RedP2.red J M v) := fun v => by
    have h0 := RedP2.red_add J M k' hk v ((ring M).neg v)
    rw [show (ring M).add v ((ring M).neg v) = (ring M).zero by lib_ring, RedP2.red_zero J M k' hk] at h0
    calc RedP2.red J M ((ring M).neg v)
        = (ring (J + 1)).add (ring (J + 1)).zero ((ring (J + 1)).neg (RedP2.red J M v)) := by rw [h0]; lib_ring
      _ = _ := by lib_ring
  have h0 : RedP2.red J M ((ring M).add ((ring M).mul x y) ((ring M).neg (ring M).one)) = (ring (J + 1)).zero := by
    rw [RedP2.red_add J M k' hk, RedP2.red_mul J M k' hk, hneg, RedP2.red_one J M k' hk, hy]
    calc (ring (J + 1)).add ((ring (J + 1)).mul (RedP2.red J M x) (pw (ring (J + 1)) (RedP2.red J M x) J))
          ((ring (J + 1)).neg (ring (J + 1)).one)
        = (ring (J + 1)).add ((ring (J + 1)).mul (pw (ring (J + 1)) (RedP2.red J M x) J) (RedP2.red J M x))
          ((ring (J + 1)).neg (ring (J + 1)).one) := by lib_ring
      _ = (ring (J + 1)).zero := by rw [hinv]; lib_ring
  obtain ⟨t, ht⟩ := RedP2.red_ker J M _ h0
  have hu := one_add_unit (ring M) (ExactP2.P J M) t n hPn
  refine ⟨(ring M).mul y (CycChar.gs (ring M) ((ring M).neg ((ring M).mul (ExactP2.P J M) t)) n), ?_⟩
  have hxy : (ring M).mul x y = (ring M).add (ring M).one ((ring M).mul (ExactP2.P J M) t) := by
    calc (ring M).mul x y = (ring M).add ((ring M).add ((ring M).mul x y) ((ring M).neg (ring M).one)) (ring M).one := by
          lib_ring
      _ = (ring M).add ((ring M).mul (ExactP2.P J M) t) (ring M).one :=
          congrArg (fun z => (ring M).add z (ring M).one) ht
      _ = _ := by lib_ring
  calc (ring M).mul x ((ring M).mul y (CycChar.gs (ring M) ((ring M).neg ((ring M).mul (ExactP2.P J M) t)) n))
      = (ring M).mul ((ring M).mul x y) (CycChar.gs (ring M) ((ring M).neg ((ring M).mul (ExactP2.P J M) t)) n) := by
        lib_ring
    _ = (ring M).one := by rw [hxy]; exact hu

end UnitPk

#print axioms UnitPk.one_add_unit
#print axioms UnitPk.unit_pk

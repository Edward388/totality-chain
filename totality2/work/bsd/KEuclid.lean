/-
  bsd/KEuclid.lean — BSD goal T39F-E1c-2 (second piece): the Euclidean algorithm with Bezout coefficients in the
  ring ℚ[t] of normalized polynomials (bsd/PolyRing): for all a, b there are d, u, v with
      d = u·a + v·b,   d | a,   d | b,   and d = 0 only if a = b = 0,
  by division with remainder (bsd/KDiv.div_spec) and induction on the length of b. The ring identities are
  proved by lib_ring over pRing.
    pdiv, zero_of_nil, bez
  Lean 4 core plus bsd/KDiv. Proofs by hand.
-/
import bsd.KDiv

namespace KEuclid
open LibRat Open.RQ Open.BSDF Contrib.Edward388.T39FE3 KPoly KRed KRem KRing PolyRing KDiv DetChain

local notation "Ad" => pRing.add
local notation "Mu" => pRing.mul

/-- **Division with remainder in Pt**: a = r + q·b with r shorter than b. -/
theorem pdiv (a b : PolyRing.Pt) (m : Nat) (hb : b.1.length = m + 1) :
    ∃ q r : PolyRing.Pt, Ad r (Mu q b) = a ∧ r.1.length < m + 1 := by
  have hb' : (pnorm b.1).length = m + 1 := by rw [b.2]; exact hb
  obtain ⟨⟨q, hq⟩, hl, hn⟩ := div_spec b.1 m hb' a.1
  refine ⟨⟨pnorm q, pn q⟩, ⟨pmod (monicOf b.1) a.1, hn⟩, ?_, hl⟩
  apply Subtype.ext
  show pnorm (padd (pmod (monicOf b.1) a.1) (pnorm (pmul (pnorm q) b.1))) = a.1
  exact (canon_eq _ _ (ceq_trans (padd_congr (ceq_refl _) (ceq_trans (cpn _) (pmul_congrL b.1 _ _ (cpn q))))
    (ceq_symm hq))).trans a.2

/-- An element with the empty list is the zero of pRing. -/
theorem zero_of_nil (b : PolyRing.Pt) (h : b.1 = []) : b = pRing.zero := Subtype.ext h

/-- **Bezout**: d = u·a + v·b divides a and b, and d = 0 only if a = b = 0. -/
theorem bez : ∀ (n : Nat) (a b : PolyRing.Pt), b.1.length ≤ n →
    ∃ d u v : PolyRing.Pt, d = Ad (Mu u a) (Mu v b) ∧ (∃ c, a = Mu c d) ∧ (∃ c, b = Mu c d) ∧
      (d.1 = [] → a.1 = [] ∧ b.1 = [])
  | n, a, ⟨[], hb⟩, _ => by
    have e : (⟨[], hb⟩ : PolyRing.Pt) = pRing.zero := Subtype.ext rfl
    rw [e]
    refine ⟨a, pRing.one, pRing.zero, ?_, ⟨pRing.one, ?_⟩, ⟨pRing.zero, ?_⟩, fun hd => ⟨hd, rfl⟩⟩
    · lib_ring
    · lib_ring
    · lib_ring
  | 0, _, ⟨x :: l, _⟩, h => (Nat.not_succ_le_zero _ h).elim
  | n + 1, a, ⟨x :: l, hb⟩, h => by
    obtain ⟨q, r, har, hr⟩ := pdiv a ⟨x :: l, hb⟩ l.length rfl
    have hrn : r.1.length ≤ n := Nat.le_trans (Nat.le_of_lt_succ hr) (Nat.le_of_succ_le_succ h)
    obtain ⟨d, u, v, ed, ⟨c1, hc1⟩, ⟨c2, hc2⟩, hz⟩ := bez n ⟨x :: l, hb⟩ r hrn
    refine ⟨d, v, Ad u (pRing.neg (Mu v q)), ?_, ⟨Ad c2 (Mu q c1), ?_⟩, ⟨c1, hc1⟩, fun hd => ?_⟩
    · rw [ed, ← har]
      lib_ring
    · rw [← har, hc2]
      rw [hc1]
      lib_ring
    · exact nomatch (hz hd).1

end KEuclid

#print axioms KEuclid.pdiv
#print axioms KEuclid.zero_of_nil
#print axioms KEuclid.bez

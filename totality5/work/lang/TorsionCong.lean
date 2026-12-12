/-
  lang/TorsionCong — T43, cycle 392: the torsion results as congruences for a_p := p − #E_aff(𝔽_p) (so #E(𝔽_p) = p + 1 − a_p):
  a_p ≡ p + 1 (mod N) for the order-N families of G5 (N = 2, 3, 4, 5, 6, 7) and for 11a (N = 5, lang/G4Count); a_p ≡ p + 1 (mod 4) with full 2-torsion (lang/FullTwo).
  Lean 4 core only, proofs by hand (lib_int), no axioms.
-/
import lang.G5Two
import lang.G5Tate3
import lang.T4Count
import lang.T5Done
import lang.T6Final
import lang.G7Final
import lang.G4Count
import lang.FullTwo

namespace TorsionCong

open FTAChain ZMod YMChain FiniteRecChain

variable (m : Nat)

theorem ap_cong (P Sm n : Int) (h : ∃ k : Int, 1 + Sm = n * k) : ∃ k : Int, (P + 1) - (P - Sm) = n * k := by
  match h with
  | ⟨k, hk⟩ => exact ⟨k, by rw [show (P + 1) - (P - Sm) = 1 + Sm by lib_int]; exact hk⟩

/-- a_p ≡ p + 1 (mod 2) for the family of `G5Two.g2`, with a_p := p − #E_aff(𝔽_p). -/
theorem ap_g2 (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (a b : Zp (2 * m + 1 + 1)) (hb : b ≠ (ring (2 * m + 1 + 1)).zero) (h2 : (ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one ≠ (ring (2 * m + 1 + 1)).zero)
    (hd : (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul a a) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)) b)) ≠ (ring (2 * m + 1 + 1)).zero) :
    ∃ k : Int, (Int.ofNat (2 * m + 1 + 1 + 1) + 1) - (Int.ofNat (2 * m + 1 + 1 + 1) - sumK LibInt.intR (G5Two.cnt2 m a b) (Pairs.pL m)) = 2 * k :=
  ap_cong _ _ 2 (G5Two.g2 m hpr a b hb h2 hd)

/-- a_p ≡ p + 1 (mod 3) for the family of `G5Tate3.g5`, with a_p := p − #E_aff(𝔽_p). -/
theorem ap_g5 (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (a b : Zp (2 * m + 1 + 1)) (hb : b ≠ (ring (2 * m + 1 + 1)).zero) (hd : G5Tate3.d27 m a b ≠ (ring (2 * m + 1 + 1)).zero) :
    ∃ k : Int, (Int.ofNat (2 * m + 1 + 1 + 1) + 1) - (Int.ofNat (2 * m + 1 + 1 + 1) - sumK LibInt.intR (G5Tate3.cnt3 m a b) (Pairs.pL m)) = 3 * k :=
  ap_cong _ _ 3 (G5Tate3.g5 m hpr a b hb hd)

/-- a_p ≡ p + 1 (mod 4) for the family of `T4LF.g4t`, with a_p := p − #E_aff(𝔽_p). -/
theorem ap_g4t (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (a : Zp (2 * m + 1 + 1)) (ht0 : a ≠ (ring (2 * m + 1 + 1)).zero) (h2 : (ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one ≠ (ring (2 * m + 1 + 1)).zero) (hD : (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)))) (a)) ((ring (2 * m + 1 + 1)).one) ≠ (ring (2 * m + 1 + 1)).zero) :
    ∃ k : Int, (Int.ofNat (2 * m + 1 + 1 + 1) + 1) - (Int.ofNat (2 * m + 1 + 1 + 1) - sumK LibInt.intR (T4LF.cnt4 m a) (Pairs.pL m)) = 4 * k :=
  ap_cong _ _ 4 (T4LF.g4t m hpr a ht0 h2 hD)

/-- a_p ≡ p + 1 (mod 5) for the family of `T5LF.g5t`, with a_p := p − #E_aff(𝔽_p). -/
theorem ap_g5t (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (a : Zp (2 * m + 1 + 1)) (ht0 : a ≠ (ring (2 * m + 1 + 1)).zero)
     (hD : (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (a) (a)) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one))))) (a)))) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).one)) ≠ (ring (2 * m + 1 + 1)).zero) :
    ∃ k : Int, (Int.ofNat (2 * m + 1 + 1 + 1) + 1) - (Int.ofNat (2 * m + 1 + 1 + 1) - sumK LibInt.intR (T5LF.cnt5 m a) (Pairs.pL m)) = 5 * k :=
  ap_cong _ _ 5 (T5LF.g5t m hpr a ht0 hD)

/-- a_p ≡ p + 1 (mod 6) for the family of `T6LF.g6t`, with a_p := p − #E_aff(𝔽_p). -/
theorem ap_g6t (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (a : Zp (2 * m + 1 + 1)) (ht0 : a ≠ (ring (2 * m + 1 + 1)).zero) (htm : (ring (2 * m + 1 + 1)).add a (ring (2 * m + 1 + 1)).one ≠ (ring (2 * m + 1 + 1)).zero) (hD : (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one)))) (a)) ((ring (2 * m + 1 + 1)).one) ≠ (ring (2 * m + 1 + 1)).zero) :
    ∃ k : Int, (Int.ofNat (2 * m + 1 + 1 + 1) + 1) - (Int.ofNat (2 * m + 1 + 1 + 1) - sumK LibInt.intR (T6LF.cnt6 m a) (Pairs.pL m)) = 6 * k :=
  ap_cong _ _ 6 (T6LF.g6t m hpr a ht0 htm hD)

/-- a_p ≡ p + 1 (mod 7) for the family of `G7LF.g7`, with a_p := p − #E_aff(𝔽_p). -/
theorem ap_g7 (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (a : Zp (2 * m + 1 + 1)) (ht0 : a ≠ (ring (2 * m + 1 + 1)).zero) (ht1 : a ≠ (ring (2 * m + 1 + 1)).one)
    (hD : (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (a) ((ring (2 * m + 1 + 1)).mul (a) (a))) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one))) ((ring (2 * m + 1 + 1)).mul (a) (a))))) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one))) (a))) ((ring (2 * m + 1 + 1)).one) ≠ (ring (2 * m + 1 + 1)).zero) :
    ∃ k : Int, (Int.ofNat (2 * m + 1 + 1 + 1) + 1) - (Int.ofNat (2 * m + 1 + 1 + 1) - sumK LibInt.intR (G7LF.cnt7 m a) (Pairs.pL m)) = 7 * k :=
  ap_cong _ _ 7 (G7LF.g7 m hpr a ht0 ht1 hD)

/-- a_p ≡ p + 1 (mod 5) for the family of `G4Count.g4`, with a_p := p − #E_aff(𝔽_p). -/
theorem ap_g4 (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (h11 : G4Fix.eleven m ≠ (ring (2 * m + 1 + 1)).zero) :
    ∃ k : Int, (Int.ofNat (2 * m + 1 + 1 + 1) + 1) - (Int.ofNat (2 * m + 1 + 1 + 1) - sumK LibInt.intR (G4Count.cnt m) (Pairs.pL m)) = 5 * k :=
  ap_cong _ _ 5 (G4Count.g4 m hpr h11)

/-- a_p ≡ p + 1 (mod 4) for y² = x(x − a)(x − b) (`FullTwo.g4full`). -/
theorem ap_g4full (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (ha : a ≠ (ring (2 * m + 1 + 1)).zero) (hb : b ≠ (ring (2 * m + 1 + 1)).zero) (hab : (ring (2 * m + 1 + 1)).add a ((ring (2 * m + 1 + 1)).neg b) ≠ (ring (2 * m + 1 + 1)).zero)
    (h2 : (ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).one ≠ (ring (2 * m + 1 + 1)).zero) :
    ∃ k : Int, (Int.ofNat (2 * m + 1 + 1 + 1) + 1) - (Int.ofNat (2 * m + 1 + 1 + 1) - sumK LibInt.intR (G5Two.cnt2 m ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).add (a) (b))) ((ring (2 * m + 1 + 1)).mul (a) (b))) (Pairs.pL m)) = 4 * k :=
  ap_cong _ _ 4 (FullTwo.g4full m a b hpr ha hb hab h2)

end TorsionCong

#print axioms TorsionCong.ap_cong
#print axioms TorsionCong.ap_g2
#print axioms TorsionCong.ap_g5
#print axioms TorsionCong.ap_g4t
#print axioms TorsionCong.ap_g5t
#print axioms TorsionCong.ap_g6t
#print axioms TorsionCong.ap_g7
#print axioms TorsionCong.ap_g4
#print axioms TorsionCong.ap_g4full

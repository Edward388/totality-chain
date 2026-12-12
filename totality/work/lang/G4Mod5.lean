/-
  lang/G4Mod5 — G4 (b) mod 5: **the coefficients of η(z)²η(11z)² and the L-series coefficients of 11a agree mod 5 at
  every n with 11 ∤ n**: a_η(n) ≡ σ(n) (lang/SWAll, modular-form side: Siegel–Weil + T₂) and a_E(n) ≡ σ(n)
  (lang/G4b1c, curve side: 5 | #E(𝔽_p) and the Euler recursion), with σ the divisor sum (SigmaMult.sig: multiplicative,
  σ(p^k) = 1 + p + … + p^k).
  Lean 4 core only, proofs by hand (lib_int), no axioms.
-/
import lang.SWAll
import lang.G4b1c
import lib.IntRing

namespace G4Mod5

open FTAChain (Dv)
open ZMod (md md_zero_dv)

/-- the two power functions agree. -/
theorem pw_eq (p : Int) : ∀ k, Frobenius.pw LibInt.intR p k = PPConv.pw p k
  | 0 => rfl
  | k + 1 => by
    show (Frobenius.pw LibInt.intR p k) * p = p * PPConv.pw p k
    rw [pw_eq p k]
    lib_int

/-- geo = sg (σ(p^k) = 1 + p + … + p^k). -/
theorem geo_sg (p : Int) : ∀ k, G4b1.geo p k = PPConv.sg p k
  | 0 => rfl
  | k + 1 => by
    show G4b1.geo p k + Frobenius.pw LibInt.intR p (k + 1) = PPConv.sg p k + p * PPConv.pw p k
    rw [geo_sg p k, pw_eq p (k + 1)]
    rfl

theorem sig_one : SigmaMult.sig 1 = 1 := rfl

theorem sig_mS (l k m : Nat) (hp : ∀ e, Dv e (l + 2) → e = 1 ∨ e = l + 2) (hm : Dv (l + 2) (m + 1) → False) :
    SigmaMult.sig ((l + 2) ^ (k + 1) * (m + 1)) = SigmaMult.sig ((l + 2) ^ (k + 1)) * SigmaMult.sig (m + 1) :=
  SigmaMult.sig_mult _ _ (MultExt.pow_pos l (k + 1)) (Nat.zero_lt_succ m) (MultExt.cop_ppow l (k + 1) (m + 1) hp hm)

theorem sig_sp (l k : Nat) (hp : ∀ e, Dv e (l + 2) → e = 1 ∨ e = l + 2) :
    SigmaMult.sig ((l + 2) ^ k) = G4b1.geo (Int.ofNat (l + 2)) k := by
  rw [geo_sg]
  exact SigPP.sig_pp l k hp

theorem md_of_dv (n : Nat) (h : Dv 11 (n + 1) → False) : ¬ md 10 (n + 1) = 0 := fun e => h (md_zero_dv 10 _ e)

/-- **a_η(n) ≡ a_E(n) (mod 5) for every n ≥ 1 with 11 ∤ n**, for any sequence b with the L-series properties of 11a. -/
theorem eta_curve (b : Nat → Int) (hb1 : b 1 = 1)
    (hmA : ∀ l k m, (∀ e, Dv e (l + 2) → e = 1 ∨ e = l + 2) → (Dv (l + 2) (m + 1) → False) →
      b ((l + 2) ^ (k + 1) * (m + 1)) = b ((l + 2) ^ (k + 1)) * b (m + 1))
    (hrec : ∀ l k, (∀ e, Dv e (l + 2) → e = 1 ∨ e = l + 2) → (l + 2 = 11 → False) →
      b ((l + 2) ^ (k + 2)) = b (l + 2) * b ((l + 2) ^ (k + 1)) - Int.ofNat (l + 2) * b ((l + 2) ^ k))
    (hb2 : b 2 = 2 - Int.ofNat G4b1c.cnt2)
    (hodd : ∀ m, b (2 * m + 1 + 1 + 1) = Int.ofNat (2 * m + 1 + 1 + 1) - YMChain.sumK LibInt.intR (G4Count.cnt m) (Pairs.pL m))
    (n : Nat) (h11 : Dv 11 (n + 1) → False) : ∃ t, Iso11T2z.a (n + 1) - b (n + 1) = 5 * t := by
  obtain ⟨t1, h1⟩ := SWAll.cong_all n (md_of_dv n h11)
  obtain ⟨t2, h2⟩ := G4b1c.g4b1_11a b SigmaMult.sig hb1 sig_one hmA sig_mS hrec hb2 hodd sig_sp n h11
  refine ⟨t1 - t2, ?_⟩
  have e1 : Iso11T2z.a (n + 1) = SigmaMult.sig (n + 1) + 5 * t1 := by rw [← h1]; lib_int
  have e2 : b (n + 1) = SigmaMult.sig (n + 1) + 5 * t2 := by rw [← h2]; lib_int
  rw [e1, e2]
  lib_int

/-- **12 | r_A(n) for odd n, 11 ∤ n** (from 12 (a − σ) = −5 r_A). -/
theorem ra_twelve (m : Nat) (h11 : ¬ md 10 (2 * m + 1) = 0) :
    Iso11T2z.SA (2 * m + 1) = 12 * (5 * (SigmaMult.sig (2 * m + 1) - Iso11T2z.a (2 * m + 1)) - 2 * Iso11T2z.SA (2 * m + 1)) := by
  have e := SWOdd.exact_odd m h11
  generalize Iso11T2z.SA (2 * m + 1) = r at e ⊢
  generalize Iso11T2z.a (2 * m + 1) = x at e ⊢
  generalize SigmaMult.sig (2 * m + 1) = y at e ⊢
  calc r = 25 * r - 24 * r := by lib_int
    _ = -5 * (-5 * r) - 24 * r := by lib_int
    _ = -5 * (12 * (x - y)) - 24 * r := by rw [e]
    _ = 12 * (5 * (y - x) - 2 * r) := by lib_int

end G4Mod5

#print axioms G4Mod5.pw_eq
#print axioms G4Mod5.geo_sg
#print axioms G4Mod5.sig_one
#print axioms G4Mod5.sig_mS
#print axioms G4Mod5.sig_sp
#print axioms G4Mod5.md_of_dv
#print axioms G4Mod5.eta_curve
#print axioms G4Mod5.ra_twelve

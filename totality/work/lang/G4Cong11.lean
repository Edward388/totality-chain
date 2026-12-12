/-
  lang/G4Cong11 — G4 (b), form side, every n: **a(n) ≡ σ(n) (mod 5) for every n ≥ 1 with 11 ∤ n**, where
  a(n) = [q^n] η(z)²η(11z)² (Iso11T2z.a), with no Sturm bound:
    form_cong    a(n) ≡ s(n) (mod 5) for any s multiplicative with s(p^k) = 1 + p + … + p^k (s = σ)
    both_cong    with the curve side lang/G4b1c.g4b1_11a: a(n) ≡ b(n) (mod 5) for the L-series b of y² + y = x³ − x²
  Inputs: the Hecke relations at every prime (lang/HeckeAll11), the multiplicativity and the Euler recursion on prime powers
  (lang/HeckeEigSeq.mul_of, rec_of), the prime congruence a(p) ≡ p + 1 (lang/G4Mass11.a_cong, a(2) = −2), and the
  induction over the factorisation (lang/G4b1.g4b1).
  Lean 4 core only, proofs by hand (lib_int), no axioms.
-/
import lang.G4Mass11
import lang.HeckeAll11
import lang.HeckeEigSeq
import lang.G4b1c
import lib.IntRing

namespace G4Cong11

open FTAChain ZMod
open FiniteRecChain (ite_neg')
open Iso11T2z (a)

theorem hmA (l k m : Nat) (hp : ∀ e, Dv e (l + 2) → e = 1 ∨ e = l + 2) (hnd : Dv (l + 2) (m + 1) → False) :
    a ((l + 2) ^ (k + 1) * (m + 1)) = a ((l + 2) ^ (k + 1)) * a (m + 1) :=
  (HeckeEigSeq.mul_of a (HeckeAll11.w (l + 2)) (l + 2) InertHecke11.a_one (fun n => HeckeAll11.h2 l n hp) (m + 1)
    (HeckeAll11.h1 l m hp hnd) k).1

theorem hrec (l k : Nat) (hp : ∀ e, Dv e (l + 2) → e = 1 ∨ e = l + 2) (h11 : l + 2 = 11 → False) :
    a ((l + 2) ^ (k + 2)) = a (l + 2) * a ((l + 2) ^ (k + 1)) - Int.ofNat (l + 2) * a ((l + 2) ^ k) := by
  have r := HeckeEigSeq.rec_of a (HeckeAll11.w (l + 2)) (l + 2) (fun n => HeckeAll11.h2 l n hp) k
  have ew : HeckeAll11.w (l + 2) = Int.ofNat (l + 2) := ite_neg' _ _ h11
  rw [ew] at r
  exact r

theorem two_cong : a (0 + 2) - (1 + Int.ofNat (0 + 2)) = 5 * (-1) := by
  show a 2 - (1 + Int.ofNat 2) = 5 * (-1)
  rw [HeckeAll11.a2]
  rfl

theorem hap_core (P K : Int) : P + 1 + 5 * K - (1 + P) = 5 * K := by lib_int

/-- a(p) ≡ 1 + p (mod 5) at every prime p ≠ 11. -/
theorem hap (l : Nat) (hp : ∀ e, Dv e (l + 2) → e = 1 ∨ e = l + 2) (h11 : l + 2 = 11 → False) :
    ∃ t, a (l + 2) - (1 + Int.ofNat (l + 2)) = 5 * t := by
  rcases HeckeAll11.cases_p l hp with h0 | h11' | ⟨m, hpm, hmd⟩
  · rw [h0]
    exact ⟨-1, two_cong⟩
  · exact (h11 h11').elim
  · have hp' := hp
    rw [hpm] at hp'
    obtain ⟨K, hK⟩ := G4Mass11.a_cong m hp' hmd
    refine ⟨K, ?_⟩
    rw [hpm]
    show a (2 * m + 1 + 1 + 1) - (1 + ((2 * m + 1 + 1 + 1 : Nat) : Int)) = 5 * K
    rw [hK]
    exact hap_core _ _

/-- **the form side of G4 (b): a(n) ≡ σ(n) (mod 5) for 11 ∤ n.** -/
theorem form_cong (s : Nat → Int) (hs1 : s 1 = 1)
    (hmS : ∀ l k m, (∀ e, Dv e (l + 2) → e = 1 ∨ e = l + 2) → (Dv (l + 2) (m + 1) → False) →
      s ((l + 2) ^ (k + 1) * (m + 1)) = s ((l + 2) ^ (k + 1)) * s (m + 1))
    (hsp : ∀ l k, (∀ e, Dv e (l + 2) → e = 1 ∨ e = l + 2) → s ((l + 2) ^ k) = G4b1.geo (Int.ofNat (l + 2)) k) :
    ∀ i, (Dv 11 (i + 1) → False) → ∃ t, a (i + 1) - s (i + 1) = 5 * t :=
  G4b1.g4b1 a s InertHecke11.a_one hs1 hmA hmS hrec hap hsp

theorem sub_core (A B S t1 t2 : Int) (e1 : A - S = 5 * t1) (e2 : B - S = 5 * t2) : A - B = 5 * (t1 - t2) := by
  calc A - B = (A - S) - (B - S) := by lib_int
    _ = 5 * t1 - 5 * t2 := by rw [e1, e2]
    _ = 5 * (t1 - t2) := by lib_int

/-- **form and curve agree mod 5**: a(n) ≡ b(n) (mod 5) for 11 ∤ n, b the L-series of 11a (G4b1c hypotheses). -/
theorem both_cong (b s : Nat → Int) (hb1 : b 1 = 1) (hs1 : s 1 = 1)
    (hmB : ∀ l k m, (∀ e, Dv e (l + 2) → e = 1 ∨ e = l + 2) → (Dv (l + 2) (m + 1) → False) →
      b ((l + 2) ^ (k + 1) * (m + 1)) = b ((l + 2) ^ (k + 1)) * b (m + 1))
    (hmS : ∀ l k m, (∀ e, Dv e (l + 2) → e = 1 ∨ e = l + 2) → (Dv (l + 2) (m + 1) → False) →
      s ((l + 2) ^ (k + 1) * (m + 1)) = s ((l + 2) ^ (k + 1)) * s (m + 1))
    (hrecB : ∀ l k, (∀ e, Dv e (l + 2) → e = 1 ∨ e = l + 2) → (l + 2 = 11 → False) →
      b ((l + 2) ^ (k + 2)) = b (l + 2) * b ((l + 2) ^ (k + 1)) - Int.ofNat (l + 2) * b ((l + 2) ^ k))
    (hb2 : b 2 = 2 - Int.ofNat G4b1c.cnt2)
    (hodd : ∀ m, b (2 * m + 1 + 1 + 1) = Int.ofNat (2 * m + 1 + 1 + 1) - YMChain.sumK LibInt.intR (G4Count.cnt m) (Pairs.pL m))
    (hsp : ∀ l k, (∀ e, Dv e (l + 2) → e = 1 ∨ e = l + 2) → s ((l + 2) ^ k) = G4b1.geo (Int.ofNat (l + 2)) k) :
    ∀ i, (Dv 11 (i + 1) → False) → ∃ t, a (i + 1) - b (i + 1) = 5 * t := fun i h => by
  obtain ⟨t1, e1⟩ := form_cong s hs1 hmS hsp i h
  obtain ⟨t2, e2⟩ := G4b1c.g4b1_11a b s hb1 hs1 hmB hmS hrecB hb2 hodd hsp i h
  refine ⟨t1 - t2, ?_⟩
  exact sub_core _ _ _ _ _ e1 e2

end G4Cong11

#print axioms G4Cong11.hmA
#print axioms G4Cong11.hrec
#print axioms G4Cong11.two_cong
#print axioms G4Cong11.hap_core
#print axioms G4Cong11.hap
#print axioms G4Cong11.form_cong
#print axioms G4Cong11.sub_core
#print axioms G4Cong11.both_cong

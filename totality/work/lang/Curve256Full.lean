/-
  lang/Curve256Full — T48, cycle 742: **256a: Σ_x χ_p(x³ + 4x² + 2x) = −(c(p)).1, (c(p)).2 = 0 at p ≡ 1 (mod 8)**, where c is the
  ℚ(√−2) Hecke theta series α ↦ α on H8 (HeckeMult8.cw8) — the same statement as Curve256Inert (p ≡ 5, 7 mod 8):
    tg_one          T_W(1) = W(π) + W(π̄)
    curve256_split  for π ∈ H8 of norm p (p ≡ 1 mod 8, i² = −1, s² = −i): Σχ = −(c(p)).1 and (c(p)).2 = 0
  Lean 4 core only, proofs by hand, no axioms.
-/
import lang.Sign3
import lang.HeckePrime8

namespace Curve256Full

open FTAChain ZMod YMChain FiniteRecChain DetChain QChar SqCount ConicSum

variable (m : Nat)

theorem tg_one {R : Type} (Kr : CRing R) (A B : R) : HeckePrime.Tg Kr A B 1 = Kr.add A B := by
  rw [HeckePrime.Tg_succ]
  show Kr.add (Kr.mul A (Kr.add (Kr.mul (Frobenius.pw Kr A 0) (Frobenius.pw Kr B 0)) Kr.zero)) (Kr.mul Kr.one B) = _
  show Kr.add (Kr.mul A (Kr.add (Kr.mul Kr.one Kr.one) Kr.zero)) (Kr.mul Kr.one B) = _
  lib_ring

/-- **256a at p ≡ 1 (mod 8): Σχ = −(c(p)).1.** -/
theorem curve256_split (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (h : Zp (2 * m + 1 + 1)) (hh : (K m).add h h = (K m).one) (i s : Zp (2 * m + 1 + 1)) (hi : ((K m).add ((K m).mul i i) (K m).one) = (K m).zero) (hs : ((K m).add ((K m).mul s s) i) = (K m).zero) (g : Zp (2 * m + 1 + 1)) (hg : chi m g = -1)
    (π : Int × Int) (hπ : Sq2Euclid.nrm π = 2 * m + 1 + 1 + 1) (pπ : Sq2Prim8.Prim8 π) :
    (sumK LibInt.intR (fun z => chi m ((K m).mul z ((K m).add ((K m).add ((K m).mul z z) ((K m).mul ((K m).add ((K m).add (K m).one (K m).one) ((K m).add (K m).one (K m).one)) z)) ((K m).add (K m).one (K m).one)))) (L m)) = -(HeckeMult8.cw8 (fun z => z) (2 * m + 1 + 1 + 1)).1 ∧ (HeckeMult8.cw8 (fun z => z) (2 * m + 1 + 1 + 1)).2 = 0 := by
  have hc : HeckeMult8.cw8 (fun z => z) (2 * m + 1 + 1 + 1) = (Quad.quad LibInt.intR (-2)).add π (Sq2Euclid.cj π) := by
    have e := HeckePrime8.cw3_pk' (2 * m + 1) (fun z => z) (fun _ _ => rfl) rfl hpr π hπ pπ 1
    rw [Jac7a.pow1, tg_one] at e
    exact e
  rw [hc, Sign3.sign256 m hpr h hh i s hi hs g hg π hπ pπ]
  exact ⟨by show -(2 * π.1) = -(π.1 + π.1); lib_int, by show π.2 + -π.2 = 0; lib_int⟩

end Curve256Full

#print axioms Curve256Full.tg_one
#print axioms Curve256Full.curve256_split

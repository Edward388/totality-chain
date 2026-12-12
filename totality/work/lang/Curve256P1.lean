/-
  lang/Curve256P1 — T48, cycle 743: **256a at every prime p ≡ 1 (mod 8), with no extra hypotheses**: for p = 8b + 9 prime,
    Σ_x χ_p(x³ + 4x² + 2x) = −(c(p)).1 and (c(p)).2 = 0,
  c the ℚ(√−2) Hecke theta series (HeckeMult8.cw8, α ↦ α on H8). The inputs of Curve256Full are constructed:
  i² = −1 (GaussSplit), w² = 2 (TwoSupp), s = (1 − i)/w (s² = −i), h = 1/2, a non-residue (QChar), and π ∈ H8 of norm p
  (TwoNorm2.norm2 for p = u² + 2v², Sq2Prim8.normalize8 for the primary associate).
  Lean 4 core only, proofs by hand (lib_ring, lib_int), no axioms.
-/
import lang.Curve256Full
import lang.TwoNorm2Split

namespace Curve256P1

open FTAChain ZMod YMChain FiniteRecChain DetChain QChar SqCount ConicSum

/-- **256a at p = 8b + 9.** -/
theorem curve256_p1 (b : Nat) (hpr : ∀ d, Dv d (2 * (2 * (2 * b + 1) + 1) + 1 + 1 + 1) → d = 1 ∨ d = (2 * (2 * (2 * b + 1) + 1) + 1 + 1 + 1)) :
    (sumK LibInt.intR (fun z => chi (2 * (2 * b + 1) + 1) ((ring (2 * (2 * (2 * b + 1) + 1) + 1 + 1)).mul z ((ring (2 * (2 * (2 * b + 1) + 1) + 1 + 1)).add ((ring (2 * (2 * (2 * b + 1) + 1) + 1 + 1)).add ((ring (2 * (2 * (2 * b + 1) + 1) + 1 + 1)).mul z z) ((ring (2 * (2 * (2 * b + 1) + 1) + 1 + 1)).mul ((ring (2 * (2 * (2 * b + 1) + 1) + 1 + 1)).add ((ring (2 * (2 * (2 * b + 1) + 1) + 1 + 1)).add (ring (2 * (2 * (2 * b + 1) + 1) + 1 + 1)).one (ring (2 * (2 * (2 * b + 1) + 1) + 1 + 1)).one) ((ring (2 * (2 * (2 * b + 1) + 1) + 1 + 1)).add (ring (2 * (2 * (2 * b + 1) + 1) + 1 + 1)).one (ring (2 * (2 * (2 * b + 1) + 1) + 1 + 1)).one)) z)) ((ring (2 * (2 * (2 * b + 1) + 1) + 1 + 1)).add (ring (2 * (2 * (2 * b + 1) + 1) + 1 + 1)).one (ring (2 * (2 * (2 * b + 1) + 1) + 1 + 1)).one)))) (ConicSum.L (2 * (2 * b + 1) + 1))) = -(HeckeMult8.cw8 (fun z => z) (2 * (2 * (2 * b + 1) + 1) + 1 + 1 + 1)).1 ∧ (HeckeMult8.cw8 (fun z => z) (2 * (2 * (2 * b + 1) + 1) + 1 + 1 + 1)).2 = 0 := by
  obtain ⟨i, hi⟩ := GaussSplit.split_one_mod_four (2 * b + 1) hpr
  have e : (b + 1 + (b + 1)) + ((b + 1 + (b + 1)) + 0) + ((b + 1 + (b + 1)) + ((b + 1 + (b + 1)) + 0)) + 1 = (2 * (2 * (2 * b + 1) + 1) + 1 + 1 + 1) := by lib_nat
  obtain ⟨w0, hw0⟩ := TwoSupp.two_8m1 b (by rw [e]; exact ⟨⟨_, rfl⟩, hpr⟩)
  rw [e] at hw0
  have hw := Inf3mod8.rem_sq (2 * (2 * (2 * b + 1) + 1) + 1) w0 hw0
  rw [Inf3mod8.two_eq] at hw
  generalize mk _ w0 = w at hw
  have h2 := QuadDiagonal.two_ne (2 * (2 * b + 1) + 1)
  have hw0' : w ≠ (ring (2 * (2 * (2 * b + 1) + 1) + 1 + 1)).zero := fun e0 => h2 (by rw [← hw, e0]; lib_ring)
  have hiw := CharSumGen.iv_mul (2 * (2 * (2 * b + 1) + 1)) hpr w hw0'
  have hi2 := CharSumGen.iv_mul (2 * (2 * (2 * b + 1) + 1)) hpr ((ring (2 * (2 * (2 * b + 1) + 1) + 1 + 1)).add (ring (2 * (2 * (2 * b + 1) + 1) + 1 + 1)).one (ring (2 * (2 * (2 * b + 1) + 1) + 1 + 1)).one) h2
  generalize CharSumGen.iv (2 * (2 * (2 * b + 1) + 1)) w = v at hiw
  generalize CharSumGen.iv (2 * (2 * (2 * b + 1) + 1)) ((ring (2 * (2 * (2 * b + 1) + 1) + 1 + 1)).add (ring (2 * (2 * (2 * b + 1) + 1) + 1 + 1)).one (ring (2 * (2 * (2 * b + 1) + 1) + 1 + 1)).one) = h at hi2
  have hh : (ring (2 * (2 * (2 * b + 1) + 1) + 1 + 1)).add h h = (ring (2 * (2 * (2 * b + 1) + 1) + 1 + 1)).one := by rw [← hi2]; lib_ring
  have hi' : (ring (2 * (2 * (2 * b + 1) + 1) + 1 + 1)).add ((ring (2 * (2 * (2 * b + 1) + 1) + 1 + 1)).mul i i) (ring (2 * (2 * (2 * b + 1) + 1) + 1 + 1)).one = (ring (2 * (2 * (2 * b + 1) + 1) + 1 + 1)).zero := by rw [hi]; lib_ring
  have hs : (ring (2 * (2 * (2 * b + 1) + 1) + 1 + 1)).add ((ring (2 * (2 * (2 * b + 1) + 1) + 1 + 1)).mul ((ring (2 * (2 * (2 * b + 1) + 1) + 1 + 1)).mul ((ring (2 * (2 * (2 * b + 1) + 1) + 1 + 1)).add (ring (2 * (2 * (2 * b + 1) + 1) + 1 + 1)).one ((ring (2 * (2 * (2 * b + 1) + 1) + 1 + 1)).neg i)) v) ((ring (2 * (2 * (2 * b + 1) + 1) + 1 + 1)).mul ((ring (2 * (2 * (2 * b + 1) + 1) + 1 + 1)).add (ring (2 * (2 * (2 * b + 1) + 1) + 1 + 1)).one ((ring (2 * (2 * (2 * b + 1) + 1) + 1 + 1)).neg i)) v)) i = (ring (2 * (2 * (2 * b + 1) + 1) + 1 + 1)).zero := by
    have e1 : (ring (2 * (2 * (2 * b + 1) + 1) + 1 + 1)).add ((ring (2 * (2 * (2 * b + 1) + 1) + 1 + 1)).mul ((ring (2 * (2 * (2 * b + 1) + 1) + 1 + 1)).mul ((ring (2 * (2 * (2 * b + 1) + 1) + 1 + 1)).add (ring (2 * (2 * (2 * b + 1) + 1) + 1 + 1)).one ((ring (2 * (2 * (2 * b + 1) + 1) + 1 + 1)).neg i)) v) ((ring (2 * (2 * (2 * b + 1) + 1) + 1 + 1)).mul ((ring (2 * (2 * (2 * b + 1) + 1) + 1 + 1)).add (ring (2 * (2 * (2 * b + 1) + 1) + 1 + 1)).one ((ring (2 * (2 * (2 * b + 1) + 1) + 1 + 1)).neg i)) v)) i
        = (ring (2 * (2 * (2 * b + 1) + 1) + 1 + 1)).add ((ring (2 * (2 * (2 * b + 1) + 1) + 1 + 1)).mul ((ring (2 * (2 * (2 * b + 1) + 1) + 1 + 1)).mul v v) ((ring (2 * (2 * (2 * b + 1) + 1) + 1 + 1)).add ((ring (2 * (2 * (2 * b + 1) + 1) + 1 + 1)).mul i i) (ring (2 * (2 * (2 * b + 1) + 1) + 1 + 1)).one)) ((ring (2 * (2 * (2 * b + 1) + 1) + 1 + 1)).mul ((ring (2 * (2 * (2 * b + 1) + 1) + 1 + 1)).neg i) ((ring (2 * (2 * (2 * b + 1) + 1) + 1 + 1)).add ((ring (2 * (2 * (2 * b + 1) + 1) + 1 + 1)).mul ((ring (2 * (2 * (2 * b + 1) + 1) + 1 + 1)).mul v w) ((ring (2 * (2 * (2 * b + 1) + 1) + 1 + 1)).mul v w)) ((ring (2 * (2 * (2 * b + 1) + 1) + 1 + 1)).neg (ring (2 * (2 * (2 * b + 1) + 1) + 1 + 1)).one))) := by
      rw [show (ring (2 * (2 * (2 * b + 1) + 1) + 1 + 1)).mul ((ring (2 * (2 * (2 * b + 1) + 1) + 1 + 1)).mul v w) ((ring (2 * (2 * (2 * b + 1) + 1) + 1 + 1)).mul v w) = (ring (2 * (2 * (2 * b + 1) + 1) + 1 + 1)).mul ((ring (2 * (2 * (2 * b + 1) + 1) + 1 + 1)).mul v v) ((ring (2 * (2 * (2 * b + 1) + 1) + 1 + 1)).mul w w) by lib_ring, hw]; lib_ring
    rw [e1, hi', hiw]; lib_ring
  obtain ⟨g, _, hg⟩ := QChar.exists_nonres (2 * (2 * b + 1) + 1) hpr
  obtain ⟨u, vv, huv⟩ := TwoNorm2Split.fermat_1 b hpr
  have hen : Sq2Euclid.en (Int.ofNat u, Int.ofNat vv) = Int.ofNat (2 * (2 * (2 * b + 1) + 1) + 1 + 1 + 1) := by
    show Int.ofNat u * Int.ofNat u + 2 * (Int.ofNat vv * Int.ofNat vv) = _
    exact congrArg Int.ofNat huv
  have hodd : Sq2Euclid.en (Int.ofNat u, Int.ofNat vv) = 2 * Int.ofNat ((2 * (2 * b + 1) + 1) + 1) + 1 := by
    rw [hen]; exact congrArg Int.ofNat (show (2 * (2 * (2 * b + 1) + 1) + 1 + 1 + 1) = 2 * ((2 * (2 * b + 1) + 1) + 1) + 1 by lib_nat)
  obtain ⟨uu, huu, pπ⟩ := Sq2Prim8.normalize8 _ _ hodd
  have hπ : Sq2Euclid.nrm ((Quad.quad LibInt.intR (-2)).mul uu (Int.ofNat u, Int.ofNat vv)) = (2 * (2 * (2 * b + 1) + 1) + 1 + 1 + 1) := Int.ofNat.inj (by
    rw [Sq2Euclid.nrm_cast, Sq2Euclid.en_mul, huu, hen]; lib_int)
  exact Curve256Full.curve256_split (2 * (2 * b + 1) + 1) hpr h hh i ((ring (2 * (2 * (2 * b + 1) + 1) + 1 + 1)).mul ((ring (2 * (2 * (2 * b + 1) + 1) + 1 + 1)).add (ring (2 * (2 * (2 * b + 1) + 1) + 1 + 1)).one ((ring (2 * (2 * (2 * b + 1) + 1) + 1 + 1)).neg i)) v) hi' hs g hg _ hπ pπ
end Curve256P1

#print axioms Curve256P1.curve256_p1

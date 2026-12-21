/-
  lib/PtXpX.lean — T46 shared library: in a ring R of characteristic p without zero divisors (1 ≠ 0),
  x^p − x splits over the prime field:  x^p − x = Π_{i<p} (x − i)  in R[x].
    pw_one_zero    1 ≠ 0, castN p = 0 ⇒ p ≥ 2 (k ≥ 1)
    Xp_linT        x = x − 0
    monic_pwX      x^n is monic of degree n
    monic_xpx      x^p − x is monic of degree p (p ≥ 2)
    evP_xpx        (x^p − x)(a) = a^p − a
    root_xpx       every castN i is a root
    xpx_split      x^p − x = Π_{i<p} (x − castN i)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.CastNChar

namespace LibPtXpX
open DetChain LibRing LibPoly LibSylvRes LibSylvScal LibCfMul LibCfRing LibResCoprime LibPolyNorm LibPolyCRing
  LibPolyEv LibPtComp LibPtPow LibPtFrob LibPtFrobRoot LibPtFactor LibPtRoots LibPtMonicProd LibCastNChar LibPtDivMonic

variable {R : Type} [DecidableEq R] (K : CRing R)

/-- x^p − x. -/
def xpx (p : Nat) : Pt K := (polyR K).add (pw (polyR K) (Xp K) p) ((polyR K).neg (Xp K))

theorem Xp_linT : Xp K = linT K K.zero := by
  show Xp K = (polyR K).add (Xp K) ((polyR K).neg (Cp K K.zero))
  rw [Cp_zero]; generalize Xp K = u; lib_ring

theorem monic_pwX (h10 : K.one ≠ K.zero) : ∀ n : Nat, Monic K n (pw (polyR K) (Xp K) n)
  | 0 => monic_one K
  | n + 1 => by
    have h := monic_mul K h10 n 1 (pw (polyR K) (Xp K) n) (Xp K) (monic_pwX h10 n)
      (by rw [Xp_linT]; exact monic_linT K K.zero)
    rw [show 1 + n = n + 1 by lib_nat] at h
    exact h

theorem cf_X_ge (j : Nat) (hj : 2 ≤ j) : cf K (Xp K).1 j = K.zero := by
  show cf K (emb K [K.zero, K.one]).1 j = K.zero
  rw [val_emb]; exact LibPtDeg.cf_ge K [K.zero, K.one] j hj

/-- **x^p − x is monic of degree p** (p = k + 2). -/
theorem monic_xpx (h10 : K.one ≠ K.zero) (k : Nat) : Monic K (k + 2) (xpx K (k + 2)) := by
  have hm := monic_pwX K h10 (k + 2)
  refine ⟨?_, fun j hj => ?_⟩
  · show cf K ((polyR K).add _ _).1 (k + 2) = K.one
    rw [cf_addT, cf_negT, hm.1, cf_X_ge K (k + 2) (Nat.le_add_left 2 k)]; lib_ring
  · show cf K ((polyR K).add _ _).1 j = K.zero
    have h2 : 2 ≤ j := Nat.le_trans (Nat.le_add_left 2 k) (Nat.le_of_lt hj)
    rw [cf_addT, cf_negT, hm.2 j hj, cf_X_ge K j h2]; lib_ring

theorem evP_xpx (p : Nat) (a : R) : evP K a (xpx K p) = K.add (pw K a p) (K.neg a) := by
  show evP K a ((polyR K).add _ _) = _
  rw [evP_add, evP_neg, evP_pwX, evP_X]

variable (k : Nat) (hp : LibZp.Prime1 k) (hc : castN K (k + 1) = K.zero)

omit [DecidableEq R] in
include hc in
/-- 1 ≠ 0 and p = 0 force p ≥ 2. -/
theorem p_ge_two (h10 : K.one ≠ K.zero) : ∃ k', k = k' + 1 := by
  cases k with
  | zero => exact absurd (by rw [← hc]; show K.one = K.add K.one K.zero; lib_ring) h10
  | succ k' => exact ⟨k', rfl⟩

include hp hc in
theorem root_xpx (i : Nat) : evP K (castN K i) (xpx K (k + 1)) = K.zero := by
  rw [evP_xpx, LibFrobCastZ.castN_frob K k hp hc i]; generalize castN K i = u; lib_ring

include hp hc in
/-- **x^p − x = Π_{i<p} (x − i)** over a ring of characteristic p without zero divisors. -/
theorem xpx_split (hK : NoZD K) (h10 : K.one ≠ K.zero) : xpx K (k + 1) = prodLin K (fpl K (k + 1)) := by
  obtain ⟨k', hk⟩ := p_ge_two K k hc h10
  have hmon : Monic K (k + 1) (xpx K (k + 1)) := by rw [hk]; exact monic_xpx K h10 k'
  exact LibPtSplit.split_monic K hK h10 (k + 1) (xpx K (k + 1)) hmon (fpl K (k + 1))
    (dist_fpl K k hc hp h10 (k + 1) (Nat.le_refl _)) (len_fpl K (k + 1))
    (fun a ha => by
      obtain ⟨i, _, e⟩ := mem_fpl K (k + 1) a ha
      rw [e]; exact root_xpx K k hp hc i)

end LibPtXpX

#print axioms LibPtXpX.Xp_linT
#print axioms LibPtXpX.monic_pwX
#print axioms LibPtXpX.cf_X_ge
#print axioms LibPtXpX.monic_xpx
#print axioms LibPtXpX.evP_xpx
#print axioms LibPtXpX.p_ge_two
#print axioms LibPtXpX.root_xpx
#print axioms LibPtXpX.xpx_split

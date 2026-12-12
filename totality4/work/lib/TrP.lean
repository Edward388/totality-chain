/-
  lib/TrP.lean — T46 shared library: the trace polynomial TrP e = Σ_(j<e) x^(p^j) in R[x] (lib/PolyCRing) and its
  degree:
    TrP, evP_TrP      TrP(c) = Σ_(j<e) c^(p^j) (= Tr_e(c) in characteristic p, lib/ConjSum)
    pow_lt_succ       k ≥ 1 ⇒ (k+1)^e < (k+1)^(e+1)
    low_TrP           every coefficient of TrP e at index ≥ (k+1)^e is 0 (k ≥ 1)
    monic_TrP         TrP (e+1) is monic of degree (k+1)^e (k ≥ 1)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.AddH90Fixed

namespace LibTrP
open DetChain LibRing LibPolyCRing LibPolyEv LibPtMonicProd LibConjSum

variable {R : Type} [DecidableEq R] (K : CRing R) (k : Nat)

/-- Σ_(j<e) x^(p^j). -/
def TrP : Nat → Pt K
  | 0 => (polyR K).zero
  | e + 1 => (polyR K).add (TrP e) (pw (polyR K) (Xp K) ((k + 1) ^ e))

theorem evP_TrP (c : R) : ∀ e, evP K c (TrP K k e) = conjSum K k c e
  | 0 => rfl
  | e + 1 => by
    show evP K c ((polyR K).add (TrP K k e) (pw (polyR K) (Xp K) ((k + 1) ^ e))) = K.add (conjSum K k c e) (pw K c ((k + 1) ^ e))
    rw [evP_add, LibPtFrobRoot.evP_pwX, evP_TrP c e]

omit [DecidableEq R] in
theorem pow_lt_succ (k' : Nat) (e : Nat) : (k' + 2) ^ e < (k' + 2) ^ (e + 1) := by
  obtain ⟨m, hm⟩ := LibFixSubring.pos_pow (k' + 1) e
  show (k' + 2) ^ e < (k' + 2) ^ e * (k' + 2)
  rw [hm, show (m + 1) * (k' + 2) = (m + 1) + (m * k' + m + k' + 1) by lib_nat]
  exact Nat.lt_add_of_pos_right (Nat.succ_pos _)

theorem low_TrP (h10 : K.one ≠ K.zero) (k' : Nat) (hk : k = k' + 1) : ∀ e j, (k + 1) ^ e ≤ j → LibSylvRes.cf K (TrP K k e).1 j = K.zero
  | 0, _, _ => rfl
  | e + 1, j, hj => by
    have hlt : (k + 1) ^ e < (k + 1) ^ (e + 1) := by rw [hk]; exact pow_lt_succ k' e
    show LibSylvRes.cf K ((polyR K).add (TrP K k e) (pw (polyR K) (Xp K) ((k + 1) ^ e))).1 j = K.zero
    rw [LibPtDivMonic.cf_addT, low_TrP h10 k' hk e j (Nat.le_trans (Nat.le_of_lt hlt) hj),
      (LibPtXpX.monic_pwX K h10 _).2 j (Nat.lt_of_lt_of_le hlt hj)]
    lib_ring

/-- **TrP (e+1) is monic of degree p^e.** -/
theorem monic_TrP (h10 : K.one ≠ K.zero) (k' : Nat) (hk : k = k' + 1) (e : Nat) :
    Monic K ((k + 1) ^ e) (TrP K k (e + 1)) := by
  have hm := LibPtXpX.monic_pwX K h10 ((k + 1) ^ e)
  refine ⟨?_, fun j hj => ?_⟩
  · show LibSylvRes.cf K ((polyR K).add (TrP K k e) (pw (polyR K) (Xp K) ((k + 1) ^ e))).1 ((k + 1) ^ e) = K.one
    rw [LibPtDivMonic.cf_addT, low_TrP K k h10 k' hk e _ (Nat.le_refl _), hm.1]; lib_ring
  · show LibSylvRes.cf K ((polyR K).add (TrP K k e) (pw (polyR K) (Xp K) ((k + 1) ^ e))).1 j = K.zero
    rw [LibPtDivMonic.cf_addT, low_TrP K k h10 k' hk e _ (Nat.le_of_lt hj), hm.2 j hj]; lib_ring

end LibTrP

#print axioms LibTrP.evP_TrP
#print axioms LibTrP.pow_lt_succ
#print axioms LibTrP.low_TrP
#print axioms LibTrP.monic_TrP

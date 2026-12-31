/-
  lib/PsatzMul.lean — T46 shared library (G2001): Positivstellensatz certificates with a positive multiplier on P.

    psatzM D c M P gs ts hs ms   M has nonnegative coefficients and
                                 (D + 1)·(c + 1 + M)·P − Σ λ ∏ g^e s² − Σ m_i h_i has nonnegative coefficients
    psatzM_sound                 … = true, t ≥ 0, g_j(t) ≥ 0, h_i(t) = 0 ⇒ P(t) ≥ 0
  (e.g. x, y ≥ 0, xy = 4 ⇒ x + y ≥ 4:  (4 + x + y)(x + y − 4) = (x − y)² + 4(xy − 4).)  Used by gen_cert rayg --pmul.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PolyaPsatzI

namespace LibPsatzMul
open DetChain LibRing YMChain LibHandelman LibPolyN LibPolyNFast2 LibPsatzN LibPsatzG

def psatzM (D c : Nat) (M P : PEN) (gs : List PEN) (ts : List (Nat × List Nat × PEN)) (hs ms : List PEN) : Bool :=
  nnG M && nnG (.add (.add (.mul (.c (Int.ofNat (D + 1))) (.mul (.add (.c (Int.ofNat (c + 1))) M) P))
    (.neg (handelSF gs ts))) (.neg (sumMul hs ms)))

section
variable {R : Type} (K : CRing R) (O : ORing K)

theorem mult_pos (h10 : K.one ≠ K.zero) (c : Nat) (m : R) (hm : O.le K.zero m) :
    O.le K.zero (K.add (castZ K (Int.ofNat (c + 1))) m) ∧ K.add (castZ K (Int.ofNat (c + 1))) m ≠ K.zero := by
  have h1 : O.le K.zero (castZ K (Int.ofNat (c + 1))) := LibLCHeat.castN_nonneg K O (c + 1)
  have hS : O.le (castZ K (Int.ofNat (c + 1))) (K.add (castZ K (Int.ofNat (c + 1))) m) := by
    have e := O.add_le_add _ _ _ _ (O.le_refl (castZ K (Int.ofNat (c + 1)))) hm
    rw [show K.add (castZ K (Int.ofNat (c + 1))) K.zero = castZ K (Int.ofNat (c + 1)) by
      generalize castZ K (Int.ofNat (c + 1)) = z; lib_ring] at e
    exact e
  refine ⟨O.le_trans _ _ _ h1 hS, fun h0 => ?_⟩
  rw [h0] at hS
  exact LibBernInterval.castN_succ_ne K O h10 c (O.le_antisymm _ _ hS h1)

/-- **Psatz with a positive multiplier.** -/
theorem psatzM_sound (h10 : K.one ≠ K.zero) (D c : Nat) (M P : PEN) (gs : List PEN)
    (ts : List (Nat × List Nat × PEN)) (hs ms : List PEN)
    (h : psatzM D c M P gs ts hs ms = true) (env : List R) (henv : EnvNN K O env) (hg : GensNNN K O env gs)
    (hz : AllZero K env hs) : O.le K.zero (evalEN K env P) := by
  obtain ⟨hM, h2⟩ := LibBernSub.and_true' h
  have hm := nnG_sound K O _ hM env henv
  have h1 := nnG_sound K O _ h2 env henv
  have h1' : O.le K.zero (K.add (K.add (K.mul (castN K (D + 1)) (K.mul (K.add (castZ K (Int.ofNat (c + 1))) (evalEN K env M))
      (evalEN K env P))) (K.neg (evalEN K env (handelSF gs ts)))) (K.neg (evalEN K env (sumMul hs ms)))) := h1
  rw [sumMul_zero K env hs ms hz, show ∀ A : R, K.add A (K.neg K.zero) = A from fun A => by lib_ring] at h1'
  have h3 := split_nn K O _ _ h1' (handelSF_nn K O env gs hg ts)
  have h4 := LibBernInterval.cancel_nn K O _ _ (LibLCHeat.castN_nonneg K O _) (LibBernInterval.castN_succ_ne K O h10 D) h3
  have hp := mult_pos K O h10 c _ hm
  exact LibBernInterval.cancel_nn K O _ _ hp.1 hp.2 h4

end

/-- Demo: x, y ≥ 0, xy − 4 = 0 ⇒ x + y − 4 ≥ 0, with (4 + x + y)(x + y − 4) = (x − y)² + 4(xy − 4). -/
def Pm : PEN := .add (.add (.v 0) (.v 1)) (.neg (.c 4))
def hm : PEN := .add (.mul (.v 0) (.v 1)) (.neg (.c 4))

theorem pm_ok : psatzM 0 3 (.add (.v 0) (.v 1)) Pm [] [(1, [], .add (.v 0) (.neg (.v 1)))] [hm] [.c 4] = true := by
  decide +kernel

theorem amgm_demo {R : Type} (K : CRing R) (O : ORing K) (h10 : K.one ≠ K.zero) (x y : R)
    (hx : O.le K.zero x) (hy : O.le K.zero y) (hh : evalEN K [x, y] hm = K.zero) :
    O.le K.zero (evalEN K [x, y] Pm) :=
  psatzM_sound K O h10 0 3 _ Pm [] _ [hm] [.c 4] pm_ok [x, y] ⟨hx, hy, trivial⟩ trivial ⟨hh, trivial⟩

end LibPsatzMul

#print axioms LibPsatzMul.mult_pos
#print axioms LibPsatzMul.psatzM_sound
#print axioms LibPsatzMul.amgm_demo

#print axioms LibPsatzMul.pm_ok

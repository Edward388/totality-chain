/-
  lib/PolyaRay.lean — T46 shared library (G1959): Pólya certificates on the nonnegative orthant, shallow normal form.
  If (1 + t_0 + … + t_{n−1})^N·Q has nonnegative coefficients then Q(t) ≥ 0 for all t ≥ 0 (the factor is ≥ 1, so it
  cancels). Used by work/gen_cert.py ray_cert when the shifted polynomial has coefficients of both signs.

    sumV, polyaS, polyaG, sumV_nn, polyaS_pos, polyaG_sound, polya_demo
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.MixCert

namespace LibPolyaRay
open DetChain LibRing YMChain LibHandelman LibPolyN LibPolyNFast2 LibMixCert

def sumV : Nat → Nat → PEN
  | _, 0 => .c 0
  | i, n + 1 => .add (.v i) (sumV (i + 1) n)

def polyaS (n : Nat) : PEN := .add (.c 1) (sumV 0 n)

def polyaG (N n : Nat) (Q : PEN) : Bool := nnG (.mul (.pow (polyaS n) N) Q)

section
variable {R : Type} (K : CRing R) (O : ORing K)

theorem sumV_nn (env : List R) (henv : EnvNN K O env) : ∀ (n i : Nat), O.le K.zero (evalEN K env (sumV i n))
  | 0, _ => LibLCHeat.castN_nonneg K O 0
  | n + 1, i => nn_add K O _ _ (getV_nn K O env i henv) (sumV_nn env henv n (i + 1))

theorem polyaS_pos (h10 : K.one ≠ K.zero) (n : Nat) (env : List R) (henv : EnvNN K O env) :
    O.le K.zero (evalEN K env (polyaS n)) ∧ evalEN K env (polyaS n) ≠ K.zero := by
  have hT := sumV_nn K O env henv n 0
  have h1 : O.le K.zero (castZ K 1) := LibLCHeat.castN_nonneg K O 1
  have hS : O.le (castZ K 1) (K.add (castZ K 1) (evalEN K env (sumV 0 n))) := by
    have e := O.add_le_add _ _ _ _ (O.le_refl (castZ K 1)) hT
    rw [show K.add (castZ K 1) K.zero = castZ K 1 by generalize castZ K 1 = c; lib_ring] at e
    exact e
  refine ⟨O.le_trans _ _ _ h1 hS, fun h0 => ?_⟩
  have h0' : K.add (castZ K 1) (evalEN K env (sumV 0 n)) = K.zero := h0
  rw [h0'] at hS
  exact LibBernInterval.castN_succ_ne K O h10 0 (O.le_antisymm _ _ hS h1)

/-- **Pólya on the orthant:** (1 + Σt)^N·Q has nonnegative coefficients ⇒ Q(t) ≥ 0 for t ≥ 0. -/
theorem polyaG_sound (h10 : K.one ≠ K.zero) (N n : Nat) (Q : PEN) (h : polyaG N n Q = true) (env : List R)
    (henv : EnvNN K O env) : O.le K.zero (evalEN K env Q) := by
  have h1 : O.le K.zero (K.mul (pw K (evalEN K env (polyaS n)) N) (evalEN K env Q)) := nnG_sound K O _ h env henv
  have hp := polyaS_pos K O h10 n env henv
  exact LibBernInterval.cancel_nn K O _ _ (LibChebPow.pw_nonneg K O _ hp.1 N)
    (LibBernInterval.pw_pos K O h10 _ hp.1 hp.2 N) h1

end

/-- Q = 2 − t0 − t1 + t0² + t1² (coefficients of both signs); (1 + t0 + t1)³·Q has nonnegative coefficients. -/
def Qd : PEN := .add (.add (.add (.add (.c 2) (.neg (.v 0))) (.neg (.v 1))) (.pow (.v 0) 2)) (.pow (.v 1) 2)

theorem qd_ok : polyaG 3 2 Qd = true := by decide +kernel

/-- **Example: 0 ≤ 2 − t0 − t1 + t0² + t1² for t0, t1 ≥ 0** (Pólya exponent 3). -/
theorem polya_demo {R : Type} (K : CRing R) (O : ORing K) (h10 : K.one ≠ K.zero) (t0 t1 : R)
    (h0 : O.le K.zero t0) (h1 : O.le K.zero t1) : O.le K.zero (evalEN K [t0, t1] Qd) :=
  polyaG_sound K O h10 3 2 Qd qd_ok [t0, t1] ⟨h0, h1, trivial⟩

end LibPolyaRay

#print axioms LibPolyaRay.sumV_nn
#print axioms LibPolyaRay.polyaS_pos
#print axioms LibPolyaRay.polyaG_sound
#print axioms LibPolyaRay.polya_demo

#print axioms LibPolyaRay.qd_ok

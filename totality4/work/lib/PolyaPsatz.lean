/-
  lib/PolyaPsatz.lean — T46 shared library (G1993): Pólya–Positivstellensatz certificates on unbounded semialgebraic
  sets {t ≥ 0, g_j(t) ≥ 0}, shallow normal form.

    polyaPsatz D N n P gs ts   (D + 1)·(1 + t_0 + … + t_{n−1})^N·P − Σ λ ∏ g^e s² has nonnegative coefficients
    polyaPsatz_sound           polyaPsatz … = true, t ≥ 0, g_j(t) ≥ 0 ⇒ P(t) ≥ 0
  (N = 0: the scaled form of LibPsatzG.psatzG; empty gs: LibPolyaRay.polyaG.)  Used by work/gen_cert.py rayg.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PolyaRay
import lib.PsatzG

namespace LibPolyaPsatz
open DetChain LibRing YMChain LibHandelman LibPolyN LibPolyNFast2 LibPsatzN LibPsatzG LibPolyaRay

def polyaPsatz (D N n : Nat) (P : PEN) (gs : List PEN) (ts : List (Nat × List Nat × PEN)) : Bool :=
  nnG (.add (.mul (.c (Int.ofNat (D + 1))) (.mul (.pow (polyaS n) N) P)) (.neg (handelSF gs ts)))

section
variable {R : Type} (K : CRing R) (O : ORing K)

/-- **Pólya–Psatz.** -/
theorem polyaPsatz_sound (h10 : K.one ≠ K.zero) (D N n : Nat) (P : PEN) (gs : List PEN) (ts : List (Nat × List Nat × PEN))
    (h : polyaPsatz D N n P gs ts = true) (env : List R) (henv : EnvNN K O env) (hg : GensNNN K O env gs) :
    O.le K.zero (evalEN K env P) := by
  have h1 := nnG_sound K O _ h env henv
  have h2 : O.le K.zero (K.mul (castN K (D + 1)) (K.mul (pw K (evalEN K env (polyaS n)) N) (evalEN K env P))) :=
    split_nn K O _ _ h1 (handelSF_nn K O env gs hg ts)
  have h3 := LibBernInterval.cancel_nn K O _ _ (LibLCHeat.castN_nonneg K O _) (LibBernInterval.castN_succ_ne K O h10 D) h2
  have hp := polyaS_pos K O h10 n env henv
  exact LibBernInterval.cancel_nn K O _ _ (LibChebPow.pw_nonneg K O _ hp.1 N)
    (LibBernInterval.pw_pos K O h10 _ hp.1 hp.2 N) h3

end

/-- Demo: t₁ ≥ 0, t₀ ≥ 0 and g = t₁ − t₀² ≥ 0 give P = 1 + t₁ − t₀² ≥ 0 (P = 1 + g; λ = 1, N = 0, D = 0). -/
def Pd : PEN := .add (.add (.c 1) (.v 1)) (.neg (.pow (.v 0) 2))
def gd : PEN := .add (.v 1) (.neg (.pow (.v 0) 2))

theorem pd_ok : polyaPsatz 0 0 2 Pd [gd] [(1, [1], .c 1)] = true := by decide +kernel

theorem polyaPsatz_demo {R : Type} (K : CRing R) (O : ORing K) (h10 : K.one ≠ K.zero) (t0 t1 : R)
    (h0 : O.le K.zero t0) (h1 : O.le K.zero t1) (hg : O.le K.zero (evalEN K [t0, t1] gd)) :
    O.le K.zero (evalEN K [t0, t1] Pd) :=
  polyaPsatz_sound K O h10 0 0 2 Pd [gd] _ pd_ok [t0, t1] ⟨h0, h1, trivial⟩ ⟨hg, trivial⟩

end LibPolyaPsatz

#print axioms LibPolyaPsatz.polyaPsatz_sound
#print axioms LibPolyaPsatz.polyaPsatz_demo

#print axioms LibPolyaPsatz.pd_ok

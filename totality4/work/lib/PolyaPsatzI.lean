/-
  lib/PolyaPsatzI.lean — T46 shared library (G1995): LibPolyaPsatz with equality constraints.

    polyaPsatzI D N n P gs ts hs ms   (D + 1)·(1 + Σt)^N·P − Σ λ ∏ g^e s² − Σ m_i h_i has nonnegative coefficients
    polyaPsatzI_sound                 … = true, t ≥ 0, g_j(t) ≥ 0, h_i(t) = 0 ⇒ P(t) ≥ 0
  Used by work/gen_cert.py rayg --eqs.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PolyaPsatz

namespace LibPolyaPsatzI
open DetChain LibRing YMChain LibHandelman LibPolyN LibPolyNFast2 LibPsatzN LibPsatzG LibPolyaRay

def polyaPsatzI (D N n : Nat) (P : PEN) (gs : List PEN) (ts : List (Nat × List Nat × PEN)) (hs ms : List PEN) : Bool :=
  nnG (.add (.add (.mul (.c (Int.ofNat (D + 1))) (.mul (.pow (polyaS n) N) P)) (.neg (handelSF gs ts))) (.neg (sumMul hs ms)))

section
variable {R : Type} (K : CRing R) (O : ORing K)

/-- **Pólya–Psatz with equalities.** -/
theorem polyaPsatzI_sound (h10 : K.one ≠ K.zero) (D N n : Nat) (P : PEN) (gs : List PEN)
    (ts : List (Nat × List Nat × PEN)) (hs ms : List PEN)
    (h : polyaPsatzI D N n P gs ts hs ms = true) (env : List R) (henv : EnvNN K O env) (hg : GensNNN K O env gs)
    (hz : AllZero K env hs) : O.le K.zero (evalEN K env P) := by
  have h1 := nnG_sound K O _ h env henv
  have h1' : O.le K.zero (K.add (K.add (K.mul (castN K (D + 1)) (K.mul (pw K (evalEN K env (polyaS n)) N) (evalEN K env P)))
      (K.neg (evalEN K env (handelSF gs ts)))) (K.neg (evalEN K env (sumMul hs ms)))) := h1
  rw [sumMul_zero K env hs ms hz, show ∀ A : R, K.add A (K.neg K.zero) = A from fun A => by lib_ring] at h1'
  have h2 := split_nn K O _ _ h1' (handelSF_nn K O env gs hg ts)
  have h3 := LibBernInterval.cancel_nn K O _ _ (LibLCHeat.castN_nonneg K O _) (LibBernInterval.castN_succ_ne K O h10 D) h2
  have hp := polyaS_pos K O h10 n env henv
  exact LibBernInterval.cancel_nn K O _ _ (LibChebPow.pw_nonneg K O _ hp.1 N)
    (LibBernInterval.pw_pos K O h10 _ hp.1 hp.2 N) h3

end

/-- Demo: t₀, t₁ ≥ 0 and h = t₀t₁ − 1 = 0 give P = t₀ + t₁ + 2t₀t₁ − 2 ≥ 0 (P − 2h = t₀ + t₁ has nonnegative coefficients). -/
def Pe : PEN := .add (.add (.add (.v 0) (.v 1)) (.mul (.c 2) (.mul (.v 0) (.v 1)))) (.neg (.c 2))
def he : PEN := .add (.mul (.v 0) (.v 1)) (.neg (.c 1))

theorem pe_ok : polyaPsatzI 0 0 2 Pe [] [] [he] [.c 2] = true := by decide +kernel

theorem polyaPsatzI_demo {R : Type} (K : CRing R) (O : ORing K) (h10 : K.one ≠ K.zero) (t0 t1 : R)
    (h0 : O.le K.zero t0) (h1 : O.le K.zero t1) (hh : evalEN K [t0, t1] he = K.zero) :
    O.le K.zero (evalEN K [t0, t1] Pe) :=
  polyaPsatzI_sound K O h10 0 0 2 Pe [] [] [he] [.c 2] pe_ok [t0, t1] ⟨h0, h1, trivial⟩ trivial ⟨hh, trivial⟩

end LibPolyaPsatzI

#print axioms LibPolyaPsatzI.polyaPsatzI_sound
#print axioms LibPolyaPsatzI.polyaPsatzI_demo

#print axioms LibPolyaPsatzI.pe_ok

/-
  lib/TlatTrOld.lean — T46 shared library: the trace from Gamma_0(N p) to Gamma_0(N) on a p-oldform
  f = g + B_p h with g, h Gamma_0(N)-invariant: Tr f = (p + 1) g + T_p h
  (lib/TlatTrConst.tr_const, lib/TlatTrBp.tr_bp, additivity of the trace).
    tr_add       Tr (f1 + f2) = Tr f1 + Tr f2
    tr_pold      Tr (g + B_p h) = (p + 1) g + T_p h
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.TlatTrBp

namespace LibTlatTrOld
open DetChain LibRing LibHamSplit LibSL2Z LibSum LibSemi LibHeckeLattice LibGamma0 LibCastZ LibTlatBd LibTlatTrace2
  LibTlatTrConst LibTlatTrBp

section
variable {V : Type} (K : CRing V)

theorem tr_add (q : Nat) (c : Int) (f1 f2 : V × V → V) (ω : V × V) :
    Tr2 K q c (fun w => K.add (f1 w) (f2 w)) ω = K.add (Tr2 K q c f1 ω) (Tr2 K q c f2 ω) :=
  sum_add (toSemi K) _ _ (rng (q + 3))

/-- **Trace of a p-oldform**: Tr (g + B_p h) = (p + 1) g + T_p h. -/
theorem tr_pold (q : Nat) (hP : ∀ d, d ∣ q + 2 → d = 1 ∨ d = q + 2) (N u v : Int)
    (h1 : Z.add (Z.mul N u) (Z.neg (Z.mul ((q + 2 : Nat) : Int) v)) = Z.one) (g h : V × V → V)
    (hg : ∀ γ, G0 Z N γ → ∀ ω, g (actC K γ ω) = g ω) (hh : ∀ γ, G0 Z N γ → ∀ ω, h (actC K γ ω) = h ω) (ω : V × V) :
    Tr2 K q (Z.mul N u) (fun w => K.add (g w) (Bd K (q + 2) h w)) ω
      = K.add (K.mul (castZ K ((q + 3 : Nat) : Int)) (g ω)) (Tlat K (q + 1) h ω) := by
  rw [tr_add, tr_const K q N u g hg ω, tr_bp K q hP N u v h1 h hh ω]
end

end LibTlatTrOld

#print axioms LibTlatTrOld.tr_add
#print axioms LibTlatTrOld.tr_pold

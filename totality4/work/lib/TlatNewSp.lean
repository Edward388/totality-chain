/-
  lib/TlatNewSp.lean — T46 shared library: linearity of the trace from Gamma_0(N p) to Gamma_0(N) (lib/TlatTrace2)
  and the trace condition of a p-newform on a p-oldform: if Tr (g + B_p h) = 0 with g, h Gamma_0(N)-invariant, then
  (p + 1) g = − T_p h (lib/TlatTrOld.tr_pold).
    tr_smul, tr_neg, tr_zero     the trace is linear
    TrFree, trfree_add, trfree_smul   functions with zero trace form a submodule
    pold_trfree                  Tr (g + B_p h) = 0  ↔  (p + 1) g + T_p h = 0 (pointwise)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.TlatTrOld

namespace LibTlatNewSp
open DetChain LibRing LibHamSplit LibSL2Z LibSum LibSemi LibHeckeLattice LibGamma0 LibCastZ LibTlatBd LibTlatTrace2
  LibTlatTrConst LibTlatTrBp LibTlatTrOld

section
variable {V : Type} (K : CRing V)

theorem tr_smul (q : Nat) (c : Int) (a : V) (f : V × V → V) (ω : V × V) :
    Tr2 K q c (fun w => K.mul a (f w)) ω = K.mul a (Tr2 K q c f ω) :=
  (mul_sum (toSemi K) a _ (rng (q + 3))).symm

theorem tr_neg (q : Nat) (c : Int) (f : V × V → V) (ω : V × V) :
    Tr2 K q c (fun w => K.neg (f w)) ω = K.neg (Tr2 K q c f ω) :=
  sum_neg K _ (rng (q + 3))

theorem tr_zero (q : Nat) (c : Int) (ω : V × V) : Tr2 K q c (fun _ => K.zero) ω = K.zero :=
  sum_zero (toSemi K) (rng (q + 3))

/-- Functions whose trace vanishes everywhere. -/
def TrFree (q : Nat) (c : Int) (f : V × V → V) : Prop := ∀ ω, Tr2 K q c f ω = K.zero

theorem trfree_add (q : Nat) (c : Int) (f1 f2 : V × V → V) (h1 : TrFree K q c f1) (h2 : TrFree K q c f2) :
    TrFree K q c (fun w => K.add (f1 w) (f2 w)) := fun ω => by
  rw [tr_add, h1 ω, h2 ω]; lib_ring

theorem trfree_smul (q : Nat) (c : Int) (a : V) (f : V × V → V) (h : TrFree K q c f) :
    TrFree K q c (fun w => K.mul a (f w)) := fun ω => by
  rw [tr_smul, h ω]; lib_ring

/-- **Trace condition on a p-oldform**: Tr (g + B_p h) vanishes exactly when (p + 1) g + T_p h does. -/
theorem pold_trfree (q : Nat) (hP : ∀ d, d ∣ q + 2 → d = 1 ∨ d = q + 2) (N u v : Int)
    (h1 : Z.add (Z.mul N u) (Z.neg (Z.mul ((q + 2 : Nat) : Int) v)) = Z.one) (g h : V × V → V)
    (hg : ∀ γ, G0 Z N γ → ∀ ω, g (actC K γ ω) = g ω) (hh : ∀ γ, G0 Z N γ → ∀ ω, h (actC K γ ω) = h ω) :
    TrFree K q (Z.mul N u) (fun w => K.add (g w) (Bd K (q + 2) h w))
      ↔ ∀ ω, K.add (K.mul (castZ K ((q + 3 : Nat) : Int)) (g ω)) (Tlat K (q + 1) h ω) = K.zero :=
  ⟨fun H ω => (tr_pold K q hP N u v h1 g h hg hh ω).symm.trans (H ω),
   fun H ω => (tr_pold K q hP N u v h1 g h hg hh ω).trans (H ω)⟩
end

end LibTlatNewSp

#print axioms LibTlatNewSp.tr_smul
#print axioms LibTlatNewSp.tr_neg
#print axioms LibTlatNewSp.tr_zero
#print axioms LibTlatNewSp.trfree_add
#print axioms LibTlatNewSp.trfree_smul
#print axioms LibTlatNewSp.pold_trfree

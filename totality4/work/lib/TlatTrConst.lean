/-
  lib/TlatTrConst.lean — T46 shared library: the trace from Gamma_0(N p) to Gamma_0(N) (lib/TlatTrace2) on a
  function that is already Gamma_0(N)-invariant is multiplication by p + 1 (every representative lies in
  Gamma_0(N)), and on B_d-images it is (p + 1) B_d.
    tr_const       g Gamma_0(N)-invariant ⇒ Tr g = (p + 1) g
    tr_old_const   f = B_d g with g Gamma_0(N')-invariant, N = N' d ⇒ Tr f = (p + 1) f
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.TlatOldTr

namespace LibTlatTrConst
open DetChain LibRing LibHamSplit LibSL2Z LibSum LibSemi LibHeckeLattice LibGamma0 LibCastZ LibTlatBd LibTlatTrace2
  LibTlatOldAL LibTlatOldTr LibHeckeLattice LibHeckeAct

section
variable {V : Type} (K : CRing V)

/-- **Trace of a level-N function**: Tr g = (p + 1) g. -/
theorem tr_const (q : Nat) (N u : Int) (g : V × V → V) (hg : ∀ γ, G0 Z N γ → ∀ ω, g (actC K γ ω) = g ω) (ω : V × V) :
    Tr2 K q (Z.mul N u) g ω = K.mul (castZ K ((q + 3 : Nat) : Int)) (g ω) := by
  unfold Tr2
  rw [sum_ext (toSemi K) _ (fun _ => g ω) (fun i => hg _ (rep_g0 N u i) ω)]
  exact sum_const_rng K (g ω) (q + 3)

/-- **Trace of an oldform from level N'**: Tr (B_d g) = (p + 1) B_d g. -/
theorem tr_old_const (q : Nat) (N' : Int) (d : Nat) (u : Int) (g : V × V → V)
    (hg : ∀ γ, G0 Z N' γ → ∀ ω, g (actC K γ ω) = g ω) (ω : V × V) :
    Tr2 K q (cc N' d u) (Bd K d g) ω = K.mul (castZ K ((q + 3 : Nat) : Int)) (Bd K d g ω) := by
  have hB : ∀ γ, G0 Z (Z.mul N' (d : Int)) γ → ∀ ω, Bd K d g (actC K γ ω) = Bd K d g ω := fun γ hγ ω => by
    obtain ⟨a, b, c, e'⟩ := γ
    obtain ⟨k, hk⟩ := hγ.2
    have hc : c = Z.mul (d : Int) (Z.mul N' k) := by
      rw [show c = Z.mul (Z.mul N' (d : Int)) k from hk]; lib_ring
    have hdet : Z.add (Z.mul a e') (Z.neg (Z.mul b c)) = Z.one := hγ.1
    show g (actC K (U d 0 1) (actC K ⟨a, b, c, e'⟩ ω)) = g (actC K (U d 0 1) ω)
    rw [← actC_mul K (U d 0 1), hc, bd_move, actC_mul]
    refine hg _ ⟨?_, ⟨k, rfl⟩⟩ _
    show Z.add (Z.mul a e') (Z.neg (Z.mul (Z.mul (d : Int) b) (Z.mul N' k))) = Z.one
    rw [← hdet, hc]; lib_ring
  have e : cc N' d u = Z.mul (Z.mul N' (d : Int)) u := by show Z.mul N' (Z.mul (d : Int) u) = _; lib_ring
  rw [e]
  exact tr_const K q (Z.mul N' (d : Int)) u (Bd K d g) hB ω
end

end LibTlatTrConst

#print axioms LibTlatTrConst.tr_const
#print axioms LibTlatTrConst.tr_old_const

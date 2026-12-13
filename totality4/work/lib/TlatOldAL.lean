/-
  lib/TlatOldAL.lean — T46 shared library: the B_d-image ("oldform") predicate on lattice functions and its closure
  under Atkin–Lehner matrices.
  OldBd Nl d f: f = B_d g for some Gamma_0(Nl)-invariant g. With N = Q M d and W = WQ Q (M d) x y z w:
    old_al        OldBd (Q M) d f ⇒ OldBd (Q M) d (f ∘ W)      (lib/TlatALBd.bd_al + lib/TlatAL.al_G0)
    old_add       OldBd is closed under sums of functions
    old_G0        OldBd (Q M) d f ⇒ f is Gamma_0(Q M d)-invariant
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.TlatALBd

namespace LibTlatOldAL
open DetChain LibRing LibHamSplit LibSL2Elem LibSL2Z LibHeckeLattice LibGamma0 LibHeckeAct LibTlatAL LibTlatBd
  LibTlatALBd

section
variable {V : Type} (K : CRing V)

/-- f is B_d of a Gamma_0(Nl)-invariant function. -/
def OldBd (Nl : Int) (d : Nat) (f : V × V → V) : Prop :=
  ∃ g : V × V → V, (∀ γ, G0 Z Nl γ → ∀ ω, g (actC K γ ω) = g ω) ∧ ∀ ω, f ω = Bd K d g ω

/-- **Oldforms are closed under W_Q.** -/
theorem old_al (d : Nat) (Q M x y z w : Int)
    (h : sub Z (Z.mul (Z.mul Q x) w) (Z.mul (Z.mul y (Z.mul M (d : Int))) z) = Z.one)
    (f : V × V → V) (hf : OldBd K (Z.mul Q M) d f) :
    OldBd K (Z.mul Q M) d (fun u => f (actC K (WQ Q (Z.mul M (d : Int)) x y z w) u)) := by
  obtain ⟨g, hg, e⟩ := hf
  have h' : sub Z (Z.mul (Z.mul Q x) w) (Z.mul (Z.mul (Z.mul (d : Int) y) M) z) = Z.one := by
    rw [al_cond_bd]; exact h
  refine ⟨fun u => g (actC K (WQ Q M x (Z.mul (d : Int) y) z w) u),
    fun γ hγ ω => al_G0 K Q M x (Z.mul (d : Int) y) z w h' g hg γ hγ ω, fun ω => ?_⟩
  show f (actC K (WQ Q (Z.mul M (d : Int)) x y z w) ω) = _
  rw [e]; exact bd_al K d Q M x y z w g ω

/-- **Oldforms are closed under sums.** -/
theorem old_add (Nl : Int) (d : Nat) (f1 f2 : V × V → V) (h1 : OldBd K Nl d f1) (h2 : OldBd K Nl d f2) :
    OldBd K Nl d (fun u => K.add (f1 u) (f2 u)) := by
  obtain ⟨g1, hg1, e1⟩ := h1
  obtain ⟨g2, hg2, e2⟩ := h2
  refine ⟨fun u => K.add (g1 u) (g2 u), fun γ hγ ω => ?_, fun ω => ?_⟩
  · show K.add (g1 (actC K γ ω)) (g2 (actC K γ ω)) = K.add (g1 ω) (g2 ω)
    rw [hg1 γ hγ, hg2 γ hγ]
  · show K.add (f1 ω) (f2 ω) = K.add (g1 (actC K (U d 0 1) ω)) (g2 (actC K (U d 0 1) ω))
    rw [e1, e2]; rfl

/-- **Oldforms of level Q M from B_d are Gamma_0(Q M d)-invariant.** -/
theorem old_G0 (d : Nat) (Q M : Int) (f : V × V → V) (hf : OldBd K (Z.mul Q M) d f)
    (γ : M2 Int) (hγ : G0 Z (Z.mul Q (Z.mul M (d : Int))) γ) (ω : V × V) : f (actC K γ ω) = f ω := by
  obtain ⟨g, hg, e⟩ := hf
  rw [e, e]
  obtain ⟨a, b, c, e'⟩ := γ
  obtain ⟨k, hk⟩ := hγ.2
  have hc : c = Z.mul (d : Int) (Z.mul (Z.mul Q M) k) := by
    rw [show c = Z.mul (Z.mul Q (Z.mul M (d : Int))) k from hk]; lib_ring
  have hdet : Z.add (Z.mul a e') (Z.neg (Z.mul b c)) = Z.one := hγ.1
  show g (actC K (U d 0 1) (actC K ⟨a, b, c, e'⟩ ω)) = g (actC K (U d 0 1) ω)
  rw [← actC_mul K (U d 0 1), hc, bd_move, actC_mul]
  refine hg _ ⟨?_, ⟨k, rfl⟩⟩ _
  show Z.add (Z.mul a e') (Z.neg (Z.mul (Z.mul (d : Int) b) (Z.mul (Z.mul Q M) k))) = Z.one
  rw [← hdet, hc]; lib_ring
end

end LibTlatOldAL

#print axioms LibTlatOldAL.old_al
#print axioms LibTlatOldAL.old_add
#print axioms LibTlatOldAL.old_G0

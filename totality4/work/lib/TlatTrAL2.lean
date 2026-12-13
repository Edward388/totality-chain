/-
  lib/TlatTrAL2.lean — T46 shared library: the trace and Atkin–Lehner on classical functions. For f
  Gamma_0(N p)-invariant of weight k (N = Q M, p prime, N u − p v = 1) and W = WQ Q M a b (p c0) d:
    classical_tr_al     the classical function of Tr (f ∘ W) is the classical function of (Tr f) ∘ W
    classical_tr_al_G0  and it is automorphic of weight k for Gamma_0(N)
  (lib/TlatTrAL.tr_al, lib/TlatTrace2.tr2_inv, lib/TlatClassical8.tr2_weight, lib/TlatAL2.classical_al).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.TlatTrAL
import lib.TlatClassical8
import lib.TlatAL2

namespace LibTlatTrAL2
open DetChain LibRing LibHamSplit LibSL2Z LibHeckeLattice LibHeckePPs LibMobiusTr LibCastZ LibAutoFactor
  LibTlatClassical LibGamma0 LibTlatTrace2 LibTlatClassical8 LibTlatAL LibTlatAL2 LibTlatTrAL

section
variable {V : Type} (K : CRing V) (inv : V → V) (hinv : ∀ x, x ≠ K.zero → K.mul x (inv x) = K.one)

/-- **Classical trace and W_Q**: F_{Tr (f ∘ W)} = F_{(Tr f) ∘ W}. -/
theorem classical_tr_al (q Q : Nat) (hQ : 0 < Q) (hP : ∀ d, d ∣ q + 2 → d = 1 ∨ d = q + 2) (M u v : Int)
    (h1 : Z.add (Z.mul (Nz Q M) u) (Z.neg (Z.mul (Pz q) v)) = Z.one)
    (a b c0 d : Int) (h : cond q Q M a b c0 d) (f : V × V → V)
    (hf : ∀ γ, G0 Z (Z.mul (Nz Q M) (Pz q)) γ → ∀ ω, f (actC K γ ω) = f ω) (z : V) :
    Fz K (Tr2 K q (Z.mul (Nz Q M) u) (fun w => f (actC K (WN q Q M a b c0 d) w))) z
      = Fz K (fun w => Tr2 K q (Z.mul (Nz Q M) u) f (actC K (WN q Q M a b c0 d) w)) z :=
  tr_al K q Q hQ hP M u v h1 a b c0 d h f hf (z, K.one)

include hinv in
/-- **Automorphy**: the classical function of (Tr f) ∘ W is automorphic of weight k for Gamma_0(N). -/
theorem classical_tr_al_G0 (k q Q : Nat) (hP : ∀ d, d ∣ q + 2 → d = 1 ∨ d = q + 2) (M u v : Int)
    (h1 : Z.add (Z.mul (Nz Q M) u) (Z.neg (Z.mul (Pz q) v)) = Z.one)
    (a b c0 d : Int) (h : cond q Q M a b c0 d) (f : V × V → V)
    (hhom : ∀ s ω, s ≠ K.zero → K.mul (pw K s k) (f (scl K s ω)) = f ω)
    (hf : ∀ γ, G0 Z (Z.mul (Nz Q M) (Pz q)) γ → ∀ ω, f (actC K γ ω) = f ω)
    (γ : M2 Int) (hγ : G0 Z (Z.mul (Q : Int) M) γ) (z0 : V) (hj : jz K (Mc K γ) z0 ≠ K.zero) :
    Fz K (fun w => Tr2 K q (Z.mul (Nz Q M) u) f (actC K (WN q Q M a b c0 d) w)) (mob K inv (Mc K γ) z0)
      = K.mul (pw K (jz K (Mc K γ) z0) k)
          (Fz K (fun w => Tr2 K q (Z.mul (Nz Q M) u) f (actC K (WN q Q M a b c0 d) w)) z0) :=
  classical_al K inv hinv k (Q : Int) M a b (Z.mul (Pz q) c0) d h (Tr2 K q (Z.mul (Nz Q M) u) f)
    (fun s ω hs => tr2_weight K inv hinv k q _ f hhom s ω hs)
    (fun g hg ω => tr2_inv K q hP (Nz Q M) u v h1 f hf g hg ω) γ hγ z0 hj
end

end LibTlatTrAL2

#print axioms LibTlatTrAL2.classical_tr_al
#print axioms LibTlatTrAL2.classical_tr_al_G0

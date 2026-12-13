/-
  lib/TlatClassical8.lean — T46 shared library: the trace from Gamma_0(N p) to Gamma_0(N) (lib/TlatTrace2) on the
  classical function F(z) = f(z, 1), over a commutative ring with an inverse function inv (x ≠ 0 ⇒ x inv x = 1).
    tr2_weight        the trace keeps weight k
    classical_tr2     f Gamma_0(N p)-invariant of weight k (p prime, N u − p v = 1) ⇒ the classical function of
                      Tr f is automorphic of weight k for Gamma_0(N)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.TlatClassical7
import lib.TlatTrace2

namespace LibTlatClassical8
open DetChain LibRing LibHamSplit LibSL2Z LibHeckeLattice LibHeckePPs LibMobiusTr LibCastZ LibAutoFactor
  LibTlatClassical LibTlatClassical3 LibGamma0 LibTlatHomog LibTlatTrace2 LibSum LibSemi

section
variable {V : Type} (K : CRing V) (inv : V → V) (hinv : ∀ x, x ≠ K.zero → K.mul x (inv x) = K.one)

include hinv in
/-- The trace keeps weight k. -/
theorem tr2_weight (k q : Nat) (c : Int) (f : V × V → V)
    (hhom : ∀ s ω, s ≠ K.zero → K.mul (pw K s k) (f (scl K s ω)) = f ω) (s : V) (ω : V × V) (hs : s ≠ K.zero) :
    K.mul (pw K s k) (Tr2 K q c f (scl K s ω)) = Tr2 K q c f ω := by
  have e : Tr2 K q c f (scl K s ω)
      = sum (toSemi K) (fun i => K.mul (pw K (inv s) k) (f (actC K (Rep c i) ω))) (rng (q + 3)) :=
    sum_ext (toSemi K) _ _ (fun i => by
      show f (actC K (Rep c i) (scl K s ω)) = _
      rw [actC_scl, f_scl_inv K inv hinv k f hhom s _ hs]) _
  have e2 : sum (toSemi K) (fun i => K.mul (pw K (inv s) k) (f (actC K (Rep c i) ω))) (rng (q + 3))
      = K.mul (pw K (inv s) k) (Tr2 K q c f ω) :=
    (mul_sum (toSemi K) (pw K (inv s) k) (fun i => f (actC K (Rep c i) ω)) (rng (q + 3))).symm
  rw [e, e2]
  rw [show K.mul (pw K s k) (K.mul (pw K (inv s) k) (Tr2 K q c f ω))
      = K.mul (pw K (K.mul s (inv s)) k) (Tr2 K q c f ω) by rw [pw_mul']; lib_ring, hinv s hs, pw_one']
  lib_ring

include hinv in
/-- **Classical trace**: the classical function of Tr_{Np → N} f is automorphic of weight k for Gamma_0(N). -/
theorem classical_tr2 (k q : Nat) (hP : ∀ d, d ∣ q + 2 → d = 1 ∨ d = q + 2) (N u v : Int)
    (h1 : Z.add (Z.mul N u) (Z.neg (Z.mul ((q + 2 : Nat) : Int) v)) = Z.one) (f : V × V → V)
    (hhom : ∀ s ω, s ≠ K.zero → K.mul (pw K s k) (f (scl K s ω)) = f ω)
    (hf : ∀ γ, G0 Z (Z.mul N ((q + 2 : Nat) : Int)) γ → ∀ ω, f (actC K γ ω) = f ω)
    (G : M2 Int) (hG : G0 Z N G) (z : V) (hj : jz K (Mc K G) z ≠ K.zero) :
    Fz K (Tr2 K q (Z.mul N u) f) (mob K inv (Mc K G) z)
      = K.mul (pw K (jz K (Mc K G) z) k) (Fz K (Tr2 K q (Z.mul N u) f) z) :=
  classical_auto K inv hinv k (Tr2 K q (Z.mul N u) f)
    (fun s ω hs => tr2_weight K inv hinv k q (Z.mul N u) f hhom s ω hs) G
    (fun ω => tr2_inv K q hP N u v h1 f hf G hG ω) z hj
end

end LibTlatClassical8

#print axioms LibTlatClassical8.tr2_weight
#print axioms LibTlatClassical8.classical_tr2

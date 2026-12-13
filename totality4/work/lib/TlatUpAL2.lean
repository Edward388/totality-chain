/-
  lib/TlatUpAL2.lean — T46 shared library: classical U_p commutes with classical W_Q. For a Gamma_0(QM)-invariant
  lattice function f of weight k with M = p m and G(z) = f(W_Q (z, 1)):
    Σ_{b < p} p^(−k) G((z + b)/p) = (U_p f)(W_Q (z, 1)).
    classical_up_al    lib/TlatClassical5.fz_up for f ∘ W_Q, then lib/TlatUpAL.up_al
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.TlatUpAL
import lib.TlatClassical5
import lib.TlatAL2

namespace LibTlatUpAL2
open DetChain LibRing LibHamSplit LibSL2Z LibSum LibSemi LibHeckeLattice LibHeckePPs LibCastZ LibGamma0
  LibTlatClassical LibTlatClassical5 LibTlatAL LibTlatAL2 LibTlatUp LibTlatUpAL LibLegSum

section
variable {V : Type} (K : CRing V) (inv : V → V) (hinv : ∀ x, x ≠ K.zero → K.mul x (inv x) = K.one)

include hinv in
/-- **Classical U_p commutes with classical W_Q** (p | N/Q). -/
theorem classical_up_al (k q : Nat) (Q m x y z w : Int)
    (h : sub Z (Z.mul (Z.mul Q x) w) (Z.mul (Z.mul y (Z.mul (Pz q) m)) z) = Z.one)
    (f : V × V → V) (hhom : ∀ s ω, s ≠ K.zero → K.mul (pw K s k) (f (scl K s ω)) = f ω)
    (hf : ∀ γ, G0 Z (Z.mul Q (Z.mul (Pz q) m)) γ → ∀ ω, f (actC K γ ω) = f ω)
    (hp : castZ K ((q + 2 : Nat) : Int) ≠ K.zero) (z0 : V) :
    sum (toSemi K) (fun (b : Nat) => K.mul (pw K (inv (castZ K ((q + 2 : Nat) : Int))) k)
      (Fz K (fun u => f (actC K (WQ Q (Z.mul (Pz q) m) x y z w) u))
        (K.mul (K.add z0 (castZ K (b : Int))) (inv (castZ K ((q + 2 : Nat) : Int)))))) (rng (q + 2))
      = Fz K (fun u => Up K q f (actC K (WQ Q (Z.mul (Pz q) m) x y z w) u)) z0 := by
  rw [← fz_up K inv hinv k q (fun u => f (actC K (WQ Q (Z.mul (Pz q) m) x y z w) u))
    (fun s ω hs => comp_weight K k (WQ Q (Z.mul (Pz q) m) x y z w) f hhom s ω hs) hp z0]
  exact up_al K q Q m x y z w h f hf (z0, K.one)
end

end LibTlatUpAL2

#print axioms LibTlatUpAL2.classical_up_al

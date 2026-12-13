/-
  lib/TlatALTn2.lean — T46 shared library: the classical Hecke operator commutes with the classical
  Atkin–Lehner operator. For a Gamma_0(N)-invariant lattice function f of weight k (N = Q M, (n + 1, N) = 1)
  and G(z) = f(W_Q (z, 1)), the classical sum
    Σ_{AD = n+1, 0 ≤ B < D} D^(−k) G((A z + B)/D)
  equals (T_n f)(W_Q (z, 1)), the classical function of (T_n f) ∘ W_Q.
    classical_tn_al    lib/TlatClassical3.fz_tlat for f ∘ W_Q, then lib/TlatALTn.tn_al
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.TlatALTn
import lib.TlatClassical3

namespace LibTlatALTn2
open DetChain LibRing LibHamSplit LibSL2Z LibSum LibSemi LibHeckeLattice LibHeckePPs LibCastZ LibGamma0
  LibTlatClassical LibTlatClassical3 LibTlatAL LibTlatAL2 LibTlatALTn LibLegSum LibHeckeSum LibHeckeBox

section
variable {V : Type} (K : CRing V) (inv : V → V) (hinv : ∀ x, x ≠ K.zero → K.mul x (inv x) = K.one)

include hinv in
/-- **Classical T_n commutes with classical W_Q.** -/
theorem classical_tn_al (k n Q : Nat) (hQ : 0 < Q) (M a b c d u v : Int)
    (h : sub Z (Z.mul (Z.mul (Q : Int) a) d) (Z.mul (Z.mul b M) c) = Z.one)
    (huv : Z.add (Z.mul u ((n + 1 : Nat) : Int)) (Z.mul v (Z.mul (Q : Int) M)) = Z.one)
    (f : V × V → V) (hhom : ∀ s ω, s ≠ K.zero → K.mul (pw K s k) (f (scl K s ω)) = f ω)
    (hf : ∀ γ, G0 Z (Z.mul (Q : Int) M) γ → ∀ ω, f (actC K γ ω) = f ω)
    (hpos : ∀ m : Nat, castZ K ((m + 1 : Nat) : Int) ≠ K.zero) (z : V) :
    sum (toSemi K) (fun x => K.mul (indK (toSemi K) (validB n x))
      (K.mul (pw K (inv (castZ K (x.2.2 : Int))) k)
        (Fz K (fun w => f (actC K (Wm Q M a b c d) w))
          (K.mul (K.add (K.mul (castZ K (x.1 : Int)) z) (castZ K (x.2.1 : Int))) (inv (castZ K (x.2.2 : Int)))))))
      (box (n + 2))
      = Fz K (fun w => Tlat K n f (actC K (Wm Q M a b c d) w)) z := by
  rw [← fz_tlat K inv hinv k n (fun w => f (actC K (Wm Q M a b c d) w))
    (fun s ω hs => comp_weight K k (Wm Q M a b c d) f hhom s ω hs) hpos z]
  exact tn_al K n Q hQ M a b c d u v h huv f hf (z, K.one)
end

end LibTlatALTn2

#print axioms LibTlatALTn2.classical_tn_al

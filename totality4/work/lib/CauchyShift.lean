/-
  lib/CauchyShift.lean — T46 shared library: shifts and subsequences of Cauchy sequences (ordered field).
    cauchy_shift            Cauchy x ⇒ Cauchy (n ↦ x (n + k))
    cauchy_subseq           Cauchy x, φ strictly increasing ⇒ Cauchy (x ∘ φ)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.SConvSubseq

namespace LibCauchyShift
open DetChain LibRing LibCS LibGron LibCauchy LibSConvSubseq

variable {R : Type} (K : CRing R) (P : Pos K)

theorem cauchy_shift {x : Nat → R} (k : Nat) (h : Cauchy K P x) : Cauchy K P (fun n => x (n + k)) := fun e he => by
  obtain ⟨N, hN⟩ := h e he
  exact ⟨N, fun m n hm hn => hN (m + k) (n + k) (Nat.le_trans hm (Nat.le_add_right m k))
    (Nat.le_trans hn (Nat.le_add_right n k))⟩

theorem cauchy_subseq {x : Nat → R} {φ : Nat → Nat} (hφ : StrictInc φ) (h : Cauchy K P x) :
    Cauchy K P (fun n => x (φ n)) := fun e he => by
  obtain ⟨N, hN⟩ := h e he
  exact ⟨N, fun m n hm hn => hN (φ m) (φ n) (Nat.le_trans hm (le_of_strictInc hφ m))
    (Nat.le_trans hn (le_of_strictInc hφ n))⟩

end LibCauchyShift

#print axioms LibCauchyShift.cauchy_shift
#print axioms LibCauchyShift.cauchy_subseq

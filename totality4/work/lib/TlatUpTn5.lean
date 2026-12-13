/-
  lib/TlatUpTn5.lean — T46 shared library: U_p and T_n commute on Gamma_0(M)-invariant lattice functions when
  n + 1 is coprime to p (lib/TlatUpTn–TlatUpTn4: both sides are sums over pairs (x, b), matched one to one by
  relU, and matched pairs give the same value since their corners agree mod p D).
    up_tn       U_p (T_n f) = T_n (U_p f)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.TlatUpTn4
import lib.RelSum

namespace LibTlatUpTn5
open DetChain LibRing LibHamSplit LibSL2Z LibSum LibSemi LibLegSum LibRelSum LibGamma0 LibHeckeLattice LibHeckeSum
  LibHeckeBox LibTlatUp LibTlatUpTn LibTlatUpTn2 LibTlatUpTn3 LibTlatUpTn4 LibCRTList

section
variable {V : Type} (K : CRing V)

/-- **U_p T_n = T_n U_p** for (n + 1, p) coprime. -/
theorem up_tn (q n : Nat) (hc : cop (n + 1) (q + 2)) (M : Int) (f : V × V → V)
    (hf : ∀ γ, G0 Z M γ → ∀ ω, f (actC K γ ω) = f ω) (ω : V × V) :
    Up K q (Tlat K n f) ω = Tlat K n (Up K q f) ω := by
  rw [up_tlat_pairs, tlat_up_pairs]
  refine rel_sum' (toSemi K) (relU q n) _ _ _ _ (fun t => ?_) (fun s => ?_) (fun t s hr => ?_)
  · obtain ⟨⟨A, B, D⟩, b⟩ := t
    cases hv : validB n (A, B, D) with
    | false =>
      show K.mul _ (K.mul (indK (toSemi K) (validB n (A, B, D))) _) = K.mul (indK (toSemi K) (validB n (A, B, D))) _
      rw [hv, show indK (toSemi K) false = K.zero from rfl]; lib_ring
    | true =>
      obtain ⟨B0, b0, hB0, hb0, hR⟩ := partner_R q n A B D b hv
      have hb := in_box (valid_mk (x := (A, B0, D)) (valid_spec hv).1 hB0)
      rw [onehot_pairs (toSemi K) (n + 2) (q + 2) A B0 D b0 hb.1 hb.2.1 hb.2.2 hb0 _ (fun y b' hb' => hR y b' hb')]
      show K.mul K.one _ = _; lib_ring
  · obtain ⟨⟨A, B', D⟩, b'⟩ := s
    cases hv : validB n (A, B', D) with
    | false =>
      show K.mul _ (K.mul (indK (toSemi K) (validB n (A, B', D))) _) = K.mul (indK (toSemi K) (validB n (A, B', D))) _
      rw [hv, show indK (toSemi K) false = K.zero from rfl]; lib_ring
    | true =>
      obtain ⟨B1, b1, hB1, hb1, hL⟩ := partner_L q n A B' D b' hc hv
      have hb := in_box (valid_mk (x := (A, B1, D)) (valid_spec hv).1 hB1)
      rw [onehot_pairs (toSemi K) (n + 2) (q + 2) A B1 D b1 hb.1 hb.2.1 hb.2.2 hb1 (fun t => relU q n t ((A, B', D), b'))
        (fun x b hb' => hL x b hb')]
      show K.mul K.one _ = _; lib_ring
  · obtain ⟨⟨A, B, D⟩, b⟩ := t
    obtain ⟨⟨A', B', D'⟩, b'⟩ := s
    have hvt := and_l hr
    have hvs := and_l (and_r hr)
    have hA : A = A' := Nat.eq_of_beq_eq_true (and_l (and_r (and_r hr)))
    have hDD : D = D' := Nat.eq_of_beq_eq_true (and_l (and_r (and_r (and_r hr))))
    have hdv := LibIntDvdB.idvB_sound _ _ (and_r (and_r (and_r (and_r hr))))
    subst hA; subst hDD
    show K.mul (indK (toSemi K) (validB n (A, B, D))) (f (actC K (T3 A (betaL (q + 2) ((A, B, D), b)) ((q + 2) * D)) ω))
      = K.mul (indK (toSemi K) (validB n (A, B', D))) (f (actC K (T3 A (betaR ((A, B', D), b')) ((q + 2) * D)) ω))
    rw [hvt, hvs, tri_same K M f hf A ((q + 2) * D) _ _ hdv ω]
end

end LibTlatUpTn5

#print axioms LibTlatUpTn5.up_tn

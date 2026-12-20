/-
  lang/PDCutTwo — SC_MAP step S4d (Poincaré duality by Mayer–Vietoris induction): a local functional on the
  coboundary of one degree part. Let X be a complex whose words all have at most m + 1 letters and fewer than
  j + 2 + r letters, and F a linear functional local to X (lang/PDRel, lang/PDLoc). By lang/PDCobCut the coboundary
  ψ = cob m (cut j θ) vanishes on the words of X of any length other than j and j + 1, so every degree part of ψ
  other than those two is the zero cochain on X and F kills it (F_cut_off); the degree splitting of lang/PDDeg then
  collapses to two terms (fsum_low, fsum_high):
      F (cob m (cut j θ)) = F (cut j ψ) + F (cut (j + 1) ψ)                                     (cob_cut_two).
  The second term is F applied to the honest coboundary one degree up, the first the gap term in degree j.
    F_cut_off, fsum_low, fsum_high, cob_cut_two
  Lean 4 core plus lang/PDCobCut; proofs by hand (lib_ring), no axioms.
-/
import lang.PDCobCut
import lib.RingTac

namespace PDCutTwo

open DetChain LibRing SimpCob PDLoc PDRel PDDeg

section
variable {R : Type} (K : CRing R)

/-- **the degree parts of cob m (cut j θ) away from j and j + 1 are killed by a local functional.** -/
theorem F_cut_off (X : List Nat → Bool) (F : (List Nat → R) → R) (hF : Lin K F) (hX : Loc X F)
    (m j : Nat) (θ : List Nat → R) (hlen : ∀ σ, X σ = true → Exists fun k : Nat => σ.length + k = m + 1)
    (k : Nat) (h0 : k ≠ j) (h1 : k ≠ j + 1) : F (cut K k (cob K m (cut K j θ))) = K.zero :=
  (hX _ (fun _ => K.zero) (fun σ hσ => by
    show cut K k (cob K m (cut K j θ)) σ = K.zero
    cases Nat.decEq σ.length k with
    | isTrue e =>
      rw [cut_eq K k _ σ e]
      obtain ⟨k', hk'⟩ := hlen σ hσ
      exact PDCobCut.cob_cut_off K m j θ σ k' hk' (fun e' => h0 (e.symm.trans e')) (fun e' => h1 (e.symm.trans e'))
    | isFalse ne => exact cut_ne K k _ σ ne)).trans (F_zero K X F hF hX)

theorem fsum_low (F : (List Nat → R) → R) (ψ : List Nat → R) (j : Nat)
    (hz : ∀ k, k ≠ j → k ≠ j + 1 → F (cut K k ψ) = K.zero) : ∀ N, N ≤ j → Fsum K F ψ N = K.zero
  | 0, _ => rfl
  | N + 1, h => by
    show K.add (Fsum K F ψ N) (F (cut K N ψ)) = K.zero
    rw [fsum_low F ψ j hz N (Nat.le_of_succ_le h), hz N (Nat.ne_of_lt h) (Nat.ne_of_lt (Nat.lt_succ_of_lt h))]
    exact K.zero_add K.zero

theorem fsum_high (F : (List Nat → R) → R) (ψ : List Nat → R) (j : Nat)
    (hz : ∀ k, k ≠ j → k ≠ j + 1 → F (cut K k ψ) = K.zero) :
    ∀ r, Fsum K F ψ (j + 1 + 1 + r) = K.add (F (cut K j ψ)) (F (cut K (j + 1) ψ))
  | 0 => by
    show K.add (K.add (Fsum K F ψ j) (F (cut K j ψ))) (F (cut K (j + 1) ψ)) = _
    rw [fsum_low K F ψ j hz j (Nat.le_refl j)]
    lib_ring
  | r + 1 => by
    show K.add (Fsum K F ψ (j + 1 + 1 + r)) (F (cut K (j + 1 + 1 + r) ψ)) = _
    rw [fsum_high F ψ j hz r,
      hz (j + 1 + 1 + r)
        (Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.lt_succ_of_lt (Nat.lt_succ_self j)) (Nat.le_add_right (j + 1 + 1) r)))
        (Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.lt_succ_self (j + 1)) (Nat.le_add_right (j + 1 + 1) r)))]
    lib_ring

/-- **a local functional on the coboundary of the degree-j part sees only degrees j and j + 1.** -/
theorem cob_cut_two (X : List Nat → Bool) (F : (List Nat → R) → R) (hF : Lin K F) (hX : Loc X F)
    (m j : Nat) (θ : List Nat → R) (hlen : ∀ σ, X σ = true → Exists fun k : Nat => σ.length + k = m + 1)
    (r : Nat) (hN : ∀ σ, X σ = true → σ.length < j + 1 + 1 + r) :
    F (cob K m (cut K j θ)) = K.add (F (cut K j (cob K m (cut K j θ)))) (F (cut K (j + 1) (cob K m (cut K j θ)))) :=
  (deg_split K X (j + 1 + 1 + r) hN F hF hX _).trans
    (fsum_high K F _ j (fun k h0 h1 => F_cut_off K X F hF hX m j θ hlen k h0 h1) r)

end

end PDCutTwo

#print axioms PDCutTwo.F_cut_off
#print axioms PDCutTwo.fsum_low
#print axioms PDCutTwo.fsum_high
#print axioms PDCutTwo.cob_cut_two

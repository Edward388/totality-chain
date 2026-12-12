/-
  ns/WindowChainUpto.lean — T37 (goal G795b-i, piece a): WindowChain.window_chain with the step hypothesis only on
  the first K′ windows, over an ordered ring:
    window_chain_upto   d_{k+1} ≤ c·d_k + s for k < K′  ⇒  d_j ≤ c^j d_0 + s·Σ_{i<j} c^i for j ≤ K′,
    lin_upto            E_{k+1} ≤ E_k + D for k < K′  ⇒  E_j ≤ E_0 + j·D for j ≤ K′,
  so on K′ windows the window-start H² energies are bounded by E_0 + K′·D without an extra hypothesis.

    scale_chain_upto    WindowShift.scale_chain on the first K′ windows.

  Lean 4 core plus ns/WindowChain, ns/WindowShift.
-/
import ns.WindowChain
import ns.WindowShift

namespace WindowChainUpto
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge EnstGronwall

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K)

/-- **d_j ≤ c^j d_0 + s Σ_{i<j} c^i for j ≤ K′** -/
theorem window_chain_upto (c s : R) (d : Nat → R) (hc : O.nn c) (K' : Nat)
    (hstep : ∀ k, k < K' → Le K O.toCone (d (k + 1)) (K.add (K.mul c (d k)) s)) :
    ∀ j : Nat, j ≤ K' →
      Le K O.toCone (d j) (K.add (K.mul (pwr K c j) (d 0)) (K.mul s (sumN K (pwr K c) j)))
  | 0, _ => ⟨K.zero, O.nn_zero, by show K.add (d 0) K.zero = K.add (K.mul K.one (d 0)) (K.mul s K.zero); lib_ring⟩
  | k + 1, hk => by
    have ih := window_chain_upto c s d hc K' hstep k (Nat.le_of_succ_le hk)
    have m := le_mul_nn K O.toCone c _ _ hc ih
    have t := le_trans' K O.toCone _ _ _ (hstep k hk) (le_add' K O.toCone _ _ _ _ m (le_refl' K O.toCone s))
    refine le_trans' K O.toCone _ _ _ t ⟨K.zero, O.nn_zero, ?_⟩
    show K.add (K.add (K.mul c (K.add (K.mul (pwr K c k) (d 0)) (K.mul s (sumN K (pwr K c) k)))) s) K.zero
      = K.add (K.mul (K.mul c (pwr K c k)) (d 0)) (K.mul s (sumN K (pwr K c) (k + 1)))
    rw [← WindowChain.geom_shift K c k]; lib_ring

/-- **E_j ≤ E_0 + j·D for j ≤ K′** -/
theorem lin_upto (E : Nat → R) (D : R) (K' : Nat) (hstep : ∀ k, k < K' → Le K O.toCone (E (k + 1)) (K.add (E k) D)) :
    ∀ j : Nat, j ≤ K' → Le K O.toCone (E j) (K.add (E 0) (K.mul (castN K j) D))
  | 0, _ => ⟨K.zero, O.nn_zero, by show K.add (E 0) K.zero = K.add (E 0) (K.mul K.zero D); lib_ring⟩
  | k + 1, hk => by
    have ih := lin_upto E D K' hstep k (Nat.le_of_succ_le hk)
    have t := le_trans' K O.toCone _ _ _ (hstep k hk) (le_add' K O.toCone _ _ _ _ ih (le_refl' K O.toCone D))
    refine le_trans' K O.toCone _ _ _ t ⟨K.zero, O.nn_zero, ?_⟩
    show K.add (K.add (K.add (E 0) (K.mul (castN K k) D)) D) K.zero = K.add (E 0) (K.mul (K.add K.one (castN K k)) D)
    lib_ring

/-- **scale_chain on the first K′ windows** -/
theorem scale_chain_upto (ν iν P s0 : R) (n : Nat) (d : Nat → R) (hνi : K.mul ν iν = K.one) (hiν : O.nn iν)
    (hP : O.nn P) (K' : Nat)
    (hwin : ∀ k, k < K' → Le K O.toCone (K.mul (pwr K ν n) (d (k + 1))) (K.mul P (K.add (d k) s0))) :
    ∀ j : Nat, j ≤ K' → Le K O.toCone (d j)
      (K.add (K.mul (pwr K (K.mul P (pwr K iν n)) j) (d 0))
        (K.mul (K.mul (K.mul P (pwr K iν n)) s0) (sumN K (pwr K (K.mul P (pwr K iν n))) j))) :=
  window_chain_upto K O (K.mul P (pwr K iν n)) (K.mul (K.mul P (pwr K iν n)) s0) d
    (O.nn_mul _ _ hP (pwr_nn K O iν hiν n)) K'
    (fun k hk => WindowShift.scale_step K O ν iν P s0 (d (k + 1)) (d k) n hνi hiν (hwin k hk))

end Gen

end WindowChainUpto

#print axioms WindowChainUpto.window_chain_upto
#print axioms WindowChainUpto.lin_upto
#print axioms WindowChainUpto.scale_chain_upto

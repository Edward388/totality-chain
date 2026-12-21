/-
  lib/acc/AccFqLayer.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3, short seeds): the bad short seeds of
  one layer. All gates of a layer share its seed tuple τ (vectors vecsT N τ); the layer is bad when some gate is bad
  (anyI of the gate indicators gbadL, AccTopMajC). With every fan-in at most W ≤ N and Fw chosen with
  W · |els| + |els| · p^e ≤ Fw + |els|, the number of bad seed tuples is at most |gs| · Fw^t (layer_short_bad).
    anyI_cons_le              anyI (B :: Bs) s ≤ B s + anyI Bs s
    le_of_add_le_r, pow_le    cancellation and monotone powers
    layer_short_bad           Σ_τ anyI (gbadL k vals gs) (vecsT N τ) ≤ |gs| · Fw^t
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccFqGate

namespace LibAccFqLayer
open DetChain LibRing LibPoly LibDist LibAccSmallBias LibAccFqRounds LibAccFqOr LibAccFqGate LibAccUnion
  LibAccGatePolL LibAccLayerC LibAccTopMajC LibAccUnionL

variable {R : Type} [DecidableEq R] (K : CRing R) (k : Nat)

theorem anyI_cons_le {α : Type} (B : α → Nat) (Bs : List (α → Nat)) (s : α) : anyI (B :: Bs) s ≤ B s + anyI Bs s := by
  show (match B s with | 0 => anyI Bs s | _ + 1 => 1) ≤ B s + anyI Bs s
  cases B s with
  | zero => exact Nat.le_add_left _ _
  | succ n => exact Nat.le_trans (Nat.succ_le_succ (Nat.zero_le n)) (Nat.le_add_right _ _)

theorem le_of_add_le_r {a b c : Nat} (h : a + c ≤ b + c) : a ≤ b := by
  cases Nat.lt_or_ge b a with
  | inl hl => exact absurd (Nat.lt_of_lt_of_le (Nat.add_lt_add_right hl c) h) (Nat.lt_irrefl _)
  | inr hr => exact hr

theorem pow_le {a b : Nat} (h : a ≤ b) : ∀ t, a ^ t ≤ b ^ t
  | 0 => Nat.le_refl 1
  | t + 1 => Nat.mul_le_mul (pow_le h t) h

section
variable (hp : LibZp.Prime1 k) (hc : castN K (k + 1) = K.zero) (hK : NoZD K) (h10 : K.one ≠ K.zero)

include hp hc hK h10 in
/-- **Bad short seeds of one layer.** -/
theorem layer_short_bad (k' : Nat) (hk : k = k' + 1) (e : Nat) (hF : ∀ a : R, pw K a ((k + 1) ^ (e + 1)) = a)
    (vals : List Bool) (W N Fw : Nat) (hWN : W ≤ N) (els : List R) (hd : Dist els) (t : Nat)
    (hFw : W * els.length + els.length * (k + 1) ^ e ≤ Fw + els.length) :
    ∀ gs : List LG, (∀ g, g ∈ gs → g.2.length ≤ W) →
      sumS (fun τ => anyI (gbadL k vals gs) (vecsT K k (e + 1) N τ)) (tupL (prodL els els) t) ≤ gs.length * Fw ^ t
  | [], _ => by
    show sumS (fun _ => 0) _ ≤ 0 * _
    rw [sumS_zero']; exact Nat.zero_le _
  | g :: gs, hg => by
    have ih := layer_short_bad k' hk e hF vals W N Fw hWN els hd t hFw gs (fun g' h' => hg g' (List.Mem.tail _ h'))
    have hgW := hg g (List.Mem.head _)
    match Nat.le.dest (Nat.le_trans hgW hWN) with
    | ⟨m, hm⟩ =>
      match gate_short_bad K k hp hc hK h10 k' hk e hF g vals m N hm els hd t with
      | ⟨F, h1, h2⟩ =>
        have hF' : F ≤ Fw := le_of_add_le_r (Nat.le_trans h2 (Nat.le_trans
          (Nat.add_le_add_right (Nat.mul_le_mul_right _ hgW) _) hFw))
        have h3 : sumS (fun τ => anyI (gbadL k vals (g :: gs)) (vecsT K k (e + 1) N τ)) (tupL (prodL els els) t) ≤
            sumS (fun τ => gateBad k g vals (vecsT K k (e + 1) N τ)) (tupL (prodL els els) t) +
            sumS (fun τ => anyI (gbadL k vals gs) (vecsT K k (e + 1) N τ)) (tupL (prodL els els) t) :=
          sumS_le_add _ _ _ (fun τ => anyI_cons_le _ _ _) _
        refine Nat.le_trans h3 ?_
        have h4 := Nat.add_le_add (Nat.le_trans h1 (pow_le hF' t)) ih
        refine Nat.le_trans h4 (Nat.le_of_eq ?_)
        show Fw ^ t + gs.length * Fw ^ t = (gs.length + 1) * Fw ^ t
        generalize Fw ^ t = u; lib_nat

end

end LibAccFqLayer

#print axioms LibAccFqLayer.anyI_cons_le
#print axioms LibAccFqLayer.le_of_add_le_r
#print axioms LibAccFqLayer.pow_le
#print axioms LibAccFqLayer.layer_short_bad

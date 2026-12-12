/-
  ns/ShellWeight — G859c2-s6g-sum: the shell form of the band comparison A ≤ N₂·Z (ns/QBand). If the weight w on dyadic
  shell j is at most c j (for |k|² weights, c j = 4^{j+1}), then
      Σ_{i<2^J} w i·g i ≤ w 0·g 0 + Σ_{j<J} c j·(Σ_{i<2^j} g (2^j + i))        (g ≥ 0),
  so the H² sum is bounded shell by shell by the enstrophy shell sums, over any cone.
    weight_le   (∀ i < M, w i ≤ c), g ≥ 0  ⇒  Σ_{i<M} w i·g i ≤ c·Σ_{i<M} g i
    band_weight the shell bound above
  Lean 4 core plus ns/ShellBudget.
-/
import ns.ShellBudget

namespace ShellWeight
open DetChain NSChain LibRing ShellSplit DyadicLarge

variable {R : Type} (K : CRing R)

theorem weight_le (P : Cone K) (w g : Nat → R) (c : R) (hg : ∀ i, P.nn (g i)) :
    ∀ M, (∀ i, i < M → Le K P (w i) c) →
      Le K P (sumN K (fun i => K.mul (w i) (g i)) M) (K.mul c (sumN K g M))
  | 0, _ => ⟨K.zero, P.nn_zero, by
      show K.add K.zero K.zero = K.mul c K.zero
      lib_ring⟩
  | M + 1, hw => by
    have ih := weight_le P w g c hg M (fun i hi => hw i (Nat.lt_succ_of_lt hi))
    have m := le_mul_nn K P (g M) _ _ (hg M) (hw M (Nat.lt_succ_self M))
    have e1 : K.mul (g M) (w M) = K.mul (w M) (g M) := by
      generalize g M = a
      generalize w M = b
      lib_ring
    rw [e1] at m
    have s := le_add' K P _ _ _ _ ih m
    show Le K P (K.add (sumN K (fun i => K.mul (w i) (g i)) M) (K.mul (w M) (g M)))
      (K.mul c (K.add (sumN K g M) (g M)))
    have e2 : K.add (K.mul c (sumN K g M)) (K.mul (g M) c) = K.mul c (K.add (sumN K g M) (g M)) := by
      generalize sumN K g M = a
      generalize g M = b
      lib_ring
    rw [e2] at s
    exact s

theorem band_weight (P : Cone K) (w g : Nat → R) (c : Nat → R) (hg : ∀ i, P.nn (g i))
    (hw : ∀ j i, i < 2 ^ j → Le K P (w (2 ^ j + i)) (c j)) (J : Nat) :
    Le K P (sumN K (fun i => K.mul (w i) (g i)) (2 ^ J))
      (K.add (K.mul (w 0) (g 0)) (sumN K (fun j => K.mul (c j) (sumN K (fun i => g (2 ^ j + i)) (2 ^ j))) J)) :=
  ShellBudget.band_le K P (fun i => K.mul (w i) (g i)) _ _ (le_refl' K P _)
    (fun j => weight_le K P (fun i => w (2 ^ j + i)) (fun i => g (2 ^ j + i)) (c j) (fun _ => hg _) (2 ^ j) (hw j)) J

end ShellWeight

#print axioms ShellWeight.weight_le
#print axioms ShellWeight.band_weight

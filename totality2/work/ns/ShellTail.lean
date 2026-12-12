/-
  ns/ShellTail — G859c2-s6g-sum: the high-frequency tail is controlled by the H² sum. If the weight is at least c on the
  modes T, …, T + M − 1 (for |k|² weights beyond the cutoff 2^J, c = 4^J) and every term is nonnegative, then
      c·Σ_{i<M} g (T + i) ≤ Σ_{i<T+M} w i·g i,
  i.e. the enstrophy beyond a cutoff is at most A/4^J, uniformly in the larger cutoff. Over any cone.
    weight_ge   (∀ i < M, c ≤ w i), g ≥ 0  ⇒  c·Σ_{i<M} g i ≤ Σ_{i<M} w i·g i
    tail_le     the tail bound above
  Lean 4 core plus ns/ShellWeight, ns/ShellBound.
-/
import ns.ShellWeight
import ns.ShellBound

namespace ShellTail
open DetChain NSChain LibRing ShellSplit DyadicLarge

variable {R : Type} (K : CRing R)

theorem weight_ge (P : Cone K) (w g : Nat → R) (c : R) (hg : ∀ i, P.nn (g i)) :
    ∀ M, (∀ i, i < M → Le K P c (w i)) →
      Le K P (K.mul c (sumN K g M)) (sumN K (fun i => K.mul (w i) (g i)) M)
  | 0, _ => ⟨K.zero, P.nn_zero, by
      show K.add (K.mul c K.zero) K.zero = K.zero
      lib_ring⟩
  | M + 1, hw => by
    have ih := weight_ge P w g c hg M (fun i hi => hw i (Nat.lt_succ_of_lt hi))
    have m := le_mul_nn K P (g M) _ _ (hg M) (hw M (Nat.lt_succ_self M))
    have e1 : K.mul (g M) (w M) = K.mul (w M) (g M) := by
      generalize g M = a
      generalize w M = b
      lib_ring
    rw [e1] at m
    have s := le_add' K P _ _ _ _ ih m
    show Le K P (K.mul c (K.add (sumN K g M) (g M)))
      (K.add (sumN K (fun i => K.mul (w i) (g i)) M) (K.mul (w M) (g M)))
    have e2 : K.add (K.mul c (sumN K g M)) (K.mul (g M) c) = K.mul c (K.add (sumN K g M) (g M)) := by
      generalize sumN K g M = a
      generalize g M = b
      lib_ring
    rw [e2] at s
    exact s

theorem tail_le (P : Cone K) (w g : Nat → R) (c : R) (hg : ∀ i, P.nn (g i))
    (hwg : ∀ i, P.nn (K.mul (w i) (g i))) (T M : Nat) (hw : ∀ i, i < M → Le K P c (w (T + i))) :
    Le K P (K.mul c (sumN K (fun i => g (T + i)) M)) (sumN K (fun i => K.mul (w i) (g i)) (T + M)) := by
  have a := weight_ge K P (fun i => w (T + i)) (fun i => g (T + i)) c (fun _ => hg _) M hw
  rw [sum_split K (fun i => K.mul (w i) (g i)) T M]
  match a with
  | ⟨d, hd, e⟩ =>
    exact ⟨K.add d (sumN K (fun i => K.mul (w i) (g i)) T), P.nn_add _ _ hd (sumN_nn K P _ hwg T), by
      rw [← e]
      generalize K.mul c (sumN K (fun i => g (T + i)) M) = x
      generalize sumN K (fun i => K.mul (w i) (g i)) T = y
      lib_ring⟩

end ShellTail

#print axioms ShellTail.weight_ge
#print axioms ShellTail.tail_le

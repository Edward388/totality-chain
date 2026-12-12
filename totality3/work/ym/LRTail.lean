/-
  ym/LRTail — T45, G44-L1 (classical piece): the likelihood-ratio order passes to tail sums. If a_j b_i ≤ b_j a_i for all
  i ≤ j (b/a nondecreasing), then with T_f(N) = Σ_{t<k} f(N+t):
    T_a(N+1)·b_N ≤ T_b(N+1)·a_N   and   T_a(N+1)·T_b(N) ≤ T_b(N+1)·T_a(N)
  (the tails are again LR-ordered). Lean 4 core only, no axioms.
-/
import ym.TripleE

namespace LRTail

open YMChain QBinom

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

def T (f : Nat → R) (N k : Nat) : R := sumN K (fun t => f (N + t)) k

theorem tail_vs_head (a b : Nat → R) (h : ∀ i j, i ≤ j → O.le (K.mul (a j) (b i)) (K.mul (b j) (a i))) (N : Nat) :
    ∀ k, O.le (K.mul (T K a (N + 1) k) (b N)) (K.mul (T K b (N + 1) k) (a N))
  | 0 => by show O.le (K.mul K.zero _) (K.mul K.zero _); rw [K.mul_comm K.zero, DetChain.mul_zero, K.mul_comm K.zero, DetChain.mul_zero]; exact O.le_refl _
  | k + 1 => by
    show O.le (K.mul (K.add (T K a (N + 1) k) (a (N + 1 + k))) (b N)) (K.mul (K.add (T K b (N + 1) k) (b (N + 1 + k))) (a N))
    have ih := tail_vs_head a b h N k
    have hk := h N (N + 1 + k) (Nat.le_trans (Nat.le_succ N) (Nat.le_add_right _ _))
    have := O.add_le_add _ _ _ _ ih hk
    refine O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_) (O.le_trans _ _ _ this (TripleE.le_of_eq' K O _ _ ?_))
    · lib_ring
    · lib_ring

/-- **tails are LR-ordered** -/
theorem tails_LR (a b : Nat → R) (h : ∀ i j, i ≤ j → O.le (K.mul (a j) (b i)) (K.mul (b j) (a i))) (N k : Nat) :
    O.le (K.mul (T K a (N + 1) k) (T K b N (k + 1))) (K.mul (T K b (N + 1) k) (T K a N (k + 1))) := by
  have sh : ∀ f : Nat → R, T K f N (k + 1) = K.add (f N) (T K f (N + 1) k) := fun f => by
    unfold T; rw [sumN_shift, Nat.add_zero]
    congr 1; exact sumN_ext K _ _ (fun t => by rw [show N + (t + 1) = N + 1 + t by lib_nat]) k
  rw [sh a, sh b]
  have tv := tail_vs_head K O a b h N k
  have := O.add_le_add _ _ _ _ tv (O.le_refl (K.mul (T K a (N + 1) k) (T K b (N + 1) k)))
  refine O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_) (O.le_trans _ _ _ this (TripleE.le_of_eq' K O _ _ ?_))
  · lib_ring
  · lib_ring

end LRTail

#print axioms LRTail.tail_vs_head
#print axioms LRTail.tails_LR

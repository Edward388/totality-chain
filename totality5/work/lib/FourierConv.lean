/-
  lib/FourierConv.lean — T46 shared library, cycle 374 (G49): finite Fourier convolution theorem.

  Any commutative ring, w^N = 1 (writing w = ζ^j gives f̂(j)), g of period N:
    shift_inv    h(m + N) = h(m) ⇒ Σ_{m<N} h(m + s) = Σ_{m<N} h(m)
    conv         (f ∗ g)(m) = Σ_{k<N} f(k) g(m + (N − k))      (cyclic convolution, only one subtraction N − k)
    conv_thm     Σ_{m<N} (f ∗ g)(m) w^m = (Σ_k f(k) w^k)(Σ_l g(l) w^l)
  (only periodicity and shift invariance, no mod operation.)
  Lean 4 core only, no axioms.
-/
import lib.Parseval

namespace LibFourierConv
open DetChain LibRing LibSum LibSemi LibLegSum

variable {R : Type} (K : CRing R)

/-- **Shift invariance for functions of period N.** -/
theorem shift_inv (N : Nat) (h : Nat → R) (hp : ∀ m, h (m + N) = h m) :
    ∀ s, sum (toSemi K) (fun m => h (m + s)) (rng N) = sum (toSemi K) h (rng N)
  | 0 => rfl
  | s + 1 => by
    rw [← shift_inv N h hp s]
    cases N with
    | zero => rfl
    | succ N' =>
      rw [sum_ext (toSemi K) (fun m => h (m + (s + 1))) (fun m => h ((m + 1) + s)) (fun m => by
        rw [show m + (s + 1) = (m + 1) + s by lib_nat])]
      rw [LibDetRankOne.sum_snoc K (fun m => h ((m + 1) + s)) N', LibDetKernel.sum_split0 K N' (fun m => h (m + s))]
      rw [show h ((N' + 1) + s) = h (0 + s) by
        rw [show (N' + 1) + s = s + (N' + 1) by lib_nat, hp, show 0 + s = s by lib_nat]]
      generalize sum (toSemi K) (fun k => h (k + 1 + s)) (rng N') = S
      lib_ring

def conv (N : Nat) (f g : Nat → R) (m : Nat) : R :=
  sum (toSemi K) (fun k => K.mul (f k) (g (m + (N - k)))) (rng N)

/-- **Convolution theorem: (f ∗ g)^ = f̂ ĝ.** -/
theorem conv_thm (N : Nat) (w : R) (hw : pw K w N = K.one) (f g : Nat → R) (hg : ∀ m, g (m + N) = g m) :
    sum (toSemi K) (fun m => K.mul (conv K N f g m) (pw K w m)) (rng N)
      = K.mul (sum (toSemi K) (fun k => K.mul (f k) (pw K w k)) (rng N))
          (sum (toSemi K) (fun l => K.mul (g l) (pw K w l)) (rng N)) := by
  generalize hG : sum (toSemi K) (fun l => K.mul (g l) (pw K w l)) (rng N) = G
  -- inner sum
  have inner : ∀ k, k < N →
      sum (toSemi K) (fun m => K.mul (g (m + (N - k))) (pw K w m)) (rng N) = K.mul G (pw K w k) := by
    intro k hk
    generalize hT : sum (toSemi K) (fun m => K.mul (g (m + (N - k))) (pw K w m)) (rng N) = T
    have h1 : G = K.mul T (pw K w (N - k)) := by
      rw [← hG, ← hT, ← shift_inv K N (fun l => K.mul (g l) (pw K w l)) (fun m => by
        show K.mul (g (m + N)) (pw K w (m + N)) = _
        rw [hg, LibFinFourier.pw_add_r K w m N, hw]; lib_ring) (N - k)]
      refine Eq.trans ?_ (sum_mul (toSemi K) (pw K w (N - k)) _ (rng N)).symm
      exact sum_ext (toSemi K) _ _ (fun m => by
        show K.mul (g (m + (N - k))) (pw K w (m + (N - k))) = K.mul (K.mul (g (m + (N - k))) (pw K w m)) (pw K w (N - k))
        rw [LibFinFourier.pw_add_r K w m (N - k)]; lib_ring) _
    rw [h1]
    have h2 : K.mul (pw K w (N - k)) (pw K w k) = K.one := by
      rw [← LibFinFourier.pw_add_r K w (N - k) k, LibNatSub.sub_add (Nat.le_of_lt hk), hw]
    show T = K.mul (K.mul T (pw K w (N - k))) (pw K w k)
    rw [show K.mul (K.mul T (pw K w (N - k))) (pw K w k) = K.mul T (K.mul (pw K w (N - k)) (pw K w k)) by lib_ring, h2]
    lib_ring
  unfold conv
  rw [sum_ext (toSemi K) _ (fun m => sum (toSemi K) (fun k => K.mul (f k) (K.mul (g (m + (N - k))) (pw K w m))) (rng N))
    (fun m => by
      refine Eq.trans (sum_mul (toSemi K) (pw K w m) _ (rng N)) ?_
      exact sum_ext (toSemi K) _ _ (fun k => by
        show K.mul (K.mul (f k) (g (m + (N - k)))) (pw K w m) = _; lib_ring) _)]
  rw [sum_swap (toSemi K)]
  refine Eq.trans ?_ (sum_mul (toSemi K) G _ (rng N)).symm
  apply sum_ext_mem (toSemi K); intro k hk
  refine Eq.trans (mul_sum (toSemi K) (f k) (fun m => K.mul (g (m + (N - k))) (pw K w m)) (rng N)).symm ?_
  show K.mul (f k) (sum (toSemi K) (fun m => K.mul (g (m + (N - k))) (pw K w m)) (rng N)) = K.mul (K.mul (f k) (pw K w k)) G
  rw [inner k (LibBinom.mem_rng hk)]; lib_ring

end LibFourierConv

#print axioms LibFourierConv.shift_inv
#print axioms LibFourierConv.conv_thm

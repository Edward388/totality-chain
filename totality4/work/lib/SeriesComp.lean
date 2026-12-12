/-
  lib/SeriesComp.lean — T46 shared library: the comparison test for series (ordered field).
    seg_close               |a_k| ≤ b_k ⇒ |Σ_{n≤k<n+j} a_k| ≤ Σ_{n≤k<n+j} b_k
    comp_cauchy             |a_k| ≤ b_k and the partial sums of b Cauchy ⇒ the partial sums of a Cauchy
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.SConvPoly

namespace LibSeriesComp
open DetChain LibRing LibCS LibGron LibCauchy LibSConvPoly

variable {R : Type} (K : CRing R) (P : Pos K) (F : LibOF.OF K P)

theorem seg_close (a b : Nat → R) (hb : ∀ k, Close K P (b k) (a k) K.zero) (n : Nat) :
    ∀ j, Close K P (sub K (fsum K b (n + j)) (fsum K b n)) (fsum K a (n + j)) (fsum K a n)
  | 0 => by
    show Close K P (sub K (fsum K b n) (fsum K b n)) (fsum K a n) (fsum K a n)
    rw [show sub K (fsum K b n) (fsum K b n) = K.zero by unfold sub; lib_ring]
    exact close_refl K P P.nn_zero _
  | j + 1 => by
    have c := close_add K P (seg_close a b hb n j) (hb (n + j))
    show Close K P (sub K (K.add (fsum K b (n + j)) (b (n + j))) (fsum K b n))
      (K.add (fsum K a (n + j)) (a (n + j))) (fsum K a n)
    rw [show sub K (K.add (fsum K b (n + j)) (b (n + j))) (fsum K b n)
      = K.add (sub K (fsum K b (n + j)) (fsum K b n)) (b (n + j)) by unfold sub; lib_ring]
    rw [show K.add (fsum K a n) K.zero = fsum K a n by lib_ring] at c
    exact c

include F in
/-- **Comparison test.** -/
theorem comp_cauchy (a b : Nat → R) (hb : ∀ k, Close K P (b k) (a k) K.zero) (hc : Cauchy K P (fsum K b)) :
    Cauchy K P (fsum K a) := fun e he => by
  have hh := half_pos K P F he
  obtain ⟨N, hN⟩ := hc _ hh
  refine ⟨N, fun m n hm hn => ?_⟩
  obtain ⟨i, hi⟩ := Nat.le.dest hm
  obtain ⟨j, hj⟩ := Nat.le.dest hn
  have c1 := close_mono K P (hN (N + i) N (Nat.le_add_right N i) (Nat.le_refl N)).1 (seg_close K P a b hb N i)
  have c2 := close_mono K P (hN (N + j) N (Nat.le_add_right N j) (Nat.le_refl N)).1 (seg_close K P a b hb N j)
  rw [hi] at c1; rw [hj] at c2
  have c := close_tri K P c1 (close_symm K P c2)
  rw [half_add K P F he] at c
  exact c

end LibSeriesComp

#print axioms LibSeriesComp.seg_close
#print axioms LibSeriesComp.comp_cauchy

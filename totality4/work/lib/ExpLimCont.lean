/-
  lib/ExpLimCont.lean — T46 shared library: a pointwise limit of the exponential partial sums is continuous
  (Archimedean ordered field, 1 ≠ 0).
    exp_lim_cont            Σ_{k<n} x^k/k! → g(x) for every x ⇒ g is ε-δ continuous
  (Near x₀ all points satisfy |y| ≤ |x₀| + 1, where the partial sums converge uniformly (ExpUnif); the partial sum
   s_N is continuous (EsCont); the three estimates e/4 + e/4 + e/4 ≤ e.)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ExpUnif
import lib.EsCont
import lib.SeqCont

namespace LibExpLimCont
open DetChain LibRing LibCS LibGron LibCauchy LibMetricTop LibSeqCont LibExpCauchy LibExpUnif LibEsCont

variable {R : Type} (K : CRing R) (P : Pos K) (F : LibOF.OF K P) (h10 : K.one ≠ K.zero)

include h10 in
/-- **The exponential function, where the limits exist, is continuous.** -/
theorem exp_lim_cont (arch : ∀ x, ∃ n, le K P x (castN K n)) (g : R → R)
    (hp : ∀ x, SConv K P (kSp K P) (fun n => es K P F x n) (g x)) : CtsED K P (kSp K P) (kSp K P) g := fun x0 e he => by
  have hh := half_pos K P F he
  have hq := half_pos K P F hh
  have hr := half_pos K P F hq
  obtain ⟨B, hB, bB⟩ := abs_bound K P F x0
  have hM : P.nn (K.add B K.one) := P.nn_add _ _ hB (LibOF.nn_one K P)
  obtain ⟨N, hN⟩ := exp_unif_cauchy K P F h10 arch hM _ hr
  obtain ⟨d0, hd0, hc⟩ := es_ed K P F h10 N x0 _ hq
  have one_pos : PosE K P K.one := ⟨LibOF.nn_one K P, h10⟩
  obtain ⟨d, hd, hdd0, hd1⟩ := min2 K P F hd0 one_pos
  refine ⟨d, hd, fun y hy => ?_⟩
  have hy' : Close K P d x0 y := hy
  -- both points lie in |z| ≤ B + 1
  have bx : Close K P (K.add B K.one) x0 K.zero := close_mono K P (le_add_nn K P B (LibOF.nn_one K P)) bB
  have by' : Close K P (K.add B K.one) y K.zero := by
    have t := close_tri K P (close_symm K P hy') bB
    apply close_mono K P _ t
    show P.nn (sub K (K.add B K.one) (K.add d B))
    have q : sub K (K.add B K.one) (K.add d B) = sub K K.one d := by unfold sub; lib_ring
    rw [q]; exact hd1
  -- the tail estimate |s_N(z) − g(z)| ≤ e/4
  have tail : ∀ z, Close K P (K.add B K.one) z K.zero →
      Close K P (half K P F (half K P F e)) (es K P F z N) (g z) := fun z hz => by
    obtain ⟨M0, hM0⟩ := hp z _ hr
    have c1 := hN z hz N (N + M0) (Nat.le_refl N) (Nat.le_add_right N M0)
    have c2 : Close K P (half K P F (half K P F (half K P F e))) (es K P F z (N + M0)) (g z) :=
      hM0 (N + M0) (Nat.le_add_left M0 N)
    have c := close_tri K P c1 c2
    rw [half_add K P F hq] at c
    exact c
  have mid : Close K P (half K P F (half K P F e)) (es K P F x0 N) (es K P F y N) := hc y (close_mono K P hdd0 hy')
  have c := close_tri K P (close_tri K P (close_symm K P (tail x0 bx)) mid) (tail y by')
  show Close K P e (g x0) (g y)
  apply close_mono K P _ c
  have a1 := half_add K P F he
  have a2 := half_add K P F hh
  show P.nn (sub K e (K.add (K.add (half K P F (half K P F e)) (half K P F (half K P F e))) (half K P F (half K P F e))))
  have q : sub K e (K.add (K.add (half K P F (half K P F e)) (half K P F (half K P F e))) (half K P F (half K P F e)))
      = half K P F (half K P F e) := by
    unfold sub
    lib_lc K [a1, a2] [K.neg K.one, K.neg (K.add K.one K.one)]
  rw [q]; exact hq.1

end LibExpLimCont

#print axioms LibExpLimCont.exp_lim_cont

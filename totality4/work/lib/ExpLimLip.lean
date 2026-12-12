/-
  lib/ExpLimLip.lean — T46 shared library: the exponential limit is 3-Lipschitz on |x| ≤ 1, up to any e > 0
  (ordered field, 1 ≠ 0).
    exp_lim_lip             es x n → g x, es y n → g y, |x|, |y| ≤ 1, |x − y| ≤ d ⇒ |g x − g y| ≤ 3d + e
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ExpLip
import lib.SeqCont

namespace LibExpLimLip
open DetChain LibRing LibCS LibGron LibCauchy LibMetricTop LibSeqCont LibExpCauchy LibExpLip

variable {R : Type} (K : CRing R) (P : Pos K) (F : LibOF.OF K P) (h10 : K.one ≠ K.zero)

include F h10 in
/-- **The exponential limit is 3-Lipschitz on |x| ≤ 1** (approximate form). -/
theorem exp_lim_lip {x y d gx gy : R} (hx : Close K P K.one x K.zero) (hy : Close K P K.one y K.zero)
    (hd : Close K P d x y) (hgx : SConv K P (kSp K P) (fun n => es K P F x n) gx)
    (hgy : SConv K P (kSp K P) (fun n => es K P F y n) gy) :
    ∀ e, PosE K P e → Close K P (K.add (K.mul d (K.add K.one (two K))) e) gx gy := fun e he => by
  have hh := half_pos K P F he
  obtain ⟨N1, h1⟩ := hgx _ hh
  obtain ⟨N2, h2⟩ := hgy _ hh
  have c1 : Close K P (half K P F e) (es K P F x (N1 + N2)) gx := h1 (N1 + N2) (Nat.le_add_right N1 N2)
  have c2 : Close K P (half K P F e) (es K P F y (N1 + N2)) gy := h2 (N1 + N2) (Nat.le_add_left N2 N1)
  have c := close_tri K P (close_tri K P (close_symm K P c1) (es_lip K P F h10 hx hy hd (N1 + N2))) c2
  have a := half_add K P F he
  rw [show K.add (K.add (half K P F e) (K.mul d (K.add K.one (two K)))) (half K P F e)
    = K.add (K.mul d (K.add K.one (two K))) e by lib_lc K [a] [K.one]] at c
  exact c

end LibExpLimLip

#print axioms LibExpLimLip.exp_lim_lip

/-
  lib/UnifLim.lean — T46 shared library: uniform limits of continuous functions (closeness space → ordered field).
    UConv fs g              f_n → g uniformly: for every e > 0, |f_n(x) − g(x)| ≤ e for all large n and all x
    unif_cont               uniform limits of ε-δ continuous functions are ε-δ continuous
    unif_pt                 uniform convergence gives pointwise convergence (SeqCont.SConv in kSp)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.SeqCont

namespace LibUnifLim
open DetChain LibRing LibCS LibGron LibCauchy LibMetricTop LibSeqCont

variable {R : Type} (K : CRing R) (P : Pos K) (F : LibOF.OF K P)
variable {α : Type} (S : ESp K P α)

/-- f_n → g uniformly. -/
def UConv (fs : Nat → α → R) (g : α → R) : Prop :=
  ∀ e, PosE K P e → ∃ N, ∀ n, N ≤ n → ∀ x, Close K P e (fs n x) (g x)

include F in
/-- **Uniform limits of continuous functions are continuous.** -/
theorem unif_cont (fs : Nat → α → R) (g : α → R) (hc : ∀ n, CtsED K P S (kSp K P) (fs n)) (hu : UConv K P fs g) :
    CtsED K P S (kSp K P) g := fun x e he => by
  have hh := half_pos K P F he
  have hq := half_pos K P F hh
  obtain ⟨N, hN⟩ := hu _ hq
  obtain ⟨d, hd, hf⟩ := hc N x _ hh
  refine ⟨d, hd, fun y hy => ?_⟩
  have c1 := close_symm K P (hN N (Nat.le_refl N) x)
  have c2 : Close K P (half K P F e) (fs N x) (fs N y) := hf y hy
  have c3 := hN N (Nat.le_refl N) y
  have c := close_tri K P (close_tri K P c1 c2) c3
  apply close_mono K P _ c
  have a1 := half_add K P F he
  have a2 := half_add K P F hh
  show P.nn (sub K e (K.add (K.add (half K P F (half K P F e)) (half K P F e)) (half K P F (half K P F e))))
  have q : sub K e (K.add (K.add (half K P F (half K P F e)) (half K P F e)) (half K P F (half K P F e))) = K.zero := by
    unfold sub
    lib_lc K [a1, a2] [K.neg K.one, K.neg K.one]
  rw [q]; exact P.nn_zero

/-- Uniform convergence implies pointwise convergence. -/
theorem unif_pt (fs : Nat → α → R) (g : α → R) (hu : UConv K P fs g) (x : α) :
    SConv K P (kSp K P) (fun n => fs n x) (g x) := fun e he => by
  obtain ⟨N, hN⟩ := hu e he
  exact ⟨N, fun n hn => hN n hn x⟩

end LibUnifLim

#print axioms LibUnifLim.unif_cont
#print axioms LibUnifLim.unif_pt

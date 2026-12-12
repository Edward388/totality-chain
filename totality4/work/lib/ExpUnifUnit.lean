/-
  lib/ExpUnifUnit.lean — T46 shared library: on |x| ≤ 1 the exponential partial sums converge uniformly
  (Archimedean ordered field, 1 ≠ 0).
    Unit                    the subtype {x // |x| ≤ 1}
    exp_unif_unit           es x n → g x for every x ∈ Unit ⇒ es · n ⇉ g on Unit (UnifLim.UConv)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.UConvSeries
import lib.ExpMulLim

namespace LibExpUnifUnit
open DetChain LibRing LibCS LibGron LibCauchy LibIVTRoot LibMetricTop LibSeqCont LibUnifLim LibExpCauchy LibExpBound
  LibMTest LibUConvSeries LibExpMulLim

variable {R : Type} (K : CRing R) (P : Pos K) (F : LibOF.OF K P) (h10 : K.one ≠ K.zero)

def Unit : Type := {x : R // Close K P K.one x K.zero}

theorem psum_es (x : R) : ∀ n, psum K (fun k (y : R) => et K P F y k) x n = es K P F x n
  | 0 => rfl
  | n + 1 => by
    show K.add (psum K (fun k (y : R) => et K P F y k) x n) (et K P F x n) = K.add (es K P F x n) (et K P F x n)
    rw [psum_es x n]

include h10 in
/-- **Uniform convergence of the exponential partial sums on |x| ≤ 1.** -/
theorem exp_unif_unit (arch : ∀ x, ∃ n, le K P x (castN K n)) (g : Unit K P → R)
    (hp : ∀ x : Unit K P, SConv K P (kSp K P) (fun n => es K P F x.1 n) (g x)) :
    UConv K P (fun n (x : Unit K P) => es K P F x.1 n) g := by
  have u := uconv_series K P F arch (fun k (x : Unit K P) => et K P F x.1 k) (two K) (hv K P F)
    (LibGeomCauchy.nn_two K P) (hv_nn K P F h10) (hv_two K P F h10)
    (fun x k => close_mono K P (cb_le_two K P F h10 k) (et_x_bound K P F h10 x.2 k)) g
    (fun x e he => by
      obtain ⟨N, hN⟩ := hp x e he
      exact ⟨N, fun n hn => by
        show Close K P e (psum K (fun k (y : R) => et K P F y k) x.1 n) (g x)
        rw [psum_es K P F x.1 n]; exact hN n hn⟩)
  intro e he
  obtain ⟨N, hN⟩ := u e he
  exact ⟨N, fun n hn x => by
    have t : Close K P e (psum K (fun k (x : Unit K P) => et K P F x.1 k) x n) (g x) := hN n hn x
    show Close K P e (es K P F x.1 n) (g x)
    have q : psum K (fun k (x : Unit K P) => et K P F x.1 k) x n = es K P F x.1 n := psum_es K P F x.1 n
    rw [q] at t; exact t⟩

end LibExpUnifUnit

#print axioms LibExpUnifUnit.psum_es
#print axioms LibExpUnifUnit.exp_unif_unit

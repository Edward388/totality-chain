/-
  ns/H3Step.lean — T37 cycle 1331 (goal G794a): the H³ enstrophy step of the implicit-viscosity Galerkin scheme as a
  standalone lemma, over an ordered field. With B̃ = Σw(w·w)|a|², B₄ = Σ(w·w)(w·w)|a|², Q₃ = νB̃ + hν²B₄,
  c₃ = 8(9·135 + 135), and any force with Σw²|N|² ≤ Σw²|Nl|²:
    h3_step   Q₃(s + 1) ≤ νB̃_s + h·(c₃ι²)·B₄_s·B̃_s
  (the step inside EnstH3.h3_global, exposed for EnstDiss at the H⁴ stage).

  Lean 4 core plus ns/EnstH3.
-/
import ns.EnstH3

namespace H3Step
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge FourierGalerkin GalerkinForce ForceBound ForceSob
  ModeCount CubeCount ForceUniform NormCompare EnstGalerkin ForceTwoScale ForceSobW CastZAdd WeightH2 LatticeSum
  LatticeBound LatticeStep ForceH3 Tri4 EnstStep EnstStepV EnstGlobal EnstH2 EnstH3

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}
variable (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one) (h10 : K.one ≠ K.zero)

include mul_inv h10 in
theorem h3_step (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (M : Nat) (hM : ∀ p, p ∈ l → nrm (kz p) ≤ M + 1)
    (ι h ν : R) (hh : O.nn h) (hν : O.nn ν) (a N : Nat → I → V3 R)
    (hN : ∀ t, Le K O.toCone (lsum K (fun r => K.mul (K.mul (wt K kz r) (wt K kz r)) (dot3 K (N t r) (N t r))) l)
      (lsum K (fun r => K.mul (K.mul (wt K kz r) (wt K kz r)) (dot3 K (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (a t) (a t) r)
        (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (a t) (a t) r))) l))
    (hs : ∀ t r, Step K h ν (wt K kz r) (a (t + 1) r) (a t r) (N t r)) (s : Nat) :
    Le K O.toCone (Q K ν h (fun t => lsum K (fun p => K.mul (K.mul (wt K kz p) (K.mul (wt K kz p) (wt K kz p))) (dot3 K (a t p) (a t p))) l)
        (fun t => lsum K (fun p => K.mul (K.mul (K.mul (wt K kz p) (wt K kz p)) (K.mul (wt K kz p) (wt K kz p))) (dot3 K (a t p) (a t p))) l) (s + 1))
      (K.add (K.mul ν (lsum K (fun p => K.mul (K.mul (wt K kz p) (K.mul (wt K kz p) (wt K kz p))) (dot3 K (a s p) (a s p))) l))
        (K.mul (K.mul h (K.mul (c3 K) (K.mul ι ι)))
          (K.mul (lsum K (fun p => K.mul (K.mul (K.mul (wt K kz p) (wt K kz p)) (K.mul (wt K kz p) (wt K kz p))) (dot3 K (a s p) (a s p))) l)
            (lsum K (fun p => K.mul (K.mul (wt K kz p) (K.mul (wt K kz p) (wt K kz p))) (dot3 K (a s p) (a s p))) l)))) := by
  have hw : ∀ r, O.nn (wt K kz r) := fun r => dot3_nn K O.toCone _
  have n135 : O.nn (castN K 135) := RatModel.nn_cast K O.toCone 135
  have nc3 : O.nn (c3 K) := O.nn_mul _ _ (nn8 K O) (O.nn_add _ _ (O.nn_mul _ _ (nn9 K O) n135) n135)
  have hc : O.nn (K.mul (c3 K) (K.mul ι ι)) := O.nn_mul _ _ nc3 (O.nn_sq ι)
  have st := enst_stepV K O.toCone l h ν hh hν (wt K kz) (fun r => K.mul (wt K kz r) (wt K kz r)) hw (fun r => O.nn_sq _)
    (a (s + 1)) (a s) (N s) (hs s)
  have fh := force_h3 K O inv mul_inv h10 l kz hd h1 ι (a s)
  have hS0 := S0h_le K O inv mul_inv h10 l kz hd h1 M hM
  have hS1 := S1h_le K O inv mul_inv h10 l kz hd h1 M hM
  have hZB := Z_le_B K O kz h1 l (a s)
  rw [Bform K kz l (a s)] at hZB fh
  have nB : O.nn (lsum K (fun p => K.mul (K.mul (wt K kz p) (K.mul (wt K kz p) (wt K kz p))) (dot3 K (a s p) (a s p))) l) :=
    lsum_nn K O.toCone _ (fun p => O.nn_mul _ _ (O.nn_mul _ _ (hw p) (O.nn_sq _)) (dot3_nn K O.toCone _)) l
  have nB4 : O.nn (lsum K (fun p => K.mul (K.mul (K.mul (wt K kz p) (wt K kz p)) (K.mul (wt K kz p) (wt K kz p))) (dot3 K (a s p) (a s p))) l) :=
    lsum_nn K O.toCone _ (fun p => O.nn_mul _ _ (O.nn_mul _ _ (O.nn_sq _) (O.nn_sq _)) (dot3_nn K O.toCone _)) l
  have nS1 : O.nn (lsum K (fun p => K.mul (K.mul (p4 K (ivn K inv kz p)) (p4 K (ivn K inv kz p))) (K.mul (wt K kz p) (wt K kz p))) l) :=
    lsum_nn K O.toCone _ (fun p => O.nn_mul _ _ (O.nn_sq _) (O.nn_sq _)) l
  have i1 := TruncRate.mm K O _ _ _ _ nS1 nB hS1 hZB
  have i2 := ForceSob.le_mul_right' K O.toCone hS0 nB
  have inner := le_mul_nn K O.toCone _ _ _ (nn8 K O) (le_add' K O.toCone _ _ _ _ i1 i2)
  have b1 := le_trans' K O.toCone _ _ _ (hN s) fh
  have b2 := le_trans' K O.toCone _ _ _ b1 (le_mul_nn K O.toCone _ _ _ (O.nn_sq ι) (le_mul_nn K O.toCone _ _ _ nB4 inner))
  have hb := le_mul_nn K O.toCone h _ _ hh b2
  have st2 := le_trans' K O.toCone _ _ _ st (le_add' K O.toCone _ _ _ _ (le_refl' K O.toCone _) hb)
  refine le_trans' K O.toCone _ _ _ st2 ⟨K.zero, O.nn_zero, ?_⟩
  unfold c3
  generalize lsum K (fun p => K.mul (K.mul (wt K kz p) (K.mul (wt K kz p) (wt K kz p))) (dot3 K (a s p) (a s p))) l = Bs
  generalize lsum K (fun p => K.mul (K.mul (K.mul (wt K kz p) (wt K kz p)) (K.mul (wt K kz p) (wt K kz p))) (dot3 K (a s p) (a s p))) l = B4
  generalize castN K 135 = c
  generalize k8 K = e8
  generalize k9 K = e9
  lib_ring

end Gen

end H3Step

#print axioms H3Step.h3_step

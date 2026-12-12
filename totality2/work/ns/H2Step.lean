/-
  ns/H2Step.lean — T37 cycle 1327 (goal G793a): the H² enstrophy step of the implicit-viscosity Galerkin scheme as a
  standalone lemma, over an ordered field. With A = Σw²|a|², B = Σw³|a|², Q₂ = νA + hν²B, cH = 1080 and any force with
  Σw|N|² ≤ Σw|Nl|² (Leray projection):
    h2_step   Q₂(s + 1) ≤ νA_s + h·(cH ι²)·B_s·A_s
  (the step inside EnstH2.h2_global, exposed so that EnstDiss can bound the dissipated H³ mass).

  Lean 4 core plus ns/EnstH2.
-/
import ns.EnstH2

namespace H2Step
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge FourierGalerkin GalerkinForce ForceBound ForceSob
  ModeCount CubeCount ForceUniform NormCompare EnstGalerkin ForceTwoScale ForceSobW CastZAdd WeightH2 LatticeSum
  LatticeBound ForceH2 EnstStep EnstStepV EnstGlobal EnstH2

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}
variable (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one) (h10 : K.one ≠ K.zero)

include mul_inv h10 in
theorem h2_step (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (M : Nat) (hM : ∀ p, p ∈ l → nrm (kz p) ≤ M + 1)
    (ι h ν : R) (hh : O.nn h) (hν : O.nn ν) (a N : Nat → I → V3 R)
    (hN : ∀ t, Le K O.toCone (lsum K (fun r => K.mul (wt K kz r) (dot3 K (N t r) (N t r))) l)
      (lsum K (fun r => K.mul (wt K kz r) (dot3 K (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (a t) (a t) r)
        (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (a t) (a t) r))) l))
    (hs : ∀ t r, Step K h ν (wt K kz r) (a (t + 1) r) (a t r) (N t r)) (s : Nat) :
    Le K O.toCone (Q K ν h (fun t => lsum K (fun p => K.mul (K.mul (wt K kz p) (wt K kz p)) (dot3 K (a t p) (a t p))) l)
        (fun t => lsum K (fun p => K.mul (K.mul (K.mul (wt K kz p) (wt K kz p)) (wt K kz p)) (dot3 K (a t p) (a t p))) l) (s + 1))
      (K.add (K.mul ν (lsum K (fun p => K.mul (K.mul (wt K kz p) (wt K kz p)) (dot3 K (a s p) (a s p))) l))
        (K.mul (K.mul h (K.mul (cH K) (K.mul ι ι)))
          (K.mul (lsum K (fun p => K.mul (K.mul (K.mul (wt K kz p) (wt K kz p)) (wt K kz p)) (dot3 K (a s p) (a s p))) l)
            (lsum K (fun p => K.mul (K.mul (wt K kz p) (wt K kz p)) (dot3 K (a s p) (a s p))) l)))) := by
  have hw : ∀ r, O.nn (wt K kz r) := fun r => dot3_nn K O.toCone _
  have two : O.nn (K.add K.one K.one) := O.nn_add _ _ (RatModel.nn_one' K O.toCone) (RatModel.nn_one' K O.toCone)
  have three : O.nn (K.add (K.add K.one K.one) K.one) := O.nn_add _ _ two (RatModel.nn_one' K O.toCone)
  have n135 : O.nn (castN K 135) := RatModel.nn_cast K O.toCone 135
  have ncH : O.nn (cH K) := O.nn_add _ _ (O.nn_mul _ _ two (O.nn_mul _ _ three n135)) (O.nn_mul _ _ two n135)
  have hc : O.nn (K.mul (cH K) (K.mul ι ι)) := O.nn_mul _ _ ncH (O.nn_sq ι)
  have st := enst_stepV K O.toCone l h ν hh hν (wt K kz) (wt K kz) hw hw (a (s + 1)) (a s) (N s) (hs s)
  have fh := force_h2 K O inv mul_inv h10 l kz hd h1 ι (a s)
  have hS0 := S0_le K O inv mul_inv h10 l kz hd h1 M hM
  have hS1 := S1_le K O inv mul_inv h10 l kz hd h1 M hM
  have hZA := Z_le_A K O kz h1 l (a s)
  have nZ : O.nn (lsum K (fun q => K.mul (wt K kz q) (dot3 K (a s q) (a s q))) l) :=
    lsum_nn K O.toCone _ (fun q => O.nn_mul _ _ (hw q) (dot3_nn K O.toCone _)) l
  have nA : O.nn (lsum K (fun p => K.mul (K.mul (wt K kz p) (wt K kz p)) (dot3 K (a s p) (a s p))) l) :=
    lsum_nn K O.toCone _ (fun p => O.nn_mul _ _ (O.nn_sq _) (dot3_nn K O.toCone _)) l
  have nB : O.nn (lsum K (fun p => K.mul (K.mul (K.mul (wt K kz p) (wt K kz p)) (wt K kz p)) (dot3 K (a s p) (a s p))) l) :=
    lsum_nn K O.toCone _ (fun p => O.nn_mul _ _ (O.nn_mul _ _ (O.nn_sq _) (hw p)) (dot3_nn K O.toCone _)) l
  have nS1 : O.nn (lsum K (fun p => K.mul (K.mul (cube3 K (ivn K inv kz p)) (cube3 K (ivn K inv kz p))) (wt K kz p)) l) :=
    lsum_nn K O.toCone _ (fun p => O.nn_mul _ _ (O.nn_sq _) (hw p)) l
  have nS0 : O.nn (lsum K (fun p => K.mul (cube3 K (ivn K inv kz p)) (cube3 K (ivn K inv kz p))) l) :=
    lsum_nn K O.toCone _ (fun p => O.nn_sq _) l
  -- 2 S1 Z + 2 S0 A ≤ cH · A
  have i1 := TruncRate.mm K O _ _ _ _ nS1 nA hS1 hZA
  have i2 := ForceSob.le_mul_right' K O.toCone hS0 nA
  have inner := le_add' K O.toCone _ _ _ _ (le_mul_nn K O.toCone _ _ _ two i1) (le_mul_nn K O.toCone _ _ _ two i2)
  have b1 := le_trans' K O.toCone _ _ _ (hN s) fh
  have b2 := le_trans' K O.toCone _ _ _ b1 (le_mul_nn K O.toCone _ _ _ (O.nn_sq ι) (le_mul_nn K O.toCone _ _ _ nB inner))
  have hb := le_mul_nn K O.toCone h _ _ hh b2
  have st2 := le_trans' K O.toCone _ _ _ st (le_add' K O.toCone _ _ _ _ (le_refl' K O.toCone _) hb)
  refine le_trans' K O.toCone _ _ _ st2 ⟨K.zero, O.nn_zero, ?_⟩
  unfold cH
  generalize lsum K (fun p => K.mul (K.mul (wt K kz p) (wt K kz p)) (dot3 K (a s p) (a s p))) l = As'
  generalize lsum K (fun p => K.mul (K.mul (K.mul (wt K kz p) (wt K kz p)) (wt K kz p)) (dot3 K (a s p) (a s p))) l = Bs
  generalize castN K 135 = c
  lib_ring

end Gen

end H2Step

#print axioms H2Step.h2_step

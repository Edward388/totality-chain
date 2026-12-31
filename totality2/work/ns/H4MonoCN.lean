/-
  ns/H4MonoCN.lean — T37 goal G795cnR3-L-7d-2c (the Crank-Nicolson form of the higher event chain): the absorption
  step after ns/H4StepCN. If c4 iota^2 B4(s) <= nu^2 at the midpoint sum s = a' + a, the force term of
  h4_step_cn is absorbed by the dissipation and B4 does not increase over the Crank-Nicolson step:
      2nu B4(a') <= 2nu B4(a).
    absorb       the abstract absorption: 2nu X + h nu^2 B5 <= 2nu Y + h c B5 B4s and c B4s <= nu^2 give 2nu X <= 2nu Y
    h4_mono_cn   the statement
  Lean 4 core plus ns/H4StepCN. Proofs by hand.
-/
import ns.H4StepCN

namespace H4MonoCN
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge FourierGalerkin GalerkinForce ForceBound ForceSob
  ModeCount CubeCount ForceUniform NormCompare EnstStep EnstGalerkin EnstGlobal CFLStep CFLGlobal EventSmall EventReg
  EventH2 ForceH4 EnstStepV

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}
variable (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one) (h10 : K.one ≠ K.zero)

/-- **Absorbing the force into the dissipation.** -/
theorem absorb (h ν c B5 B4s X Y : R) (hh : O.nn h) (hB5 : O.nn B5)
    (st : Le K O.toCone (K.add (K.mul (K.add ν ν) X) (K.mul (K.mul h (K.mul ν ν)) B5))
      (K.add (K.mul (K.add ν ν) Y) (K.mul (K.mul h c) (K.mul B5 B4s))))
    (hs : Le K O.toCone (K.mul c B4s) (K.mul ν ν)) :
    Le K O.toCone (K.mul (K.add ν ν) X) (K.mul (K.add ν ν) Y) :=
  match st, hs with
  | ⟨d1, n1, e1⟩, ⟨d2, n2, e2⟩ => by
    refine ⟨K.add (K.mul (K.mul h B5) d2) d1, O.toCone.nn_add _ _ (O.nn_mul _ _ (O.nn_mul _ _ hh hB5) n2) n1, ?_⟩
    rw [← e2] at e1
    have key : K.add (K.add (K.mul (K.add ν ν) X) (K.add (K.mul (K.mul h B5) d2) d1)) (K.mul (K.mul h c) (K.mul B5 B4s))
        = K.add (K.add (K.mul (K.add ν ν) X) (K.mul (K.mul h (K.add (K.mul c B4s) d2)) B5)) d1 := by lib_ring
    rw [e1] at key
    calc K.add (K.mul (K.add ν ν) X) (K.add (K.mul (K.mul h B5) d2) d1)
        = K.add (K.add (K.add (K.mul (K.add ν ν) X) (K.add (K.mul (K.mul h B5) d2) d1)) (K.mul (K.mul h c) (K.mul B5 B4s)))
            (K.neg (K.mul (K.mul h c) (K.mul B5 B4s))) := by lib_ring
      _ = K.add (K.add (K.mul (K.add ν ν) Y) (K.mul (K.mul h c) (K.mul B5 B4s))) (K.neg (K.mul (K.mul h c) (K.mul B5 B4s))) := by
          rw [key]
      _ = K.mul (K.add ν ν) Y := by lib_ring

include mul_inv h10 in
/-- **B4 does not increase over one Crank-Nicolson step when c4 iota^2 B4(s) <= nu^2.** -/
theorem h4_mono_cn (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (M : Nat) (hM : ∀ p, p ∈ l → nrm (kz p) ≤ M + 1)
    (ι h ν : R) (hh : O.nn h) (a a' F : I → V3 R)
    (hF : Le K O.toCone (lsum K (fun r => K.mul (w3 K kz r) (dot3 K (F r) (F r))) l)
      (lsum K (fun r => K.mul (w3 K kz r) (dot3 K (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (fun q => add3 K (a' q) (a q)) (fun q => add3 K (a' q) (a q)) r)
        (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (fun q => add3 K (a' q) (a q)) (fun q => add3 K (a' q) (a q)) r))) l))
    (st0 : ∀ r, PlanarCN.StepV K h ν (wt K kz r) (a' r) (a r) (F r))
    (hsmall : Le K O.toCone (K.mul (K.mul (EnstH4.c4 K) (K.mul ι ι)) (lsum K (fun p => K.mul (K.mul (wt K kz p) (w3 K kz p)) (dot3 K (add3 K (a' p) (a p)) (add3 K (a' p) (a p)))) l)) (K.mul ν ν)) :
    Le K O.toCone (K.mul (K.add ν ν) (lsum K (fun p => K.mul (K.mul (wt K kz p) (w3 K kz p)) (dot3 K (a' p) (a' p))) l)) (K.mul (K.add ν ν) (lsum K (fun p => K.mul (K.mul (wt K kz p) (w3 K kz p)) (dot3 K (a p) (a p))) l)) := by
  have hw : ∀ r, O.nn (wt K kz r) := fun r => dot3_nn K O.toCone _
  have hw3 : ∀ r, O.nn (w3 K kz r) := fun r => O.nn_mul _ _ (O.nn_sq _) (hw r)
  have nB5 : O.nn (lsum K (fun p => K.mul (K.mul (K.mul (wt K kz p) (wt K kz p)) (w3 K kz p)) (dot3 K (add3 K (a' p) (a p)) (add3 K (a' p) (a p)))) l) :=
    lsum_nn K O.toCone _ (fun p => O.nn_mul _ _ (O.nn_mul _ _ (O.nn_sq _) (hw3 p)) (dot3_nn K O.toCone _)) l
  exact absorb K O h ν _ _ _ _ _ hh nB5
    (H4StepCN.h4_step_cn K O inv mul_inv h10 l kz hd h1 M hM ι h ν hh a a' F hF st0) hsmall

end Gen
end H4MonoCN

#print axioms H4MonoCN.absorb
#print axioms H4MonoCN.h4_mono_cn

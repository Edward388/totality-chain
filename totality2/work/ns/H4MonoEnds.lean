/-
  ns/H4MonoEnds.lean — T37 goal G795cnR3-L-7d-2d-2 (the absorption condition on the two end states): with ns/B4Par,
  the condition of ns/H4MonoCN on the midpoint sum s = a' + a follows from one on the end states,
      c (2 B4(a') + 2 B4(a)) <= nu^2,  c = c4 iota^2 >= 0   ==>   2nu B4(a') <= 2nu B4(a)        (h4_mono_ends)
    le_tr          transitivity of Le
    h4_mono_ends   the statement
  Lean 4 core plus ns/H4MonoCN, ns/B4Par. Proofs by hand.
-/
import ns.H4MonoCN
import ns.B4Par

namespace H4MonoEnds

open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge FourierGalerkin GalerkinForce ForceBound ForceSob
  ModeCount CubeCount ForceUniform NormCompare EnstStep EnstGalerkin EnstGlobal CFLStep CFLGlobal EventSmall EventReg
  EventH2 ForceH4 EnstStepV

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}
variable (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one) (h10 : K.one ≠ K.zero)

theorem le_tr {x y z : R} (h1 : Le K O.toCone x y) (h2 : Le K O.toCone y z) : Le K O.toCone x z :=
  match h1, h2 with
  | ⟨d1, n1, e1⟩, ⟨d2, n2, e2⟩ => ⟨K.add d1 d2, O.toCone.nn_add _ _ n1 n2, by rw [← e2, ← e1]; lib_ring⟩

include mul_inv h10 in
/-- **B4 does not increase over one Crank-Nicolson step when c4 iota^2 (2 B4(a') + 2 B4(a)) <= nu^2.** -/
theorem h4_mono_ends (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (M : Nat) (hM : ∀ p, p ∈ l → nrm (kz p) ≤ M + 1)
    (ι h ν : R) (hh : O.nn h) (a a' F : I → V3 R)
    (hF : Le K O.toCone (lsum K (fun r => K.mul (w3 K kz r) (dot3 K (F r) (F r))) l)
      (lsum K (fun r => K.mul (w3 K kz r) (dot3 K (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (fun q => add3 K (a' q) (a q)) (fun q => add3 K (a' q) (a q)) r)
        (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (fun q => add3 K (a' q) (a q)) (fun q => add3 K (a' q) (a q)) r))) l))
    (st0 : ∀ r, PlanarCN.StepV K h ν (wt K kz r) (a' r) (a r) (F r))
    (hc : O.nn (K.mul (EnstH4.c4 K) (K.mul ι ι)))
    (hends : Le K O.toCone (K.mul (K.mul (EnstH4.c4 K) (K.mul ι ι))
      (K.add (K.mul (K.add K.one K.one) (lsum K (fun p => K.mul (K.mul (wt K kz p) (w3 K kz p)) (dot3 K (a' p) (a' p))) l)) (K.mul (K.add K.one K.one) (lsum K (fun p => K.mul (K.mul (wt K kz p) (w3 K kz p)) (dot3 K (a p) (a p))) l)))) (K.mul ν ν)) :
    Le K O.toCone (K.mul (K.add ν ν) (lsum K (fun p => K.mul (K.mul (wt K kz p) (w3 K kz p)) (dot3 K (a' p) (a' p))) l)) (K.mul (K.add ν ν) (lsum K (fun p => K.mul (K.mul (wt K kz p) (w3 K kz p)) (dot3 K (a p) (a p))) l)) := by
  have hw : ∀ r, O.nn (wt K kz r) := fun r => dot3_nn K O.toCone _
  have hw3 : ∀ r, O.nn (w3 K kz r) := fun r => O.nn_mul _ _ (O.nn_sq _) (hw r)
  have par := B4Par.b4_par K O l (fun p => K.mul (wt K kz p) (w3 K kz p)) (fun p => O.nn_mul _ _ (hw p) (hw3 p)) a a'
  have hs := le_tr K O (B4Par.wle K O _ _ _ hc par) hends
  exact H4MonoCN.h4_mono_cn K O inv mul_inv h10 l kz hd h1 M hM ι h ν hh a a' F hF st0 hs

end Gen
end H4MonoEnds

#print axioms H4MonoEnds.le_tr
#print axioms H4MonoEnds.h4_mono_ends

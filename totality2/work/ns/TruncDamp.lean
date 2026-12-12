/-
  ns/TruncDamp.lean — T37 cycle 1810 (goal G857c, piece b): the truncation comparison without exponential growth.
  With TruncStep.trunc_step as the step of DampGronwall.damp_all: if for every t
      α_t + β_t ≤ ν²   (alph, bet of TruncCauchy)   and   2·EB(A_t) ≤ Sb   (TruncBound error),
  then
    trunc_damp   Q_d(n) ≤ Q_d(0) + n·h·Sb      (d = A|_N − B on l_N, Q = νZ + hν²A)
  — linear in time; Z_d ≤ A_d from EnstH2.Z_le_A (w ≥ 1).
  Lean 4 core plus ns/TruncStep, ns/DampGronwall, ns/EnstH2.
-/
import ns.TruncStep
import ns.DampGronwall
import ns.EnstH2

namespace TruncDamp
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge FourierGalerkin GalerkinForce ForceBound ForceSob
  ModeCount CubeCount ForceUniform NormCompare EnstStep EnstGlobal EnstGalerkin ForceTwoScale ForceBilin EnstDiff
  ForceDiff TruncError TruncBound RestrStep GronwallSource EnstGronwall WeightSplit LatticeSum TruncCauchy

section Main
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}
variable (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one) (h10 : K.one ≠ K.zero)

include mul_inv h10 in
theorem trunc_damp (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (M : Nat) (hM : ∀ p, p ∈ l → nrm (kz p) ≤ M + 1) (Rc R' t0 : Nat) (hRM : R' ≤ M)
    (ι h ν Sb : R) (hh : O.nn h) (hν : O.nn ν) (A B : Nat → I → V3 R)
    (hA : ∀ t r, Step K h ν (wt K kz r) (A (t + 1) r) (A t r) (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (A t) (A t) r))
    (hB : ∀ t r, r ∈ l.filter (lowB Rc kz) → Step K h ν (wt K kz r) (B (t + 1) r) (B t r)
      (Nl K (l.filter (lowB Rc kz)) (TriadSparse.delta K kz) ι (kv K kz) (B t) (B t) r))
    (hab : ∀ t, Le K O.toCone (K.add (alph K inv kz (l.filter (lowB Rc kz)) R' ι (restr K (lowB Rc kz) (A t)) (B t))
      (bet K inv kz (l.filter (lowB Rc kz)) R' t0 ι (restr K (lowB Rc kz) (A t)))) (K.mul ν ν))
    (hS : ∀ t, Le K O.toCone (K.mul (two' K) (EB K inv kz l Rc R' t0 ι (A t))) Sb) (n : Nat) :
    Le K O.toCone (Q K ν h (fun t => Zl K kz (l.filter (lowB Rc kz)) (dF K (restr K (lowB Rc kz) (A t)) (B t)))
        (fun t => Al K kz (l.filter (lowB Rc kz)) (dF K (restr K (lowB Rc kz) (A t)) (B t))) n)
      (K.add (Q K ν h (fun t => Zl K kz (l.filter (lowB Rc kz)) (dF K (restr K (lowB Rc kz) (A t)) (B t)))
        (fun t => Al K kz (l.filter (lowB Rc kz)) (dF K (restr K (lowB Rc kz) (A t)) (B t))) 0)
        (K.mul (castN K n) (K.mul h Sb))) := by
  have hw : ∀ r, O.nn (wt K kz r) := fun r => dot3_nn K O.toCone _
  have hZn : ∀ (L : List I) (u : I → V3 R), O.nn (Zl K kz L u) := fun L u =>
    lsum_nn K O.toCone _ (fun r => O.nn_mul _ _ (hw r) (dot3_nn K O.toCone _)) L
  have hAn : ∀ (L : List I) (u : I → V3 R), O.nn (Al K kz L u) := fun L u =>
    lsum_nn K O.toCone _ (fun r => O.nn_mul _ _ (O.nn_sq _) (dot3_nn K O.toCone _)) L
  have n2 : O.nn (two' K) := O.nn_add _ _ (RatModel.nn_one' K O.toCone) (RatModel.nn_one' K O.toCone)
  have hiv : O.nn (iv K inv (R' + 1)) := iv_nn K O inv mul_inv h10 R'
  have nC1 : O.nn (C1' K inv R') := O.nn_add _ _ (O.nn_mul _ _ (RatModel.nn_cast K O.toCone _) (RatModel.nn_one' K O.toCone))
    (O.nn_mul _ _ (RatModel.nn_cast K O.toCone _) hiv)
  exact DampGronwall.damp_all K O ν h Sb _ _
    (fun t => alph K inv kz (l.filter (lowB Rc kz)) R' ι (restr K (lowB Rc kz) (A t)) (B t))
    (fun t => bet K inv kz (l.filter (lowB Rc kz)) R' t0 ι (restr K (lowB Rc kz) (A t)))
    (fun t => K.mul (two' K) (EB K inv kz l Rc R' t0 ι (A t))) hh
    (fun t => O.nn_add _ _ (O.nn_mul _ _ (O.nn_mul _ _ n2 (O.nn_mul _ _ n2 n2)) (O.nn_mul _ _ (O.nn_sq ι) (O.nn_mul _ _ nC1 (hZn _ _))))
      (O.nn_mul _ _ (O.nn_mul _ _ n2 n2) (O.nn_mul _ _ (O.nn_sq ι) (O.nn_mul _ _ (RatModel.nn_cast K O.toCone 135) (hAn _ _)))))
    (fun t => hAn _ _) (fun t => EnstH2.Z_le_A K O kz h1 _ _) hab hS
    (fun s => TruncStep.trunc_step K O inv mul_inv h10 l kz hd h1 M hM Rc R' t0 hRM ι h ν hh hν A B hA hB s) n

end Main
end TruncDamp

#print axioms TruncDamp.trunc_damp

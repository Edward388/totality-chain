/-
  ns/LipDamp.lean — T37 cycle 1828 (goal G858a, piece 1): the scheme is non-expansive in the enstrophy-difference
  norm for small data, over an ordered field. Two Galerkin solutions a, b on the same modes (forces Nl(a), Nl(b));
  with the doubled EnstLipschitz rates α_t, β_t of ForcedDiffStep (TruncDefect.alphaT, betaT),
    lip_damp   α_t + β_t ≤ ν² for all t  ⇒  Q_{a−b}(n) ≤ Q_{a−b}(0) for every n
  (ForcedDiffStep.forced_step with zero defect as the step of DampGronwall.damp_all). Unlike EnstLipschitz there is
  no factor Π(ν + hα_t)/ν: the comparison of two runs is uniform in time.
  Lean 4 core plus ns/TruncDefect, ns/DampGronwall, ns/EnstH2.
-/
import ns.TruncDefect
import ns.DampGronwall
import ns.EnstH2

namespace LipDamp
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge FourierGalerkin GalerkinForce ForceBound ForceSob
  ModeCount CubeCount ForceUniform NormCompare EnstStep EnstGlobal EnstGalerkin ForceTwoScale ForceBilin EnstDiff
  ForceDiff EnstGronwall LatticeSum EnstLipschitz TruncDefect

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}
variable (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one) (h10 : K.one ≠ K.zero)

include mul_inv h10 in
theorem lip_damp (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (M : Nat) (hM : ∀ p, p ∈ l → nrm (kz p) ≤ M + 1) (Rc t0 : Nat) (hRM : Rc ≤ M)
    (ι h ν : R) (hh : O.nn h) (hν : O.nn ν) (a b : Nat → I → V3 R)
    (ha : ∀ t r, Step K h ν (wt K kz r) (a (t + 1) r) (a t r) (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (a t) (a t) r))
    (hb : ∀ t r, Step K h ν (wt K kz r) (b (t + 1) r) (b t r) (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (b t) (b t) r))
    (hab : ∀ t, Le K O.toCone (K.add (alphaT K inv ι Rc l kz a b t) (betaT K inv ι Rc t0 l kz a t)) (K.mul ν ν)) (n : Nat) :
    Le K O.toCone (Q K ν h (Zs K l kz (dS K a b)) (As K l kz (dS K a b)) n)
      (Q K ν h (Zs K l kz (dS K a b)) (As K l kz (dS K a b)) 0) := by
  have hw : ∀ r, O.nn (wt K kz r) := fun r => dot3_nn K O.toCone _
  have n2 : O.nn (two K) := O.nn_add _ _ (RatModel.nn_one' K O.toCone) (RatModel.nn_one' K O.toCone)
  have hZn : ∀ (u : Nat → I → V3 R) t, O.nn (Zs K l kz u t) := fun u t =>
    lsum_nn K O.toCone _ (fun r => O.nn_mul _ _ (hw r) (dot3_nn K O.toCone _)) l
  have hAn : ∀ (u : Nat → I → V3 R) t, O.nn (As K l kz u t) := fun u t =>
    lsum_nn K O.toCone _ (fun r => O.nn_mul _ _ (O.nn_sq _) (dot3_nn K O.toCone _)) l
  have hiv : O.nn (iv K inv (Rc + 1)) := iv_nn K O inv mul_inv h10 Rc
  have nC1 : O.nn (C1 K inv Rc) := O.nn_add _ _ (O.nn_mul _ _ (RatModel.nn_cast K O.toCone _) (RatModel.nn_one' K O.toCone))
    (O.nn_mul _ _ (RatModel.nn_cast K O.toCone _) hiv)
  have hα : ∀ t, O.nn (alphaT K inv ι Rc l kz a b t) := fun t => O.nn_mul _ _ n2 (O.nn_add _ _
    (O.nn_mul _ _ n2 (O.nn_mul _ _ (O.nn_mul _ _ n2 (O.nn_sq ι)) (O.nn_mul _ _ nC1 (hZn a t))))
    (O.nn_mul _ _ n2 (O.nn_mul _ _ (O.nn_sq ι) (O.nn_mul _ _ (RatModel.nn_cast K O.toCone 135) (hAn b t)))))
  have hN : ∀ t, Le K O.toCone
      (lsum K (fun r => dot3 K (sub3 K (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (a t) (a t) r)
          (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (b t) (b t) r))
        (sub3 K (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (a t) (a t) r)
          (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (b t) (b t) r))) l)
      (K.add (K.mul (two K) (lsum K (fun r => dot3 K (sub3 K (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (a t) (a t) r)
          (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (b t) (b t) r))
        (sub3 K (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (a t) (a t) r)
          (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (b t) (b t) r))) l)) (K.mul (two K) K.zero)) := by
    intro t
    have hX := lsum_nn K O.toCone (fun r => dot3 K (sub3 K (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (a t) (a t) r) (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (b t) (b t) r)) (sub3 K (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (a t) (a t) r) (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (b t) (b t) r)))
      (fun r => dot3_nn K O.toCone (sub3 K (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (a t) (a t) r) (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (b t) (b t) r))) l
    generalize lsum K (fun r => dot3 K (sub3 K (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (a t) (a t) r) (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (b t) (b t) r)) (sub3 K (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (a t) (a t) r) (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (b t) (b t) r))) l = X at hX ⊢
    exact ⟨K.add X K.zero, O.nn_add _ _ hX O.nn_zero,
      by show K.add X (K.add X K.zero) = K.add (K.mul (K.add K.one K.one) X) (K.mul (K.add K.one K.one) K.zero); lib_ring⟩
  have st := fun s => ForcedDiffStep.forced_step K O inv mul_inv h10 l kz hd h1 M hM Rc t0 hRM ι h ν hh hν a b
    (fun t r => Nl K l (TriadSparse.delta K kz) ι (kv K kz) (a t) (a t) r) (fun t r => Nl K l (TriadSparse.delta K kz) ι (kv K kz) (b t) (b t) r) (fun _ => K.zero) hN ha hb s
  have t := DampGronwall.damp_all K O ν h K.zero (Zs K l kz (dS K a b)) (As K l kz (dS K a b))
    (alphaT K inv ι Rc l kz a b) (betaT K inv ι Rc t0 l kz a) (fun _ => K.mul (two K) K.zero) hh hα (hAn _)
    (fun t => EnstH2.Z_le_A K O kz h1 l (dS K a b t)) hab (fun _ => ⟨K.zero, O.nn_zero, by lib_ring⟩) st n
  refine le_trans' K O.toCone _ _ _ t ⟨K.zero, O.nn_zero, ?_⟩
  generalize Q K ν h (Zs K l kz (dS K a b)) (As K l kz (dS K a b)) 0 = Q0
  lib_ring

end Gen
end LipDamp

#print axioms LipDamp.lip_damp

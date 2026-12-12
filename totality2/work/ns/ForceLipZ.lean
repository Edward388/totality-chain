/-
  ns/ForceLipZ.lean — T37 cycle 1898 (goal G860e, piece b2): on a fixed finite mode list the Galerkin force is
  Lipschitz in the enstrophy distance. With W ≥ every weight |k_p|² on l, Z(a) ≤ Za and A(b) ≤ Ab (H² bounds):
    lsum_le_mem   termwise bounds on the members of l only
    ad_le         A(d) ≤ W·Z(d)
    force_lip     Σ_r |N_r(a,a) − N_r(b,b)|² ≤ L·Z(a − b),
                  L = 2(2ι²·C₁·Za) + 2(2ι²·W·C₂·Za) + 2ι²·Ab·135      (ForceDiff.force_diff)
    force_comp    (N_r(a,a).x − N_r(b,b).x)² ≤ L·Z(a − b) for r ∈ l (any component selector)
  The constant depends on l through W (the time-step limit is taken at a fixed truncation; the truncation limit is
  TruncUniform's). With QeComp, Z(a − b) ≤ Qe(a, b)/ν.
  Lean 4 core plus ns/ForceDiff, ns/QeComp.
-/
import ns.ForceDiff
import ns.QeComp

namespace ForceLipZ
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge FourierGalerkin GalerkinForce ForceBound ForceSob
  ModeCount CubeCount ForceUniform NormCompare EnstGalerkin ForceTwoScale ForceBilin EnstDiff LatticeSum ForceDiff
  RealCoef DyadicCoef

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}
variable (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one) (h10 : K.one ≠ K.zero)

theorem lsum_le_mem (f g : I → R) : ∀ l : List I, (∀ p, p ∈ l → Le K O.toCone (f p) (g p)) →
    Le K O.toCone (lsum K f l) (lsum K g l)
  | [], _ => le_refl' K O.toCone _
  | x :: l, h => le_add' K O.toCone _ _ _ _ (h x (List.Mem.head _)) (lsum_le_mem f g l (fun p hp => h p (List.Mem.tail _ hp)))

theorem nn_of_le (x y : R) (hx : O.nn x) (h : Le K O.toCone x y) : O.nn y := by
  cases h with
  | intro d hd => rw [← hd.2]; exact O.nn_add _ _ hx hd.1

theorem ad_le (kz : I → Mode) (l : List I) (W : R) (hW : ∀ p, p ∈ l → Le K O.toCone (wt K kz p) W) (d : I → V3 R) :
    Le K O.toCone (lsum K (fun p => K.mul (K.mul (wt K kz p) (wt K kz p)) (dot3 K (d p) (d p))) l)
      (K.mul W (lsum K (fun p => K.mul (wt K kz p) (dot3 K (d p) (d p))) l)) := by
  rw [← lsum_mul_left K W]
  refine lsum_le_mem K O _ _ l (fun p hp => ?_)
  have a := le_mul_right' K O.toCone (z := K.mul (wt K kz p) (dot3 K (d p) (d p))) (hW p hp)
    (O.nn_mul _ _ (dot3_nn K O.toCone (kv K kz p)) (dot3_nn K O.toCone (d p)))
  refine le_trans' K O.toCone _ _ _ ⟨K.zero, O.nn_zero, ?_⟩ (le_trans' K O.toCone _ _ _ a ⟨K.zero, O.nn_zero, ?_⟩) <;> lib_ring

include mul_inv h10 in
theorem force_lip (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (M : Nat) (hM : ∀ p, p ∈ l → nrm (kz p) ≤ M + 1) (Rc t0 : Nat) (hRM : Rc ≤ M)
    (ι W Za Ab : R) (hW : ∀ p, p ∈ l → Le K O.toCone (wt K kz p) W) (a b : I → V3 R)
    (hZa : Le K O.toCone (lsum K (fun q => K.mul (wt K kz q) (dot3 K (a q) (a q))) l) Za)
    (hAb : Le K O.toCone (lsum K (fun p => K.mul (K.mul (wt K kz p) (wt K kz p)) (dot3 K (b p) (b p))) l) Ab) :
    Le K O.toCone
      (lsum K (fun r => dot3 K (sub3 K (Nl K l (TriadSparse.delta K kz) ι (kv K kz) a a r) (Nl K l (TriadSparse.delta K kz) ι (kv K kz) b b r))
        (sub3 K (Nl K l (TriadSparse.delta K kz) ι (kv K kz) a a r) (Nl K l (TriadSparse.delta K kz) ι (kv K kz) b b r))) l)
      (K.mul (K.add (K.add
          (K.mul (K.add K.one K.one) (K.mul (K.add K.one K.one) (K.mul (K.mul ι ι)
            (K.mul (K.add (K.mul (castN K (cube Rc)) K.one) (K.mul (castN K 135) (iv K inv (Rc + 1)))) Za))))
          (K.mul (K.add K.one K.one) (K.mul (K.add K.one K.one) (K.mul (K.mul ι ι) (K.mul W
            (K.mul (K.add (K.mul (castN K (cube Rc)) (K.mul (inv (castN K (t0 + 1))) (inv (castN K (t0 + 1)))))
                (K.mul (castN K 135) (iv K inv (Rc + 1)))) Za))))))
          (K.mul (K.add K.one K.one) (K.mul (K.mul ι ι) (K.mul Ab (castN K 135)))))
        (lsum K (fun p => K.mul (wt K kz p) (dot3 K (dF K a b p) (dF K a b p))) l)) := by
  have fd := force_diff K O inv mul_inv h10 l kz hd h1 M hM Rc t0 hRM ι a b
  have two : O.nn (K.add K.one K.one) := O.nn_add _ _ (RatModel.nn_one' K O.toCone) (RatModel.nn_one' K O.toCone)
  have nii : O.nn (K.mul ι ι) := O.nn_sq ι
  have hiv : O.nn (iv K inv (Rc + 1)) := iv_nn K O inv mul_inv h10 Rc
  have nC1 : O.nn (K.add (K.mul (castN K (cube Rc)) K.one) (K.mul (castN K 135) (iv K inv (Rc + 1)))) :=
    O.nn_add _ _ (O.nn_mul _ _ (RatModel.nn_cast K O.toCone _) (RatModel.nn_one' K O.toCone)) (O.nn_mul _ _ (RatModel.nn_cast K O.toCone _) hiv)
  have nC2 : O.nn (K.add (K.mul (castN K (cube Rc)) (K.mul (inv (castN K (t0 + 1))) (inv (castN K (t0 + 1)))))
      (K.mul (castN K 135) (iv K inv (Rc + 1)))) :=
    O.nn_add _ _ (O.nn_mul _ _ (RatModel.nn_cast K O.toCone _) (O.nn_sq _)) (O.nn_mul _ _ (RatModel.nn_cast K O.toCone _) hiv)
  have hw : ∀ r, O.nn (wt K kz r) := fun r => dot3_nn K O.toCone _
  have nZd : O.nn (lsum K (fun p => K.mul (wt K kz p) (dot3 K (dF K a b p) (dF K a b p))) l) :=
    lsum_nn K O.toCone _ (fun p => O.nn_mul _ _ (hw p) (dot3_nn K O.toCone _)) l
  have nAd : O.nn (lsum K (fun p => K.mul (K.mul (wt K kz p) (wt K kz p)) (dot3 K (dF K a b p) (dF K a b p))) l) :=
    lsum_nn K O.toCone _ (fun p => O.nn_mul _ _ (O.nn_sq _) (dot3_nn K O.toCone _)) l
  have nZa : O.nn Za := nn_of_le K O _ _ (lsum_nn K O.toCone _ (fun p => O.nn_mul _ _ (hw p) (dot3_nn K O.toCone _)) l) hZa
  have n135 : O.nn (castN K 135) := RatModel.nn_cast K O.toCone 135
  have hAd := ad_le K O kz l W hW (dF K a b)
  have t1 := le_mul_nn K O.toCone (K.add K.one K.one) _ _ two (le_mul_nn K O.toCone (K.mul ι ι) _ _ nii
    (le_mul_nn K O.toCone _ _ _ nZd (le_mul_nn K O.toCone _ _ _ nC1 hZa)))
  have t2 := le_mul_nn K O.toCone (K.add K.one K.one) _ _ two (le_mul_nn K O.toCone (K.mul ι ι) _ _ nii
    (le_trans' K O.toCone _ _ _ (le_mul_nn K O.toCone _ _ _ nAd (le_mul_nn K O.toCone _ _ _ nC2 hZa))
      (le_mul_right' K O.toCone hAd (O.nn_mul _ _ nC2 nZa))))
  have t3 := le_mul_nn K O.toCone (K.add K.one K.one) _ _ two (le_mul_nn K O.toCone (K.mul ι ι) _ _ nii
    (le_mul_right' K O.toCone hAb (O.nn_mul _ _ n135 nZd)))
  refine le_trans' K O.toCone _ _ _ fd (le_trans' K O.toCone _ _ _
    (le_add' K O.toCone _ _ _ _ (le_mul_nn K O.toCone _ _ _ two (le_add' K O.toCone _ _ _ _ t1 t2)) t3) ⟨K.zero, O.nn_zero, ?_⟩)
  generalize lsum K (fun p => K.mul (wt K kz p) (dot3 K (dF K a b p) (dF K a b p))) l = Zd
  generalize castN K 135 = c135
  generalize K.add (K.mul (castN K (cube Rc)) K.one) (K.mul c135 (iv K inv (Rc + 1))) = C1
  generalize K.add (K.mul (castN K (cube Rc)) (K.mul (inv (castN K (t0 + 1))) (inv (castN K (t0 + 1))))) (K.mul c135 (iv K inv (Rc + 1))) = C2
  lib_ring

end Gen
end ForceLipZ

#print axioms ForceLipZ.lsum_le_mem
#print axioms ForceLipZ.ad_le
#print axioms ForceLipZ.force_lip

/-
  ns/TruncBound.lean — T37 cycle 1041 (goal G683, piece b): the energy of the truncation error, uniformly in both
  truncations, over an ordered field. Sub-truncation N = {|kz|_∞ ≤ R} of a mode list l (lowB R), a_N, a_H the parts:
    err_bound   Σ_r |N_l(a,a)_r − N_{l∩N}(a,a)_r|² ≤ 2·TS(a_H, a) + 2·ι²A(a_N)·135·Z(a_H)
  (TS = the two-scale bound of ForceTwoScale with free internal cutoffs R', t₀), and the high-mode estimates
    high_Z     (R+1)²·Z(a_H) ≤ A(a_H),      high_A  A(a_H) ≤ A(a),      low_A  A(a_N) ≤ A(a).
  So the error is ≲ ι²A(a)Z(a)·(C₂ + C₁/(R+1)²): small for large R once C₂ is made small by R', t₀.

  Lean 4 core plus ns/TruncError, ns/EnstLocal (sq_mono), ns/ForceTwoScale, ns/WeightSplit (lowB), ns/NormCompare.
-/
import ns.TruncError
import ns.EnstLocal

namespace TruncBound
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge FourierGalerkin GalerkinForce ForceBound ForceSob
  ModeCount CubeCount ForceUniform NormCompare EnstGalerkin ForceTwoScale ForceBilin EnstDiff ForceDiff TruncError
  WeightSplit LatticeSum

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}
variable (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one) (h10 : K.one ≠ K.zero)

theorem part_le (kz : I → Mode) (a : I → V3 R) (p : I) (sel : Bool) :
    Le K O.toCone (K.mul (wt K kz p) (dot3 K (cond sel (a p) (z3 K)) (cond sel (a p) (z3 K))))
      (K.mul (wt K kz p) (dot3 K (a p) (a p))) := by
  cases sel with
  | true => exact le_refl' K O.toCone _
  | false =>
    refine ⟨K.mul (wt K kz p) (dot3 K (a p) (a p)), O.nn_mul _ _ (dot3_nn K O.toCone _) (dot3_nn K O.toCone _), ?_⟩
    show K.add (K.mul (wt K kz p) (K.add (K.add (K.mul K.zero K.zero) (K.mul K.zero K.zero)) (K.mul K.zero K.zero))) _ = _
    lib_ring

theorem high_Z (l : List I) (kz : I → Mode) (Rc : Nat) (a : I → V3 R) :
    Le K O.toCone (K.mul (K.mul (castN K (Rc + 1)) (castN K (Rc + 1)))
        (lsum K (fun p => K.mul (wt K kz p) (dot3 K (hiF K (lowB Rc kz) a p) (hiF K (lowB Rc kz) a p))) l))
      (lsum K (fun p => K.mul (K.mul (wt K kz p) (wt K kz p)) (dot3 K (hiF K (lowB Rc kz) a p) (hiF K (lowB Rc kz) a p))) l) := by
  rw [← lsum_mul_left]
  refine lsum_le K O.toCone _ _ (fun p => ?_) l
  show Le K O.toCone (K.mul _ (K.mul (wt K kz p) (dot3 K (cond (lowB Rc kz p) (z3 K) (a p)) (cond (lowB Rc kz p) (z3 K) (a p)))))
    (K.mul (K.mul (wt K kz p) (wt K kz p)) (dot3 K (cond (lowB Rc kz p) (z3 K) (a p)) (cond (lowB Rc kz p) (z3 K) (a p))))
  cases hb : lowB Rc kz p with
  | true =>
    refine ⟨K.zero, O.nn_zero, ?_⟩
    show K.add (K.mul _ (K.mul (wt K kz p) (K.add (K.add (K.mul K.zero K.zero) (K.mul K.zero K.zero)) (K.mul K.zero K.zero)))) K.zero
      = K.mul (K.mul (wt K kz p) (wt K kz p)) (K.add (K.add (K.mul K.zero K.zero) (K.mul K.zero K.zero)) (K.mul K.zero K.zero))
    lib_ring
  | false =>
    -- R + 1 ≤ nrm, so (R+1)² ≤ nrm² ≤ w
    have hge : Rc + 1 ≤ nrm (kz p) := by
      cases Nat.lt_or_ge Rc (nrm (kz p)) with
      | inl lt => exact lt
      | inr ge => exact absurd (Nat.ble_eq_true_of_le ge) (by
          show ¬ Nat.ble (nrm (kz p)) Rc = true; rw [show Nat.ble (nrm (kz p)) Rc = lowB Rc kz p from rfl, hb]; exact Bool.noConfusion)
    have m := RatModel.cast_mono K O.toCone _ _ hge
    have sq := EnstLocal.sq_mono K O _ _ (RatModel.nn_cast K O.toCone _) (RatModel.nn_cast K O.toCone _) m
    have w1 := le_trans' K O.toCone _ _ _ sq (nrm_le_dot K O.toCone (kz p))
    have m2 := ForceSob.le_mul_right' K O.toCone w1 (O.nn_mul _ _ (dot3_nn K O.toCone (kv K kz p)) (dot3_nn K O.toCone (a p)))
    have e2 : K.mul (dot3 K (kvec K (kz p)) (kvec K (kz p))) (K.mul (dot3 K (kv K kz p) (kv K kz p)) (dot3 K (a p) (a p)))
        = K.mul (K.mul (wt K kz p) (wt K kz p)) (dot3 K (a p) (a p)) := by
      show K.mul (wt K kz p) (K.mul (wt K kz p) (dot3 K (a p) (a p))) = _; lib_ring
    rw [e2] at m2
    exact m2

theorem part_leW (W : R) (hW : O.nn W) (a : I → V3 R) (p : I) (sel : Bool) :
    Le K O.toCone (K.mul W (dot3 K (cond sel (a p) (z3 K)) (cond sel (a p) (z3 K)))) (K.mul W (dot3 K (a p) (a p))) := by
  cases sel with
  | true => exact le_refl' K O.toCone _
  | false =>
    refine ⟨K.mul W (dot3 K (a p) (a p)), O.nn_mul _ _ hW (dot3_nn K O.toCone _), ?_⟩
    show K.add (K.mul W (K.add (K.add (K.mul K.zero K.zero) (K.mul K.zero K.zero)) (K.mul K.zero K.zero))) _ = _
    lib_ring

theorem partH_leW (W : R) (hW : O.nn W) (a : I → V3 R) (p : I) (sel : Bool) :
    Le K O.toCone (K.mul W (dot3 K (cond sel (z3 K) (a p)) (cond sel (z3 K) (a p)))) (K.mul W (dot3 K (a p) (a p))) := by
  cases sel with
  | false => exact le_refl' K O.toCone _
  | true =>
    refine ⟨K.mul W (dot3 K (a p) (a p)), O.nn_mul _ _ hW (dot3_nn K O.toCone _), ?_⟩
    show K.add (K.mul W (K.add (K.add (K.mul K.zero K.zero) (K.mul K.zero K.zero)) (K.mul K.zero K.zero))) _ = _
    lib_ring

include mul_inv h10 in
theorem err_bound (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (M : Nat) (hM : ∀ p, p ∈ l → nrm (kz p) ≤ M + 1) (Rc R' t0 : Nat) (hRM : R' ≤ M)
    (ι : R) (a : I → V3 R) :
    Le K O.toCone
      (lsum K (fun r => dot3 K (sub3 K (Nl K l (TriadSparse.delta K kz) ι (kv K kz) a a r)
          (Nl K (l.filter (lowB Rc kz)) (TriadSparse.delta K kz) ι (kv K kz) a a r))
        (sub3 K (Nl K l (TriadSparse.delta K kz) ι (kv K kz) a a r)
          (Nl K (l.filter (lowB Rc kz)) (TriadSparse.delta K kz) ι (kv K kz) a a r))) l)
      (K.add
        (K.mul (K.add K.one K.one) (K.add
          (K.mul (K.add K.one K.one) (K.mul (K.mul ι ι) (K.mul (lsum K (fun p => K.mul (wt K kz p) (dot3 K (hiF K (lowB Rc kz) a p) (hiF K (lowB Rc kz) a p))) l)
            (K.mul (K.add (K.mul (castN K (cube R')) K.one) (K.mul (castN K 135) (iv K inv (R' + 1))))
              (lsum K (fun q => K.mul (wt K kz q) (dot3 K (a q) (a q))) l)))))
          (K.mul (K.add K.one K.one) (K.mul (K.mul ι ι) (K.mul (lsum K (fun p => K.mul (K.mul (wt K kz p) (wt K kz p)) (dot3 K (hiF K (lowB Rc kz) a p) (hiF K (lowB Rc kz) a p))) l)
            (K.mul (K.add (K.mul (castN K (cube R')) (K.mul (inv (castN K (t0 + 1))) (inv (castN K (t0 + 1)))))
                (K.mul (castN K 135) (iv K inv (R' + 1))))
              (lsum K (fun q => K.mul (wt K kz q) (dot3 K (a q) (a q))) l)))))))
        (K.mul (K.add K.one K.one) (K.mul (K.mul ι ι) (K.mul (lsum K (fun p => K.mul (K.mul (wt K kz p) (wt K kz p)) (dot3 K (a p) (a p))) l)
          (K.mul (castN K 135) (lsum K (fun q => K.mul (wt K kz q) (dot3 K (hiF K (lowB Rc kz) a q) (hiF K (lowB Rc kz) a q))) l)))))) := by
  rw [lsum_ext K _ _ (fun r => by rw [trunc_err K l (lowB Rc kz) _ ι _ a r]) l]
  have s1 := lsum_le K O.toCone _ _ (fun r => sq2 K O
    (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (hiF K (lowB Rc kz) a) a r)
    (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (restr K (lowB Rc kz) a) (hiF K (lowB Rc kz) a) r)) l
  rw [lsum_add, lsum_mul_left, lsum_mul_left] at s1
  refine le_trans' K O.toCone _ _ _ s1 (le_add' K O.toCone _ _ _ _ ?_ ?_)
  · exact le_mul_nn K O.toCone _ _ _ (O.nn_add _ _ (RatModel.nn_one' K O.toCone) (RatModel.nn_one' K O.toCone))
      (two_scale K O inv mul_inv h10 l kz hd h1 M hM R' t0 hRM ι (hiF K (lowB Rc kz) a) a)
  · have fu := force_uniform K O inv mul_inv h10 l kz hd h1 M hM ι (kv K kz) (restr K (lowB Rc kz) a) (hiF K (lowB Rc kz) a)
    have hH := lsum_le K O.toCone _ _ (fun p => le_trans' K O.toCone _ _ _
      (le_mul_right' K O.toCone (nrm4_le K O.toCone (kz p)) (dot3_nn K O.toCone (restr K (lowB Rc kz) a p)))
      (part_leW K O _ (O.nn_sq _) a p (lowB Rc kz p))) l
    have nZ : O.nn (lsum K (fun q => K.mul (wt K kz q) (dot3 K (hiF K (lowB Rc kz) a q) (hiF K (lowB Rc kz) a q))) l) :=
      lsum_nn K O.toCone _ (fun q => O.nn_mul _ _ (dot3_nn K O.toCone _) (dot3_nn K O.toCone _)) l
    have m1 := le_mul_right' K O.toCone hH (O.nn_mul _ _ (RatModel.nn_cast K O.toCone 135) nZ)
    have m2 := le_mul_nn K O.toCone (K.mul ι ι) _ _ (O.nn_sq ι) m1
    exact le_mul_nn K O.toCone _ _ _ (O.nn_add _ _ (RatModel.nn_one' K O.toCone) (RatModel.nn_one' K O.toCone))
      (le_trans' K O.toCone _ _ _ fu m2)

end Gen

end TruncBound

#print axioms TruncBound.part_le
#print axioms TruncBound.high_Z
#print axioms TruncBound.part_leW
#print axioms TruncBound.partH_leW
#print axioms TruncBound.err_bound

/-
  ns/ForceDiff.lean — T37 cycle 1031 (goal G671, piece b): the force difference in the enstrophy setting, over an
  ordered field, uniformly in the truncation. With d = a − b (componentwise), N(a,a) − N(b,b) = N(d, a) + N(b, d), and
    force_diff   Σ_r |N_r(a,a) − N_r(b,b)|²
                   ≤ 2·(2ι²[Z(d)C₁Z(a) + A(d)C₂Z(a)]) + 2·(ι²·A(b)·(135·Z(d)))
  (ForceTwoScale.two_scale for N(d, a), ForceUniform.force_uniform with NormCompare.nrm4_le for N(b, d)).

  Lean 4 core plus ns/ForceTwoScale, ns/EnstDiff.
-/
import ns.ForceTwoScale
import ns.EnstDiff

namespace ForceDiff
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge FourierGalerkin GalerkinForce ForceBound ForceSob
  ModeCount CubeCount ForceUniform NormCompare EnstGalerkin ForceTwoScale ForceBilin EnstDiff LatticeSum

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}
variable (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one) (h10 : K.one ≠ K.zero)

def dF (a b : I → V3 R) (p : I) : V3 R := sub3 K (a p) (b p)

theorem a_split (a b : I → V3 R) (p : I) : a p = addF K b (dF K a b) p := by
  show a p = add3 K (b p) (add3 K (a p) (neg3 K (b p)))
  apply v3_ext
  · show (a p).x = K.add (b p).x (K.add (a p).x (K.neg (b p).x)); lib_ring
  · show (a p).y = K.add (b p).y (K.add (a p).y (K.neg (b p).y)); lib_ring
  · show (a p).z = K.add (b p).z (K.add (a p).z (K.neg (b p).z)); lib_ring

theorem diff_eq (l : List I) (δ : I → I → I → R) (ι : R) (k a b : I → V3 R) (r : I) :
    sub3 K (Nl K l δ ι k a a r) (Nl K l δ ι k b b r)
      = add3 K (Nl K l δ ι k (dF K a b) a r) (Nl K l δ ι k b (dF K a b) r) := by
  rw [ForceLip.Nl_congr K l δ ι k a (addF K b (dF K a b)) a (addF K b (dF K a b)) r (a_split K a b) (a_split K a b),
    Nl_diff]
  rw [ForceLip.Nl_congr K l δ ι k (dF K a b) (dF K a b) (addF K b (dF K a b)) a r (fun _ => rfl)
    (fun p => (a_split K a b p).symm)]
  generalize Nl K l δ ι k b b r = A; generalize Nl K l δ ι k (dF K a b) a r = B
  generalize Nl K l δ ι k b (dF K a b) r = C
  apply v3_ext
  · show K.add (K.add (K.add A.x B.x) C.x) (K.neg A.x) = K.add B.x C.x; lib_ring
  · show K.add (K.add (K.add A.y B.y) C.y) (K.neg A.y) = K.add B.y C.y; lib_ring
  · show K.add (K.add (K.add A.z B.z) C.z) (K.neg A.z) = K.add B.z C.z; lib_ring

include mul_inv h10 in
theorem force_diff (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (M : Nat) (hM : ∀ p, p ∈ l → nrm (kz p) ≤ M + 1) (Rc t0 : Nat) (hRM : Rc ≤ M)
    (ι : R) (a b : I → V3 R) :
    Le K O.toCone
      (lsum K (fun r => dot3 K (sub3 K (Nl K l (TriadSparse.delta K kz) ι (kv K kz) a a r) (Nl K l (TriadSparse.delta K kz) ι (kv K kz) b b r))
        (sub3 K (Nl K l (TriadSparse.delta K kz) ι (kv K kz) a a r) (Nl K l (TriadSparse.delta K kz) ι (kv K kz) b b r))) l)
      (K.add
        (K.mul (K.add K.one K.one) (K.add
          (K.mul (K.add K.one K.one) (K.mul (K.mul ι ι) (K.mul (lsum K (fun p => K.mul (wt K kz p) (dot3 K (dF K a b p) (dF K a b p))) l)
            (K.mul (K.add (K.mul (castN K (cube Rc)) K.one) (K.mul (castN K 135) (iv K inv (Rc + 1))))
              (lsum K (fun q => K.mul (wt K kz q) (dot3 K (a q) (a q))) l)))))
          (K.mul (K.add K.one K.one) (K.mul (K.mul ι ι) (K.mul (lsum K (fun p => K.mul (K.mul (wt K kz p) (wt K kz p)) (dot3 K (dF K a b p) (dF K a b p))) l)
            (K.mul (K.add (K.mul (castN K (cube Rc)) (K.mul (inv (castN K (t0 + 1))) (inv (castN K (t0 + 1)))))
                (K.mul (castN K 135) (iv K inv (Rc + 1))))
              (lsum K (fun q => K.mul (wt K kz q) (dot3 K (a q) (a q))) l)))))))
        (K.mul (K.add K.one K.one) (K.mul (K.mul ι ι) (K.mul (lsum K (fun p => K.mul (K.mul (wt K kz p) (wt K kz p)) (dot3 K (b p) (b p))) l)
          (K.mul (castN K 135) (lsum K (fun q => K.mul (wt K kz q) (dot3 K (dF K a b q) (dF K a b q))) l)))))) := by
  rw [lsum_ext K _ _ (fun r => by rw [diff_eq K l _ ι _ a b r]) l]
  have s1 := lsum_le K O.toCone _ _ (fun r => sq2 K O
    (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (dF K a b) a r)
    (Nl K l (TriadSparse.delta K kz) ι (kv K kz) b (dF K a b) r)) l
  rw [lsum_add, lsum_mul_left, lsum_mul_left] at s1
  refine le_trans' K O.toCone _ _ _ s1 (le_add' K O.toCone _ _ _ _ ?_ ?_)
  · exact le_mul_nn K O.toCone _ _ _ (O.nn_add _ _ (RatModel.nn_one' K O.toCone) (RatModel.nn_one' K O.toCone))
      (two_scale K O inv mul_inv h10 l kz hd h1 M hM Rc t0 hRM ι (dF K a b) a)
  · have fu := force_uniform K O inv mul_inv h10 l kz hd h1 M hM ι (kv K kz) b (dF K a b)
    have hH := lsum_le K O.toCone _ _ (fun p => le_mul_right' K O.toCone (nrm4_le K O.toCone (kz p)) (dot3_nn K O.toCone (b p))) l
    have nZ : O.nn (lsum K (fun q => K.mul (wt K kz q) (dot3 K (dF K a b q) (dF K a b q))) l) :=
      lsum_nn K O.toCone _ (fun q => O.nn_mul _ _ (dot3_nn K O.toCone _) (dot3_nn K O.toCone _)) l
    have m1 := le_mul_right' K O.toCone hH (O.nn_mul _ _ (RatModel.nn_cast K O.toCone 135) nZ)
    have m2 := le_mul_nn K O.toCone (K.mul ι ι) _ _ (O.nn_sq ι) m1
    exact le_mul_nn K O.toCone _ _ _ (O.nn_add _ _ (RatModel.nn_one' K O.toCone) (RatModel.nn_one' K O.toCone))
      (le_trans' K O.toCone _ _ _ fu m2)

end Gen

end ForceDiff

#print axioms ForceDiff.a_split
#print axioms ForceDiff.diff_eq
#print axioms ForceDiff.force_diff

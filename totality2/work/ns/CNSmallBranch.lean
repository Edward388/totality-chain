/-
  ns/CNSmallBranch.lean — T37 goal s6g (CN small data, piece 5): a truncation-uniform small-data theorem for the
  projected Crank–Nicolson Fourier–Galerkin scheme of 3D Navier–Stokes on integer modes, with the smallness
  condition on the initial enstrophy only, along the small solution branch of the implicit step.
  Branch hypothesis: Z(a_{t+1}) ≤ 3 Z(a_t) (the implicit step is solved on the branch continuing a_t).
    zpar_le          Z(a' + a) ≤ 2Z(a') + 2Z(a)
    cn_small_branch  135ι²·8Z(a_0) ≤ ν²  ⇒  Z(a_t) ≤ Z(a_0) for all t

  Lean 4 core plus ns/CNSmallData. Proofs by hand.
-/
import ns.CNSmallData

namespace CNSmallBranch
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge FourierGalerkin GalerkinForce ForceBound ForceSob
  ModeCount CubeCount ForceUniform NormCompare EnstStep EnstGlobal EnstGalerkin LerayProj PlanarCN CNYoung CNSmall
  CNSmallData

section Ord
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}
variable (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one) (h10 : K.one ≠ K.zero)

theorem zpar_le (l : List I) (kz : I → TriadSparse.Mode) (b b' : I → V3 R) :
    Le K O.toCone (Zv K l kz (fun p => add3 K (b' p) (b p)))
      (K.add (K.add (Zv K l kz b') (Zv K l kz b')) (K.add (Zv K l kz b) (Zv K l kz b))) := by
  have t := lsum_le2 K O.toCone (fun r => K.mul (wt K kz r) (dot3 K (add3 K (b' r) (b r)) (add3 K (b' r) (b r))))
    (fun r => K.add (K.add (K.mul (wt K kz r) (dot3 K (b' r) (b' r))) (K.mul (wt K kz r) (dot3 K (b' r) (b' r))))
      (K.add (K.mul (wt K kz r) (dot3 K (b r) (b r))) (K.mul (wt K kz r) (dot3 K (b r) (b r)))))
    (fun r => by
      have q := le_mul_nn K O.toCone (wt K kz r) _ _ (d3nn K O.toCone (kv K kz r)) (par_le K O.toCone (b' r) (b r))
      have e : K.mul (wt K kz r) (K.add (K.add (dot3 K (b' r) (b' r)) (dot3 K (b' r) (b' r)))
          (K.add (dot3 K (b r) (b r)) (dot3 K (b r) (b r))))
          = K.add (K.add (K.mul (wt K kz r) (dot3 K (b' r) (b' r))) (K.mul (wt K kz r) (dot3 K (b' r) (b' r))))
            (K.add (K.mul (wt K kz r) (dot3 K (b r) (b r))) (K.mul (wt K kz r) (dot3 K (b r) (b r)))) := by
        generalize wt K kz r = c
        generalize dot3 K (b' r) (b' r) = x
        generalize dot3 K (b r) (b r) = y
        lib_ring
      rw [e] at q
      exact q) l
  rw [lsum_add, lsum_add, lsum_add] at t
  exact t

include mul_inv h10 in
/-- **Truncation-uniform small-data theorem for the 3D CN scheme on the small branch.** -/
theorem cn_small_branch (l : List I) (kz : I → TriadSparse.Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (M : Nat) (hM : ∀ p, p ∈ l → nrm (kz p) ≤ M + 1)
    (ι h ν : R) (hh : O.nn h) (hν : O.nn ν) (hν2 : K.add ν ν ≠ K.zero) (κ : I → R) (a : Nat → I → V3 R)
    (hκ : ∀ r, K.mul (dot3 K (kv K kz r) (kv K kz r)) (κ r) = K.one) (hκn : ∀ r, O.nn (κ r))
    (st : ∀ t r, StepV K h ν (wt K kz r) (a (t + 1) r) (a t r) (proj K (κ r) (kv K kz r)
      (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (fun p => add3 K (a (t + 1) p) (a t p))
        (fun p => add3 K (a (t + 1) p) (a t p)) r)))
    (br : ∀ t, Le K O.toCone (Zv K l kz (a (t + 1)))
      (K.add (K.add (Zv K l kz (a t)) (Zv K l kz (a t))) (Zv K l kz (a t))))
    (small0 : Le K O.toCone (K.mul (K.mul (castN K 135) (K.mul ι ι))
      (K.add (K.add (K.add (Zv K l kz (a 0)) (Zv K l kz (a 0))) (K.add (Zv K l kz (a 0)) (Zv K l kz (a 0))))
        (K.add (K.add (Zv K l kz (a 0)) (Zv K l kz (a 0))) (K.add (Zv K l kz (a 0)) (Zv K l kz (a 0))))))
      (K.mul ν ν)) :
    ∀ t, Le K O.toCone (Zv K l kz (a t)) (Zv K l kz (a 0))
  | 0 => le_refl' K O.toCone _
  | t + 1 => by
    have ih := cn_small_branch l kz hd h1 M hM ι h ν hh hν hν2 κ a hκ hκn st br small0 t
    have b3 : Le K O.toCone (Zv K l kz (a (t + 1)))
        (K.add (K.add (Zv K l kz (a 0)) (Zv K l kz (a 0))) (Zv K l kz (a 0))) :=
      le_trans' K O.toCone _ _ _ (br t) (le_add' K O.toCone _ _ _ _ (le_add' K O.toCone _ _ _ _ ih ih) ih)
    have zs := le_trans' K O.toCone _ _ _ (zpar_le K O l kz (a t) (a (t + 1)))
      (le_add' K O.toCone _ _ _ _ (le_add' K O.toCone _ _ _ _ b3 b3) (le_add' K O.toCone _ _ _ _ ih ih))
    have e8 : K.add (K.add (K.add (K.add (Zv K l kz (a 0)) (Zv K l kz (a 0))) (Zv K l kz (a 0)))
          (K.add (K.add (Zv K l kz (a 0)) (Zv K l kz (a 0))) (Zv K l kz (a 0))))
          (K.add (Zv K l kz (a 0)) (Zv K l kz (a 0)))
        = K.add (K.add (K.add (Zv K l kz (a 0)) (Zv K l kz (a 0))) (K.add (Zv K l kz (a 0)) (Zv K l kz (a 0))))
          (K.add (K.add (Zv K l kz (a 0)) (Zv K l kz (a 0))) (K.add (Zv K l kz (a 0)) (Zv K l kz (a 0)))) := by
      generalize Zv K l kz (a 0) = z
      lib_ring
    rw [e8] at zs
    have cn : O.nn (K.mul (castN K 135) (K.mul ι ι)) := O.nn_mul _ _ (RatModel.nn_cast K O.toCone 135) (O.nn_sq ι)
    have sm := le_trans' K O.toCone _ _ _ (le_mul_nn K O.toCone _ _ _ cn zs) small0
    exact le_trans' K O.toCone _ _ _
      (le_of_mul_le K O (K.add ν ν) _ _ (O.nn_add _ _ hν hν) hν2
        (cn_small K O inv mul_inv h10 l kz hd h1 M hM ι h ν hh κ (a t) (a (t + 1)) hκ hκn (st t) sm)) ih

end Ord
end CNSmallBranch

#print axioms CNSmallBranch.zpar_le
#print axioms CNSmallBranch.cn_small_branch

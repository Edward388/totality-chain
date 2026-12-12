/-
  ns/ZStep.lean — T37 map step 2½D-H1 (piece -4b): one Crank–Nicolson step of θ = a_z in the ratio form of
  ns/ZGron, uniformly in the truncation:
      (2ν − 2G) Σ w θ'² ≤ (2ν + 2G) Σ w θ²,
      G = h·ι²·(Z(hz s) + A(hz s)/(Kc+2)²)·(108(Kc+1) + 108(Kc+2)),   s = a' + a,
  from ZH1Step.z_h1_step, ZPar.z_par (Σ w|zf s|² ≤ 2Σwθ'² + 2Σwθ²) and ZGron.shift. Only the planar flow hz s
  enters G.
    absorb, z_step
  Lean 4 core plus ns/ZH1Step, ns/ZPar, ns/ZGron, ns/LatticeSum. Proofs by hand.
-/
import ns.ZH1Step
import ns.ZPar
import ns.ZGron
import ns.LatticeSum

namespace ZStep
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge FourierGalerkin GalerkinForce ForceBound ForceSob
  ModeCount CubeCount ForceUniform NormCompare EnstGalerkin ForceTwoScale ForceSobW CastZAdd WeightH2 LatticeSum
  LatticeBound LatticeStep LatticeStep2 LatticeSum2 LatticeBound2 LatticeTail4

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}
variable (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one) (h10 : K.one ≠ K.zero)

/-- **Absorb the vertical mass of s.** -/
theorem absorb (c E h ι P C S Z Z' : R) (hE : O.nn E) (hh : O.nn h) (hP : O.nn P) (hC : O.nn C)
    (H1 : Le K O.toCone (K.add (K.mul c Z') E) (K.add (K.mul c Z) (K.mul h (K.mul (K.mul ι ι) (K.mul P (K.mul C S))))))
    (H2 : Le K O.toCone S (K.add (K.mul (K.add K.one K.one) Z') (K.mul (K.add K.one K.one) Z))) :
    Le K O.toCone
      (K.mul (K.add c (K.neg (K.add (K.mul h (K.mul (K.mul ι ι) (K.mul P C))) (K.mul h (K.mul (K.mul ι ι) (K.mul P C)))))) Z')
      (K.mul (K.add c (K.add (K.mul h (K.mul (K.mul ι ι) (K.mul P C))) (K.mul h (K.mul (K.mul ι ι) (K.mul P C))))) Z) := by
  have hG : O.nn (K.mul h (K.mul (K.mul ι ι) (K.mul P C))) :=
    O.nn_mul _ _ hh (O.nn_mul _ _ (O.nn_sq ι) (O.nn_mul _ _ hP hC))
  have m := le_mul_nn K O.toCone _ _ _ hG H2
  have e1 : K.mul h (K.mul (K.mul ι ι) (K.mul P (K.mul C S))) = K.mul (K.mul h (K.mul (K.mul ι ι) (K.mul P C))) S := by
    lib_ring
  rw [e1] at H1
  have t := le_trans' K O.toCone _ _ _ H1 (le_add' K O.toCone _ _ _ _ (le_refl' K O.toCone (K.mul c Z)) m)
  have e2 : K.mul (K.mul h (K.mul (K.mul ι ι) (K.mul P C)))
        (K.add (K.mul (K.add K.one K.one) Z') (K.mul (K.add K.one K.one) Z))
      = K.mul (K.add (K.mul h (K.mul (K.mul ι ι) (K.mul P C))) (K.mul h (K.mul (K.mul ι ι) (K.mul P C)))) (K.add Z' Z) := by
    lib_ring
  rw [e2] at t
  exact ZGron.shift K O c _ Z Z' E hE t

include mul_inv h10 in
/-- **One step of θ in ratio form.** -/
theorem z_step (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (ι h ν : R) (hh : O.nn h) (κ : I → R) (a a' : I → V3 R) (Kc M : Nat)
    (hKM : Kc + 1 ≤ M) (hM : ∀ p, p ∈ l → nrm (kz p) ≤ M + 1) (hk : ∀ q, (kv K kz q).z = K.zero)
    (st : ∀ r, PlanarCN.StepV K h ν (wt K kz r) (a' r) (a r)
      (LerayProj.proj K (κ r) (kv K kz r) (Nl K l (TriadSparse.delta K kz) ι (kv K kz)
        (fun p => add3 K (a' p) (a p)) (fun p => add3 K (a' p) (a p)) r))) :
    let P := K.add (lsum K (fun p => K.mul (wt K kz p)
                (dot3 K (NlHoriz.hz K (fun p => add3 K (a' p) (a p)) p) (NlHoriz.hz K (fun p => add3 K (a' p) (a p)) p))) l)
              (K.mul (K.mul (iv K inv (Kc + 2)) (iv K inv (Kc + 2)))
                (lsum K (fun p => K.mul (K.mul (wt K kz p) (wt K kz p))
                  (dot3 K (NlHoriz.hz K (fun p => add3 K (a' p) (a p)) p) (NlHoriz.hz K (fun p => add3 K (a' p) (a p)) p))) l))
    let C := K.add (K.mul (castN K 108) (castN K (Kc + 1))) (K.mul (castN K 108) (castN K (Kc + 2)))
    let G := K.mul h (K.mul (K.mul ι ι) (K.mul P C))
    Le K O.toCone
      (K.mul (K.add (K.add ν ν) (K.neg (K.add G G))) (lsum K (fun r => K.mul (wt K kz r) (K.mul (a' r).z (a' r).z)) l))
      (K.mul (K.add (K.add ν ν) (K.add G G)) (lsum K (fun r => K.mul (wt K kz r) (K.mul (a r).z (a r).z)) l)) := by
  intro P C G
  have hw : ∀ p, O.nn (wt K kz p) := fun p => dot3_nn K O.toCone _
  have H1 := ZH1Step.z_h1_step K O inv mul_inv h10 l kz hd h1 ι h ν hh κ a a' Kc M hKM hM hk st
  have H2 := ZPar.z_par K O.toCone (wt K kz) hw a a' l
  have hE : O.nn (K.mul (K.mul h (K.mul ν ν)) (lsum K (fun r => K.mul (wt K kz r)
      (K.mul (wt K kz r) (K.mul (K.add (a' r).z (a r).z) (K.add (a' r).z (a r).z)))) l)) :=
    O.nn_mul _ _ (O.nn_mul _ _ hh (O.nn_sq ν))
      (ForceBound.lsum_nn K O.toCone _ (fun r => O.nn_mul _ _ (hw r) (O.nn_mul _ _ (hw r) (O.nn_sq _))) l)
  have hP : O.nn P :=
    O.nn_add _ _ (ForceBound.lsum_nn K O.toCone _ (fun p => O.nn_mul _ _ (hw p) (dot3_nn K O.toCone _)) l)
      (O.nn_mul _ _ (O.nn_sq _)
        (ForceBound.lsum_nn K O.toCone _ (fun p => O.nn_mul _ _ (O.nn_sq _) (dot3_nn K O.toCone _)) l))
  have hC : O.nn C :=
    O.nn_add _ _ (O.nn_mul _ _ (RatModel.nn_cast K O.toCone 108) (RatModel.nn_cast K O.toCone (Kc + 1)))
      (O.nn_mul _ _ (RatModel.nn_cast K O.toCone 108) (RatModel.nn_cast K O.toCone (Kc + 2)))
  exact absorb K O (K.add ν ν) _ h ι P C _ _ _ hE hh hP hC H1 H2

end Gen
end ZStep

#print axioms ZStep.absorb
#print axioms ZStep.z_step

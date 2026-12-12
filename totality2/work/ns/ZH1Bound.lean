/-
  ns/ZH1Bound.lean — T37 map step 2½D-H1 (piece -4d): over T Crank–Nicolson steps of the 3D Galerkin scheme with
  integer modes of zero vertical part, the weighted vertical mass Z_t = Σ w θ_t², θ = a_z, obeys
      Π_{t<T} (2ν − 2G_t) · Z_T ≤ Π_{t<T} (2ν + 2G_t) · Z_0,
  G_t = h·ι²·(Z(hz s_t) + A(hz s_t)/(Kc+2)²)·(108(Kc+1) + 108(Kc+2)),  s_t = a_{t+1} + a_t,
  whenever 2G_t ≤ 2ν. Only the planar flow enters G_t, uniformly in the truncation.
    Gz, Zz, z_h1_bound
  Lean 4 core plus ns/ZStep. Proofs by hand.
-/
import ns.ZStep

namespace ZH1Bound
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge FourierGalerkin GalerkinForce ForceBound ForceSob
  ModeCount CubeCount ForceUniform NormCompare EnstGalerkin ForceTwoScale ForceSobW CastZAdd WeightH2 LatticeSum
  LatticeBound LatticeStep LatticeStep2 LatticeSum2 LatticeBound2 LatticeTail4

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}
variable (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one) (h10 : K.one ≠ K.zero)

/-- The rate G of one step, from the planar part of s. -/
def Gz (l : List I) (kz : I → Mode) (ι h : R) (Kc : Nat) (s : I → V3 R) : R :=
  K.mul h (K.mul (K.mul ι ι)
    (K.mul (K.add (lsum K (fun p => K.mul (wt K kz p) (dot3 K (NlHoriz.hz K s p) (NlHoriz.hz K s p))) l)
        (K.mul (K.mul (iv K inv (Kc + 2)) (iv K inv (Kc + 2)))
          (lsum K (fun p => K.mul (K.mul (wt K kz p) (wt K kz p)) (dot3 K (NlHoriz.hz K s p) (NlHoriz.hz K s p))) l)))
      (K.add (K.mul (castN K 108) (castN K (Kc + 1))) (K.mul (castN K 108) (castN K (Kc + 2))))))

/-- The weighted vertical mass. -/
def Zz (l : List I) (kz : I → Mode) (b : I → V3 R) : R := lsum K (fun r => K.mul (wt K kz r) (K.mul (b r).z (b r).z)) l

include mul_inv h10 in
/-- **H¹ bound of the vertical component over T steps.** -/
theorem z_h1_bound (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (ι h ν : R) (hh : O.nn h) (κ : I → R) (a : Nat → I → V3 R) (Kc M : Nat)
    (hKM : Kc + 1 ≤ M) (hM : ∀ p, p ∈ l → nrm (kz p) ≤ M + 1) (hk : ∀ q, (kv K kz q).z = K.zero)
    (st : ∀ t r, PlanarCN.StepV K h ν (wt K kz r) (a (t + 1) r) (a t r)
      (LerayProj.proj K (κ r) (kv K kz r) (Nl K l (TriadSparse.delta K kz) ι (kv K kz)
        (fun p => add3 K (a (t + 1) p) (a t p)) (fun p => add3 K (a (t + 1) p) (a t p)) r)))
    (hsmall : ∀ t, O.nn (K.add (K.add ν ν) (K.neg (K.add (Gz K inv l kz ι h Kc (fun p => add3 K (a (t + 1) p) (a t p)))
      (Gz K inv l kz ι h Kc (fun p => add3 K (a (t + 1) p) (a t p))))))) (T : Nat) :
    Le K O.toCone
      (K.mul (EnstGronwall.prodN K (fun t => K.add (K.add ν ν) (K.neg (K.add (Gz K inv l kz ι h Kc (fun p => add3 K (a (t + 1) p) (a t p)))
        (Gz K inv l kz ι h Kc (fun p => add3 K (a (t + 1) p) (a t p)))))) T) (Zz K l kz (a T)))
      (K.mul (EnstGronwall.prodN K (fun t => K.add (K.add ν ν) (K.add (Gz K inv l kz ι h Kc (fun p => add3 K (a (t + 1) p) (a t p)))
        (Gz K inv l kz ι h Kc (fun p => add3 K (a (t + 1) p) (a t p))))) T) (Zz K l kz (a 0))) := by
  have hw : ∀ p, O.nn (wt K kz p) := fun p => dot3_nn K O.toCone _
  have hG : ∀ t, O.nn (Gz K inv l kz ι h Kc (fun p => add3 K (a (t + 1) p) (a t p))) := fun t =>
    O.nn_mul _ _ hh (O.nn_mul _ _ (O.nn_sq ι) (O.nn_mul _ _
      (O.nn_add _ _ (ForceBound.lsum_nn K O.toCone _ (fun p => O.nn_mul _ _ (hw p) (dot3_nn K O.toCone _)) l)
        (O.nn_mul _ _ (O.nn_sq _)
          (ForceBound.lsum_nn K O.toCone _ (fun p => O.nn_mul _ _ (O.nn_sq _) (dot3_nn K O.toCone _)) l)))
      (O.nn_add _ _ (O.nn_mul _ _ (RatModel.nn_cast K O.toCone 108) (RatModel.nn_cast K O.toCone (Kc + 1)))
        (O.nn_mul _ _ (RatModel.nn_cast K O.toCone 108) (RatModel.nn_cast K O.toCone (Kc + 2))))))
  have hν : O.nn (K.add ν ν) := by
    have e : K.add ν ν = K.add (K.add (K.add ν ν) (K.neg (K.add (Gz K inv l kz ι h Kc (fun p => add3 K (a 1 p) (a 0 p)))
        (Gz K inv l kz ι h Kc (fun p => add3 K (a 1 p) (a 0 p))))))
        (K.add (Gz K inv l kz ι h Kc (fun p => add3 K (a 1 p) (a 0 p))) (Gz K inv l kz ι h Kc (fun p => add3 K (a 1 p) (a 0 p)))) := by
      generalize Gz K inv l kz ι h Kc (fun p => add3 K (a 1 p) (a 0 p)) = g
      lib_ring
    rw [e]
    exact O.nn_add _ _ (hsmall 0) (O.nn_add _ _ (hG 0) (hG 0))
  exact ZGron.ratio_gronwall K O _ _ (fun t => Zz K l kz (a t)) hsmall
    (fun t => O.nn_add _ _ hν (O.nn_add _ _ (hG t) (hG t)))
    (fun t => ZStep.z_step K O inv mul_inv h10 l kz hd h1 ι h ν hh κ (a t) (a (t + 1)) Kc M hKM hM hk (st t)) T

end Gen
end ZH1Bound

#print axioms ZH1Bound.z_h1_bound

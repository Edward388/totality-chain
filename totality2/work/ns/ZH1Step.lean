/-
  ns/ZH1Step.lean — T37 map step 2½D-H1 (piece -3d): one Crank–Nicolson step of θ = a_z in H¹, for integer
  modes with zero vertical part, over an ordered field, uniformly in the truncation:
      2ν Σ w θ'² + hν² Σ w² (θ' + θ)²
        ≤ 2ν Σ w θ² + h·ι²·(Z(hz s) + A(hz s)/(Kc+2)²)·((108(Kc+1) + 108(Kc+2))·Σ w|zf s|²),
  s = a' + a. Assembled from ZYoung.z_young (Young form of the weighted CN identity), ZForce.fz_le (the vertical
  force is the force of the horizontal flow on θ) and ForceAgmon.force_agmon (u = hz s, v = zf s). Only the planar
  flow hz s enters the rate; Σ w|zf s|² = Σ w (θ' + θ)².
    add_mul_le, z_h1_step
  Lean 4 core plus ns/ZYoung, ns/ZForce, ns/ForceAgmon. Proofs by hand.
-/
import ns.ZYoung
import ns.ZForce
import ns.ForceAgmon

namespace ZH1Step
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge FourierGalerkin GalerkinForce ForceBound ForceSob
  ModeCount CubeCount ForceUniform NormCompare EnstGalerkin ForceTwoScale ForceSobW CastZAdd WeightH2 LatticeSum
  LatticeBound LatticeStep LatticeStep2 LatticeSum2 LatticeBound2 LatticeTail4

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}
variable (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one) (h10 : K.one ≠ K.zero)

theorem add_mul_le (c h X Y : R) (hh : O.nn h) (H : Le K O.toCone X Y) :
    Le K O.toCone (K.add c (K.mul h X)) (K.add c (K.mul h Y)) :=
  match H with
  | ⟨d, hd, e⟩ => ⟨K.mul h d, O.nn_mul _ _ hh hd, by
      rw [← e]
      lib_ring⟩

include mul_inv h10 in
/-- **H¹ step of the vertical component.** -/
theorem z_h1_step (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (ι h ν : R) (hh : O.nn h) (κ : I → R) (a a' : I → V3 R) (Kc M : Nat)
    (hKM : Kc + 1 ≤ M) (hM : ∀ p, p ∈ l → nrm (kz p) ≤ M + 1) (hk : ∀ q, (kv K kz q).z = K.zero)
    (st : ∀ r, PlanarCN.StepV K h ν (wt K kz r) (a' r) (a r)
      (LerayProj.proj K (κ r) (kv K kz r) (Nl K l (TriadSparse.delta K kz) ι (kv K kz)
        (fun p => add3 K (a' p) (a p)) (fun p => add3 K (a' p) (a p)) r))) :
    Le K O.toCone
      (K.add (K.mul (K.add ν ν) (lsum K (fun r => K.mul (wt K kz r) (K.mul (a' r).z (a' r).z)) l))
        (K.mul (K.mul h (K.mul ν ν)) (lsum K (fun r => K.mul (wt K kz r)
          (K.mul (wt K kz r) (K.mul (K.add (a' r).z (a r).z) (K.add (a' r).z (a r).z)))) l)))
      (K.add (K.mul (K.add ν ν) (lsum K (fun r => K.mul (wt K kz r) (K.mul (a r).z (a r).z)) l))
        (K.mul h (K.mul (K.mul ι ι)
          (K.mul (K.add (lsum K (fun p => K.mul (wt K kz p)
                (dot3 K (NlHoriz.hz K (fun p => add3 K (a' p) (a p)) p) (NlHoriz.hz K (fun p => add3 K (a' p) (a p)) p))) l)
              (K.mul (K.mul (iv K inv (Kc + 2)) (iv K inv (Kc + 2)))
                (lsum K (fun p => K.mul (K.mul (wt K kz p) (wt K kz p))
                  (dot3 K (NlHoriz.hz K (fun p => add3 K (a' p) (a p)) p) (NlHoriz.hz K (fun p => add3 K (a' p) (a p)) p))) l)))
            (K.mul (K.add (K.mul (castN K 108) (castN K (Kc + 1))) (K.mul (castN K 108) (castN K (Kc + 2))))
              (lsum K (fun q => K.mul (wt K kz q)
                (dot3 K (PassiveZ.zf K (fun p => add3 K (a' p) (a p)) q) (PassiveZ.zf K (fun p => add3 K (a' p) (a p)) q))) l)))))) := by
  have y := ZYoung.z_young K O.toCone (wt K kz) h ν hh a a' _ st l
  have f := ZForce.fz_le K O.toCone l (TriadSparse.delta K kz) ι (kv K kz) (fun p => add3 K (a' p) (a p)) κ hk
  have g := ForceAgmon.force_agmon K O inv mul_inv h10 l kz hd h1 ι (NlHoriz.hz K (fun p => add3 K (a' p) (a p)))
    (PassiveZ.zf K (fun p => add3 K (a' p) (a p))) Kc M hKM hM
  exact le_trans' K O.toCone _ _ _ y (add_mul_le K O _ h _ _ hh (le_trans' K O.toCone _ _ _ f g))

end Gen
end ZH1Step

#print axioms ZH1Step.add_mul_le
#print axioms ZH1Step.z_h1_step

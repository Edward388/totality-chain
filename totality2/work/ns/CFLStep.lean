/-
  ns/CFLStep.lean — T37 cycle 1217 (goal G775b): the CFL energy step of the implicit-viscosity Galerkin scheme for a
  fixed truncation |k|_∞ ≤ M + 1 and arbitrary data, over an ordered field. With c_M = 3(M+1)²:
    wt_le      w_r ≤ c_M on the modes;  A ≤ c_M·Z,  Z ≤ c_M·E
    cfl_step   if E(a) ≤ E*, the force is energy-neutral at a and Σ|N|² ≤ Σ|Nl(a,a)|², then
               E(a') + 2hν·Z(a') ≤ E(a) + β·Z(a),   β = h²·(3ι²·135·c_M²·E* + 2ν²·c_M)
  (EnergyStep, ForceUniform with NormCompare.nrm4_le). With CFLEnergy.cfl_energy (c = hν, condition β ≤ hν, i.e.
  h·(3ι²·135·c_M²E* + 2ν²c_M) ≤ ν): a global energy bound for every initial datum.

  Lean 4 core plus ns/EnergyStep, ns/ForceUniform, ns/WeightH2, ns/NormCompare, ns/EnstGalerkin, ns/TruncRate.
-/
import ns.EnergyStep
import ns.WeightH2
import ns.EnstGalerkin
import ns.TruncRate

namespace CFLStep
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge FourierGalerkin GalerkinForce ForceBound ForceSob
  ModeCount CubeCount ForceUniform NormCompare EnstStep EnstGalerkin EnstDiff WeightH2 EnergyStep

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}
variable (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one) (h10 : K.one ≠ K.zero)

def cM (M : Nat) : R := K.add (K.add (K.mul (castN K (M + 1)) (castN K (M + 1))) (K.mul (castN K (M + 1)) (castN K (M + 1))))
  (K.mul (castN K (M + 1)) (castN K (M + 1)))

theorem cM_nn (M : Nat) : O.nn (cM K M) :=
  O.nn_add _ _ (O.nn_add _ _ (O.nn_sq _) (O.nn_sq _)) (O.nn_sq _)

theorem lsum_le_mem (f g : I → R) : ∀ l : List I, (∀ r, r ∈ l → Le K O.toCone (f r) (g r)) → Le K O.toCone (lsum K f l) (lsum K g l)
  | [], _ => le_refl' K O.toCone _
  | x :: l, h => le_add' K O.toCone _ _ _ _ (h x (List.Mem.head _)) (lsum_le_mem f g l (fun r hr => h r (List.Mem.tail _ hr)))

theorem wt_le (kz : I → Mode) (M : Nat) (r : I) (h : nrm (kz r) ≤ M + 1) : Le K O.toCone (wt K kz r) (cM K M) := by
  have d := dot_le_3nrm K O (kz r)
  have c := RatModel.cast_mono K O.toCone _ _ h
  have s := EnstLocal.sq_mono K O _ _ (RatModel.nn_cast K O.toCone _) (RatModel.nn_cast K O.toCone _) c
  exact le_trans' K O.toCone _ _ _ d (le_add' K O.toCone _ _ _ _ (le_add' K O.toCone _ _ _ _ s s) s)

theorem A_le_Z (l : List I) (kz : I → Mode) (M : Nat) (hM : ∀ p, p ∈ l → nrm (kz p) ≤ M + 1) (a : I → V3 R) :
    Le K O.toCone (lsum K (fun r => K.mul (K.mul (wt K kz r) (wt K kz r)) (dot3 K (a r) (a r))) l)
      (K.mul (cM K M) (lsum K (fun r => K.mul (wt K kz r) (dot3 K (a r) (a r))) l)) := by
  rw [← lsum_mul_left]
  apply lsum_le_mem K O
  intro r hr
  have hwr : O.nn (wt K kz r) := dot3_nn K O.toCone _
  have m := ForceSob.le_mul_right' K O.toCone (wt_le K O kz M r (hM r hr)) (O.nn_mul _ _ hwr (dot3_nn K O.toCone (a r)))
  exact le_trans' K O.toCone _ _ _ ⟨K.zero, O.nn_zero, by lib_ring⟩ (le_trans' K O.toCone _ _ _ m ⟨K.zero, O.nn_zero, by lib_ring⟩)

theorem Z_le_E (l : List I) (kz : I → Mode) (M : Nat) (hM : ∀ p, p ∈ l → nrm (kz p) ≤ M + 1) (a : I → V3 R) :
    Le K O.toCone (lsum K (fun r => K.mul (wt K kz r) (dot3 K (a r) (a r))) l)
      (K.mul (cM K M) (lsum K (fun r => dot3 K (a r) (a r)) l)) := by
  rw [← lsum_mul_left]
  apply lsum_le_mem K O
  intro r hr
  exact ForceSob.le_mul_right' K O.toCone (wt_le K O kz M r (hM r hr)) (dot3_nn K O.toCone (a r))

include mul_inv h10 in
theorem cfl_step (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (M : Nat) (hM : ∀ p, p ∈ l → nrm (kz p) ≤ M + 1)
    (ι h ν Es : R) (hh : O.nn h) (hν : O.nn ν) (a' a N : I → V3 R)
    (hs : ∀ r, Step K h ν (wt K kz r) (a' r) (a r) (N r))
    (hneut : lsum K (fun r => dot3 K (N r) (a r)) l = K.zero)
    (hP : Le K O.toCone (lsum K (fun r => dot3 K (N r) (N r)) l)
      (lsum K (fun r => dot3 K (Nl K l (TriadSparse.delta K kz) ι (kv K kz) a a r) (Nl K l (TriadSparse.delta K kz) ι (kv K kz) a a r)) l))
    (hE : Le K O.toCone (lsum K (fun r => dot3 K (a r) (a r)) l) Es) :
    Le K O.toCone (K.add (lsum K (fun r => dot3 K (a' r) (a' r)) l) (K.mul (K.add (K.mul h ν) (K.mul h ν)) (lsum K (fun r => K.mul (wt K kz r) (dot3 K (a' r) (a' r))) l)))
      (K.add (lsum K (fun r => dot3 K (a r) (a r)) l)
        (K.mul (K.mul (K.mul h h) (K.add (K.mul (K.add (K.add K.one K.one) K.one) (K.mul (K.mul ι ι) (K.mul (castN K 135) (K.mul (K.mul (cM K M) (cM K M)) Es))))
          (K.mul (K.add K.one K.one) (K.mul (K.mul ν ν) (cM K M))))) (lsum K (fun r => K.mul (wt K kz r) (dot3 K (a r) (a r))) l))) := by
  have hw : ∀ r, O.nn (wt K kz r) := fun r => dot3_nn K O.toCone _
  have es := energy_step K O.toCone l h ν hh hν (wt K kz) hw a' a N hs hneut
  have fu := force_uniform K O inv mul_inv h10 l kz hd h1 M hM ι (kv K kz) a a
  have hH := lsum_le K O.toCone _ _ (fun p => le_mul_right' K O.toCone (nrm4_le K O.toCone (kz p)) (dot3_nn K O.toCone (a p))) l
  have hA := A_le_Z K O l kz M hM a
  have hZ := Z_le_E K O l kz M hM a
  have nZ : O.nn (lsum K (fun r => K.mul (wt K kz r) (dot3 K (a r) (a r))) l) :=
    lsum_nn K O.toCone _ (fun r => O.nn_mul _ _ (hw r) (dot3_nn K O.toCone _)) l
  have nA : O.nn (lsum K (fun r => K.mul (K.mul (wt K kz r) (wt K kz r)) (dot3 K (a r) (a r))) l) :=
    lsum_nn K O.toCone _ (fun r => O.nn_mul _ _ (O.nn_sq _) (dot3_nn K O.toCone _)) l
  have ncM := cM_nn K O M
  -- Σ|N|² ≤ ι²·A·(135·Z) ≤ ι²·(c_M Z)·(135·c_M E*)
  have hZE : Le K O.toCone (lsum K (fun r => K.mul (wt K kz r) (dot3 K (a r) (a r))) l) (K.mul (cM K M) Es) :=
    le_trans' K O.toCone _ _ _ hZ (le_mul_nn K O.toCone _ _ _ ncM hE)
  have n1 : Le K O.toCone (lsum K (fun r => dot3 K (N r) (N r)) l)
      (K.mul (K.mul ι ι) (K.mul (K.mul (cM K M) (lsum K (fun r => K.mul (wt K kz r) (dot3 K (a r) (a r))) l)) (K.mul (castN K 135) (K.mul (cM K M) Es)))) := by
    refine le_trans' K O.toCone _ _ _ hP (le_trans' K O.toCone _ _ _ fu (le_mul_nn K O.toCone _ _ _ (O.nn_sq ι) ?_))
    exact TruncRate.mm K O _ _ _ _ (lsum_nn K O.toCone _ (fun p => O.nn_mul _ _ (O.nn_sq _) (dot3_nn K O.toCone _)) l)
      (O.nn_mul _ _ (RatModel.nn_cast K O.toCone 135) (O.nn_mul _ _ ncM (TruncRate.nn_of_le K O _ _ (lsum_nn K O.toCone _ (fun r => dot3_nn K O.toCone _) l) hE)))
      (le_trans' K O.toCone _ _ _ hH hA) (le_mul_nn K O.toCone _ _ _ (RatModel.nn_cast K O.toCone 135) hZE)
  have three : O.nn (K.add (K.add K.one K.one) K.one) := O.nn_add _ _ (O.nn_add _ _ (RatModel.nn_one' K O.toCone) (RatModel.nn_one' K O.toCone)) (RatModel.nn_one' K O.toCone)
  have two : O.nn (K.add K.one K.one) := O.nn_add _ _ (RatModel.nn_one' K O.toCone) (RatModel.nn_one' K O.toCone)
  have err := le_add' K O.toCone _ _ _ _ (le_mul_nn K O.toCone _ _ _ (O.nn_mul _ _ three (O.nn_sq h)) n1)
    (le_mul_nn K O.toCone _ _ _ (O.nn_mul _ _ two (O.nn_mul _ _ (O.nn_sq h) (O.nn_sq ν))) hA)
  refine le_trans' K O.toCone _ _ _ es (le_trans' K O.toCone _ _ _ (le_add' K O.toCone _ _ _ _ (le_refl' K O.toCone _) err) ⟨K.zero, O.nn_zero, ?_⟩)
  generalize lsum K (fun r => dot3 K (a r) (a r)) l = E
  generalize lsum K (fun r => K.mul (wt K kz r) (dot3 K (a r) (a r))) l = Z
  generalize cM K M = c
  generalize castN K 135 = d
  lib_ring

end Gen

end CFLStep

#print axioms CFLStep.cM_nn
#print axioms CFLStep.lsum_le_mem
#print axioms CFLStep.wt_le
#print axioms CFLStep.A_le_Z
#print axioms CFLStep.Z_le_E
#print axioms CFLStep.cfl_step

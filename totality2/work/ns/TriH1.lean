/-
  ns/TriH1.lean — T37 (goal G859c2-s4a): the H¹ bound of one projected run from the data — energy E_t ≤ E_0 + β·Z_0
  (CFLGlobal.cfl_global, dropping the nonnegative dissipation and β·Z_t terms; energy_le) and Z_t ≤ 3Y (ns/TriData),
  for every t, uniform in the truncation, over an Archimedean ordered field.
    energy_le, h1_global
  Lean 4 core plus ns/TriData.
-/
import ns.TriData

namespace TriH1
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge FourierGalerkin GalerkinForce ForceBound ModeCount CubeCount
  ForceUniform NormCompare EnstGalerkin LatticeSum AsumCubic EnstStep EnstGlobal BadCount

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}
variable (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one) (h10 : K.one ≠ K.zero)

include mul_inv h10 in
/-- **Energy: E_n ≤ E_0 + β·Z_0 for every n.** -/
theorem energy_le (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (M : Nat) (hM : ∀ p, p ∈ l → nrm (kz p) ≤ M + 1)
    (ι h ν Es : R) (hh : O.nn h) (hν : O.nn ν) (hEs : O.nn Es) (a N : Nat → I → V3 R)
    (hs : ∀ t r, Step K h ν (wt K kz r) (a (t + 1) r) (a t r) (N t r))
    (hneut : ∀ t, lsum K (fun r => dot3 K (N t r) (a t r)) l = K.zero)
    (hP : ∀ t, Le K O.toCone (lsum K (fun r => dot3 K (N t r) (N t r)) l)
      (lsum K (fun r => dot3 K (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (a t) (a t) r)
        (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (a t) (a t) r)) l))
    (hcfl : Le K O.toCone (CFLGlobal.beta K M ι h ν Es) (K.mul h ν))
    (h0 : Le K O.toCone (K.add (lsum K (fun r => dot3 K (a 0 r) (a 0 r)) l)
      (K.mul (CFLGlobal.beta K M ι h ν Es) (lsum K (fun r => K.mul (wt K kz r) (dot3 K (a 0 r) (a 0 r))) l))) Es)
    (n : Nat) :
    Le K O.toCone (lsum K (fun r => dot3 K (a n r) (a n r)) l)
      (K.add (lsum K (fun r => dot3 K (a 0 r) (a 0 r)) l)
        (K.mul (CFLGlobal.beta K M ι h ν Es) (lsum K (fun r => K.mul (wt K kz r) (dot3 K (a 0 r) (a 0 r))) l))) := by
  have g := CFLGlobal.cfl_global K O inv mul_inv h10 l kz hd h1 M hM ι h ν Es hh hν hEs a N hs hneut hP hcfl h0 n
  have hw : ∀ r, O.nn (wt K kz r) := fun r => dot3_nn K O.toCone _
  have hb : O.nn (CFLGlobal.beta K M ι h ν Es) := by
    have three : O.nn (K.add (K.add K.one K.one) K.one) :=
      O.nn_add _ _ (O.nn_add _ _ (RatModel.nn_one' K O.toCone) (RatModel.nn_one' K O.toCone)) (RatModel.nn_one' K O.toCone)
    have two : O.nn (K.add K.one K.one) := O.nn_add _ _ (RatModel.nn_one' K O.toCone) (RatModel.nn_one' K O.toCone)
    have nc := CFLStep.cM_nn K O M
    exact O.nn_mul _ _ (O.nn_sq h) (O.nn_add _ _ (O.nn_mul _ _ three (O.nn_mul _ _ (O.nn_sq ι)
      (O.nn_mul _ _ (RatModel.nn_cast K O.toCone 135) (O.nn_mul _ _ (O.nn_sq _) hEs))))
      (O.nn_mul _ _ two (O.nn_mul _ _ (O.nn_sq ν) nc)))
  have hZs : O.nn (sumN K (fun t => lsum K (fun r => K.mul (wt K kz r) (dot3 K (a (t + 1) r) (a (t + 1) r))) l) n) :=
    AsumZb.sum_nn K O _ (fun t => lsum_nn K O.toCone _ (fun r => O.nn_mul _ _ (hw r) (dot3_nn K O.toCone _)) l) n
  exact le_trans' K O.toCone _ _ _
    ⟨K.add (K.mul (K.mul h ν) (sumN K (fun t => lsum K (fun r => K.mul (wt K kz r) (dot3 K (a (t + 1) r) (a (t + 1) r))) l) n))
      (K.mul (CFLGlobal.beta K M ι h ν Es) (lsum K (fun r => K.mul (wt K kz r) (dot3 K (a n r) (a n r))) l)),
     O.nn_add _ _ (O.nn_mul _ _ (O.nn_mul _ _ hh hν) hZs)
       (O.nn_mul _ _ hb (lsum_nn K O.toCone _ (fun r => O.nn_mul _ _ (hw r) (dot3_nn K O.toCone _)) l)),
     by lib_ring⟩ g

include mul_inv h10 in
/-- **H¹ bound from the data: E_t ≤ E_0 + β·Z_0 and Z_t ≤ 3Y for every t.** -/
theorem h1_global (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (ι : R) (u N : Nat → I → V3 R) (M : Nat) (hM1 : 1 ≤ M)
    (hM : ∀ p, p ∈ l → nrm (kz p) ≤ M + 1) (h ν κ : R) (hh : O.nn h) (hν : O.nn ν)
    (hs : ∀ t r, Step K h ν (wt K kz r) (u (t + 1) r) (u t r) (N t r))
    (hP : ∀ t, Le K O.toCone (lsum K (fun r => dot3 K (N t r) (N t r)) l)
      (lsum K (fun r => dot3 K (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (u t) (u t) r)
        (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (u t) (u t) r)) l))
    (hcfl : Le K O.toCone (K.mul h (K.mul (K.add (K.add K.one K.one) K.one) (K.mul (castN K (M + 1)) (castN K (M + 1)))))
      κ) (hκ : O.nn κ)
    (Es Y : R) (hEs : O.nn Es) (hYn : O.nn Y) (hν0 : ν ≠ K.zero)
    (hκν : Le K O.toCone (K.mul κ ν) K.one)
    (hneut : ∀ t, lsum K (fun r => dot3 K (N t r) (u t r)) l = K.zero)
    (hcflE : Le K O.toCone (CFLGlobal.beta K M ι h ν Es) (K.mul h ν))
    (h0 : Le K O.toCone (K.add (lsum K (fun r => dot3 K (u 0 r) (u 0 r)) l)
        (K.mul (CFLGlobal.beta K M ι h ν Es) (lsum K (fun r => K.mul (wt K kz r) (dot3 K (u 0 r) (u 0 r))) l))) Es)
    (hhν0 : K.mul h ν ≠ K.zero)
    (harch : ∃ n, Le K O.toCone (K.add (lsum K (fun r => dot3 K (u 0 r) (u 0 r)) l)
        (K.mul (CFLGlobal.beta K M ι h ν Es) (lsum K (fun r => K.mul (wt K kz r) (dot3 K (u 0 r) (u 0 r))) l)))
      (K.mul (K.mul (K.mul h ν) (castN K n)) Y))
    (hY : Le K O.toCone (K.mul (K.mul (K.mul (K.add (K.add K.one K.one) K.one) (K.add (K.add K.one K.one) K.one)) (TriClose.Cf K ι)) (K.mul (K.add (lsum K (fun r => dot3 K (u 0 r) (u 0 r)) l)
        (K.mul (CFLGlobal.beta K M ι h ν Es) (lsum K (fun r => K.mul (wt K kz r) (dot3 K (u 0 r) (u 0 r))) l))) Y))
      (K.mul (K.mul ν ν) (K.mul ν ν)))
    (hc0 : K.mul (K.mul (K.add (K.mul ν ν) (K.mul ν ν)) (K.add K.one K.one)) ν ≠ K.zero)
    (hZ0 : Le K O.toCone (TriSum.Zf K l (wt K kz) u 0) Y) :
    ∀ t, Le K O.toCone (lsum K (fun r => dot3 K (u t r) (u t r)) l) (K.add (lsum K (fun r => dot3 K (u 0 r) (u 0 r)) l)
        (K.mul (CFLGlobal.beta K M ι h ν Es) (lsum K (fun r => K.mul (wt K kz r) (dot3 K (u 0 r) (u 0 r))) l))) ∧
      Le K O.toCone (TriSum.Zf K l (wt K kz) u t) (K.mul (K.add (K.add K.one K.one) K.one) Y) := fun t =>
  ⟨energy_le K O inv mul_inv h10 l kz hd h1 M hM ι h ν Es hh hν hEs u N hs hneut hP hcflE h0 t,
   TriData.data_global K O inv mul_inv h10 l kz hd h1 ι u N M hM1 hM h ν κ hh hν hs hP hcfl hκ Es Y hEs hYn hν0 hκν hneut hcflE h0 hhν0 harch hY hc0 hZ0 t⟩

end Gen

end TriH1

#print axioms TriH1.energy_le
#print axioms TriH1.h1_global

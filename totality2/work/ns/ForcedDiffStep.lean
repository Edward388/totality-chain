/-
  ns/ForcedDiffStep.lean — T37 cycle 1766 (goal G852g, piece b): one step of the enstrophy-difference estimate when
  the forces differ from the Galerkin nonlinearities by a defect: Σ|N^a_t − N^b_t|² ≤ 2Σ|Nl(a_t) − Nl(b_t)|² + 2D_t
  (e.g. b = the low-mode projection of a finer truncation, D_t its truncation defect, TruncBound). Then
      Q_{t+1}(a − b) ≤ νZ_t + h(α_tZ_t + β_tA_t) + h·(2D_t)
  with α_t, β_t twice those of EnstLipschitz — exactly the step hypothesis of GronwallSrc.gronwall_src.
  Lean 4 core plus ns/EnstLipschitz.
-/
import ns.EnstLipschitz

namespace ForcedDiffStep
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge FourierGalerkin GalerkinForce ForceBound ForceSob
  ModeCount CubeCount ForceUniform NormCompare EnstStep EnstGlobal EnstGalerkin ForceTwoScale ForceBilin EnstDiff
  ForceDiff EnstGronwall LatticeSum EnstLipschitz

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}
variable (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one) (h10 : K.one ≠ K.zero)

include mul_inv h10 in
theorem forced_step (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (M : Nat) (hM : ∀ p, p ∈ l → nrm (kz p) ≤ M + 1) (Rc t0 : Nat) (hRM : Rc ≤ M)
    (ι h ν : R) (hh : O.nn h) (hν : O.nn ν) (a b Na Nb : Nat → I → V3 R) (D : Nat → R)
    (hN : ∀ t, Le K O.toCone (lsum K (fun r => dot3 K (sub3 K (Na t r) (Nb t r)) (sub3 K (Na t r) (Nb t r))) l)
      (K.add (K.mul (two K) (lsum K (fun r => dot3 K (sub3 K (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (a t) (a t) r)
          (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (b t) (b t) r))
        (sub3 K (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (a t) (a t) r)
          (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (b t) (b t) r))) l)) (K.mul (two K) (D t))))
    (ha : ∀ t r, Step K h ν (wt K kz r) (a (t + 1) r) (a t r) (Na t r))
    (hb : ∀ t r, Step K h ν (wt K kz r) (b (t + 1) r) (b t r) (Nb t r)) (s : Nat) :
    Le K O.toCone (Q K ν h (Zs K l kz (dS K a b)) (As K l kz (dS K a b)) (s + 1))
      (K.add (K.add (K.mul ν (Zs K l kz (dS K a b) s))
        (K.mul h (K.add
          (K.mul (K.mul (two K) (K.add (K.mul (two K) (K.mul (K.mul (two K) (K.mul ι ι)) (K.mul (C1 K inv Rc) (Zs K l kz a s))))
            (K.mul (two K) (K.mul (K.mul ι ι) (K.mul (castN K 135) (As K l kz b s)))))) (Zs K l kz (dS K a b) s))
          (K.mul (K.mul (two K) (K.mul (two K) (K.mul (K.mul (two K) (K.mul ι ι)) (K.mul (C2 K inv Rc t0) (Zs K l kz a s)))))
            (As K l kz (dS K a b) s)))))
        (K.mul h (K.mul (two K) (D s)))) := by
  have hw : ∀ r, O.nn (wt K kz r) := fun r => dot3_nn K O.toCone _
  have n2 : O.nn (two K) := O.nn_add _ _ (RatModel.nn_one' K O.toCone) (RatModel.nn_one' K O.toCone)
  have st := enst_step K O.toCone l h ν hh hν (wt K kz) hw (dS K a b (s + 1)) (dS K a b s)
    (fun r => sub3 K (Na s r) (Nb s r)) (fun r => step_sub K h ν (wt K kz r) _ _ _ _ _ _ (ha s r) (hb s r))
  have fd := force_diff K O inv mul_inv h10 l kz hd h1 M hM Rc t0 hRM ι (a s) (b s)
  have fd2 := le_add' K O.toCone _ _ _ _ (le_mul_nn K O.toCone (two K) _ _ n2 fd) (le_refl' K O.toCone (K.mul (two K) (D s)))
  have hb2 := le_mul_nn K O.toCone h _ _ hh (le_trans' K O.toCone _ _ _ (hN s) fd2)
  have st2 := le_trans' K O.toCone _ _ _ st (le_add' K O.toCone _ _ _ _ (le_refl' K O.toCone _) hb2)
  refine le_trans' K O.toCone _ _ _ st2 ⟨K.zero, O.nn_zero, ?_⟩
  show K.add (K.add (K.mul ν (Zs K l kz (dS K a b) s)) (K.mul h (K.add (K.mul (two K) (K.add
      (K.mul (two K) (K.add
        (K.mul (two K) (K.mul (K.mul ι ι) (K.mul (Zs K l kz (dS K a b) s) (K.mul (C1 K inv Rc) (Zs K l kz a s)))))
        (K.mul (two K) (K.mul (K.mul ι ι) (K.mul (As K l kz (dS K a b) s) (K.mul (C2 K inv Rc t0) (Zs K l kz a s)))))))
      (K.mul (two K) (K.mul (K.mul ι ι) (K.mul (As K l kz b s) (K.mul (castN K 135) (Zs K l kz (dS K a b) s)))))))
      (K.mul (two K) (D s))))) K.zero
    = K.add (K.add (K.mul ν (Zs K l kz (dS K a b) s))
        (K.mul h (K.add
          (K.mul (K.mul (two K) (K.add (K.mul (two K) (K.mul (K.mul (two K) (K.mul ι ι)) (K.mul (C1 K inv Rc) (Zs K l kz a s))))
            (K.mul (two K) (K.mul (K.mul ι ι) (K.mul (castN K 135) (As K l kz b s)))))) (Zs K l kz (dS K a b) s))
          (K.mul (K.mul (two K) (K.mul (two K) (K.mul (K.mul (two K) (K.mul ι ι)) (K.mul (C2 K inv Rc t0) (Zs K l kz a s)))))
            (As K l kz (dS K a b) s)))))
        (K.mul h (K.mul (two K) (D s)))
  lib_ring

end Gen
end ForcedDiffStep

#print axioms ForcedDiffStep.forced_step

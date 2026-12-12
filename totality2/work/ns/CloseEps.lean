/-
  ns/CloseEps.lean — G795-C3L-3c-2: the truncation comparison reduced to the high-mode tail. With the defect bound
  ERR_t ≤ κ₁·A_t·Z_t + κ₃·A_t·H_t (ns/ErrEps, H_t = high-mode enstrophy of b_t above the cutoff R_b), a level
  Z_t(b) ≤ Zb and a tail bound H_t ≤ H* for t < n, and the H² time sum Σ h·A_t(b) ≤ S_A:
      Q_n(a − b) ≤ gⁿ·(Q_0(a − b) + 2(κ₁·Zb + κ₃·H*)·S_A).
  κ₁ is made small by the cutoffs (ns/KapChoose); what remains open for convergence is H* → 0 as R_b → ∞ on the
  window (the high-mode tail of the truncated runs, uniformly in the cutoff).
    err_lin, close_eps
  Lean 4 core plus ns/ErrEps, ns/SAZBound, ns/AgmonHalves.
-/
import ns.ErrEps
import ns.SAZBound
import ns.AgmonHalves

namespace CloseEps
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge FourierGalerkin GalerkinForce ForceBound ForceSob
  ModeCount CubeCount ForceUniform NormCompare EnstStep EnstGlobal EnstGalerkin ForceTwoScale ForceBilin EnstDiff
  ForceDiff EnstGronwall LatticeSum EnstLipschitz TruncDefect TruncError WeightSplit TruncCloseErr ErrEps

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}
variable (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one) (h10 : K.one ≠ K.zero)

include mul_inv h10 in
theorem err_lin (l : List I) (kz : I → Mode) (Rb R' t1 : Nat) (ι : R) (b : Nat → I → V3 R) (t : Nat) :
    Le K O.toCone (ERR K inv ι Rb R' t1 l kz b t)
      (K.mul (As K l kz b t) (K.add (K.mul (kap1 K inv ι Rb R' t1) (Zs K l kz b t)) (K.mul (kap3 K ι) (HZ K l kz Rb b t)))) := by
  refine le_trans' K O.toCone _ _ _ (err_eps K O inv mul_inv h10 l kz Rb R' t1 ι b t) ⟨K.zero, O.nn_zero, ?_⟩
  generalize As K l kz b t = A
  generalize Zs K l kz b t = Z
  generalize HZ K l kz Rb b t = H
  generalize kap1 K inv ι Rb R' t1 = k1
  generalize kap3 K ι = k3
  lib_ring

include mul_inv h10 in
/-- **Closeness up to the high-mode tail.** -/
theorem close_eps (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (M : Nat) (hM : ∀ p, p ∈ l → nrm (kz p) ≤ M + 1) (Rc t0 : Nat) (hRM : Rc ≤ M)
    (Rb R' t1 : Nat) (hR' : R' ≤ M)
    (ι h ν g : R) (hh : O.nn h) (hν : O.nn ν) (hν0 : ν ≠ K.zero) (a b : Nat → I → V3 R)
    (ha : ∀ t r, Step K h ν (wt K kz r) (a (t + 1) r) (a t r) (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (a t) (a t) r))
    (hb : ∀ t r, Step K h ν (wt K kz r) (b (t + 1) r) (b t r)
      (Nl K (l.filter (lowB Rb kz)) (TriadSparse.delta K kz) ι (kv K kz) (b t) (b t) r))
    (hβ : ∀ t, Le K O.toCone (betaT K inv ι Rc t0 l kz a t) (K.mul ν ν))
    (hg : Le K O.toCone K.one g) (hαg : ∀ t, Le K O.toCone (K.add ν (K.mul h (alphaT K inv ι Rc l kz a b t))) (K.mul ν g))
    (Zb Hs SA : R) (n : Nat)
    (hk1 : O.nn (kap1 K inv ι Rb R' t1)) (hk3 : O.nn (kap3 K ι))
    (hsup : ∀ t, t < n → Le K O.toCone (Zs K l kz b t) Zb)
    (hH : ∀ t, t < n → Le K O.toCone (HZ K l kz Rb b t) Hs)
    (hSA : Le K O.toCone (sumN K (fun t => K.mul h (As K l kz b t)) n) SA) (hc : O.nn (K.add (K.mul (kap1 K inv ι Rb R' t1) Zb) (K.mul (kap3 K ι) Hs))) :
    Le K O.toCone (Q K ν h (Zs K l kz (dS K a b)) (As K l kz (dS K a b)) n)
      (K.mul (GoodGron.gprod K (fun _ => g) n) (K.add (Q K ν h (Zs K l kz (dS K a b)) (As K l kz (dS K a b)) 0)
        (K.mul (two K) (K.mul (K.add (K.mul (kap1 K inv ι Rb R' t1) Zb) (K.mul (kap3 K ι) Hs)) SA)))) := by
  have hw : ∀ r, O.nn (wt K kz r) := fun r => dot3_nn K O.toCone _
  have hA : ∀ t, O.nn (As K l kz b t) := fun t =>
    lsum_nn K O.toCone _ (fun r => O.nn_mul _ _ (O.nn_mul _ _ (hw r) (hw r)) (dot3_nn K O.toCone _)) l
  have s1 := AgmonHalves.sumN_le K O.toCone _ _
    (fun t => le_mul_nn K O.toCone h _ _ hh (err_lin K O inv mul_inv h10 l kz Rb R' t1 ι b t)) n
  have hz : ∀ t, t < n → Le K O.toCone
      (K.add (K.mul (kap1 K inv ι Rb R' t1) (Zs K l kz b t)) (K.mul (kap3 K ι) (HZ K l kz Rb b t)))
      (K.add (K.mul (kap1 K inv ι Rb R' t1) Zb) (K.mul (kap3 K ι) Hs)) := fun t ht =>
    le_add' K O.toCone _ _ _ _ (le_mul_nn K O.toCone _ _ _ hk1 (hsup t ht)) (le_mul_nn K O.toCone _ _ _ hk3 (hH t ht))
  have s2 := SAZBound.saz_le K O.toCone h _ (As K l kz b)
    (fun t => K.add (K.mul (kap1 K inv ι Rb R' t1) (Zs K l kz b t)) (K.mul (kap3 K ι) (HZ K l kz Rb b t))) hh hA n hz
  have s3 := le_trans' K O.toCone _ _ _ (le_trans' K O.toCone _ _ _ s1 s2) (le_mul_nn K O.toCone _ _ _ hc hSA)
  exact trunc_close_err K O inv mul_inv h10 l kz hd h1 M hM Rc t0 hRM Rb R' t1 hR' ι h ν g hh hν hν0 a b
    ha hb hβ hg hαg _ n s3

end Gen
end CloseEps

#print axioms CloseEps.err_lin
#print axioms CloseEps.close_eps

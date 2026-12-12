/-
  ns/CloseLevel.lean — G795-C3 (assembly): the truncation comparison from an enstrophy level and the H² time sum.
  Full run a (mode list l) and truncated run b (nonlinearity on l.filter (lowB Rb)); if Z_t(b) ≤ Zb for t < n and
  Σ_{t<n} h·A_t(b) ≤ S_A, then
      Q_n(a − b) ≤ gⁿ·(Q_0(a − b) + 2κ·(Zb·S_A)),       κ = ErrAZ.kap ι R′ t₁,
  (TruncBound.err_bound → ErrAZ.err_AZ → SAZBound.saz_le → TruncClose.trunc_close). With ns/SupZSum the input S_A
  itself follows from the level Zb, so the only open input of the comparison is a cutoff-uniform level Zb.
    close_level
  Lean 4 core plus ns/TruncClose, ns/ErrAZ, ns/SAZBound.
-/
import ns.TruncClose
import ns.ErrAZ
import ns.SAZBound

namespace CloseLevel
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge FourierGalerkin GalerkinForce ForceBound ForceSob
  ModeCount CubeCount ForceUniform NormCompare EnstStep EnstGlobal EnstGalerkin ForceTwoScale ForceBilin EnstDiff
  ForceDiff EnstGronwall LatticeSum EnstLipschitz TruncDefect TruncError WeightSplit TruncCloseErr

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}
variable (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one) (h10 : K.one ≠ K.zero)

include mul_inv h10 in
theorem close_level (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (M : Nat) (hM : ∀ p, p ∈ l → nrm (kz p) ≤ M + 1) (Rc t0 : Nat) (hRM : Rc ≤ M)
    (Rb R' t1 : Nat) (hR' : R' ≤ M)
    (ι h ν g : R) (hh : O.nn h) (hν : O.nn ν) (hν0 : ν ≠ K.zero) (a b : Nat → I → V3 R)
    (ha : ∀ t r, Step K h ν (wt K kz r) (a (t + 1) r) (a t r) (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (a t) (a t) r))
    (hb : ∀ t r, Step K h ν (wt K kz r) (b (t + 1) r) (b t r)
      (Nl K (l.filter (lowB Rb kz)) (TriadSparse.delta K kz) ι (kv K kz) (b t) (b t) r))
    (hβ : ∀ t, Le K O.toCone (betaT K inv ι Rc t0 l kz a t) (K.mul ν ν))
    (hg : Le K O.toCone K.one g) (hαg : ∀ t, Le K O.toCone (K.add ν (K.mul h (alphaT K inv ι Rc l kz a b t))) (K.mul ν g))
    (Zb SA : R) (n : Nat) (hsup : ∀ t, t < n → Le K O.toCone (Zs K l kz b t) Zb)
    (hSA : Le K O.toCone (sumN K (fun t => K.mul h (As K l kz b t)) n) SA) (hZb : O.nn Zb) :
    Le K O.toCone (Q K ν h (Zs K l kz (dS K a b)) (As K l kz (dS K a b)) n)
      (K.mul (GoodGron.gprod K (fun _ => g) n) (K.add (Q K ν h (Zs K l kz (dS K a b)) (As K l kz (dS K a b)) 0)
        (K.mul (K.mul (two K) (ErrAZ.kap K inv ι R' t1)) (K.mul Zb SA)))) := by
  have hw : ∀ r, O.nn (wt K kz r) := fun r => dot3_nn K O.toCone _
  have hA : ∀ t, O.nn (As K l kz b t) := fun t =>
    lsum_nn K O.toCone _ (fun r => O.nn_mul _ _ (O.nn_mul _ _ (hw r) (hw r)) (dot3_nn K O.toCone _)) l
  have hiv : O.nn (iv K inv (R' + 1)) := iv_nn K O inv mul_inv h10 R'
  have hit : O.nn (inv (castN K (t1 + 1))) := iv_nn K O inv mul_inv h10 t1
  have n2 : O.nn (K.add K.one K.one) := O.nn_add _ _ (RatModel.nn_one' K O.toCone) (RatModel.nn_one' K O.toCone)
  have nι : O.nn (K.mul ι ι) := O.nn_sq ι
  have n135 : O.nn (castN K 135) := RatModel.nn_cast K O.toCone 135
  have hκ : O.nn (ErrAZ.kap K inv ι R' t1) :=
    O.nn_add _ _ (O.nn_mul _ _ n2 (O.nn_add _ _
      (O.nn_mul _ _ n2 (O.nn_mul _ _ nι (O.nn_add _ _
        (O.nn_mul _ _ (RatModel.nn_cast K O.toCone _) (RatModel.nn_one' K O.toCone)) (O.nn_mul _ _ n135 hiv))))
      (O.nn_mul _ _ n2 (O.nn_mul _ _ nι (O.nn_add _ _
        (O.nn_mul _ _ (RatModel.nn_cast K O.toCone _) (O.nn_mul _ _ hit hit)) (O.nn_mul _ _ n135 hiv))))))
      (O.nn_mul _ _ n2 (O.nn_mul _ _ nι n135))
  have hdef : ∀ t, Le K O.toCone
      (Dt K l kz ι b (fun t r => Nl K (l.filter (lowB Rb kz)) (TriadSparse.delta K kz) ι (kv K kz) (b t) (b t) r) t)
      (K.mul (ErrAZ.kap K inv ι R' t1) (K.mul (As K l kz b t) (Zs K l kz b t))) := fun t =>
    le_trans' K O.toCone _ _ _ (TruncBound.err_bound K O inv mul_inv h10 l kz hd h1 M hM Rb R' t1 hR' ι (b t))
      (ErrAZ.err_AZ K O inv mul_inv h10 l kz Rb R' t1 ι b t)
  have hSAZ := le_trans' K O.toCone _ _ _
    (SAZBound.saz_le K O.toCone h Zb (As K l kz b) (Zs K l kz b) hh hA n hsup)
    (le_mul_nn K O.toCone Zb _ _ hZb hSA)
  exact TruncClose.trunc_close K O inv mul_inv h10 l kz hd h1 M hM Rc t0 hRM ι h ν g hh hν hν0 a b
    (fun t r => Nl K (l.filter (lowB Rb kz)) (TriadSparse.delta K kz) ι (kv K kz) (b t) (b t) r) ha hb hβ hg hαg
    (ErrAZ.kap K inv ι R' t1) (K.mul Zb SA) (As K l kz b) (Zs K l kz b) hκ hdef n hSAZ

end Gen
end CloseLevel

#print axioms CloseLevel.close_level

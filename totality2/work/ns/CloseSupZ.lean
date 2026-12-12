/-
  ns/CloseSupZ.lean — G795-C3 (conditional closeness): the truncation comparison from a cutoff-uniform enstrophy
  level alone. Full run a and truncated run b as in ns/CloseLevel; if run b satisfies the enstrophy step and mixed
  Young bound of ns/AsumMixedZ (constants m, aa, bb, C, D with D·Dinv = 1) and Z_t(b) ≤ Zb for t < n, then
      Q_n(a − b) ≤ gⁿ·(Q_0(a − b) + 2κ·Zb·(h·A_0(b) + Dinv·(mνZ_0 + h·bb·A_0 + h·C·n·Zb³))).
  So the comparison on [0, T] (T = n h) needs only a level Zb uniform in the cutoff (the open input for large data).
    shift_le, drop_left, div_le, close_supz
  Lean 4 core plus ns/CloseLevel, ns/SupZSum, ns/AsumZb, ns/TailTime.
-/
import ns.CloseLevel
import ns.SupZSum

namespace CloseSupZ
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge FourierGalerkin GalerkinForce ForceBound ForceSob
  ModeCount CubeCount ForceUniform NormCompare EnstStep EnstGlobal EnstGalerkin ForceTwoScale ForceBilin EnstDiff
  ForceDiff EnstGronwall LatticeSum EnstLipschitz TruncDefect TruncError WeightSplit TruncCloseErr

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}
variable (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one) (h10 : K.one ≠ K.zero)

theorem shift_le (h : R) (A : Nat → R) (hh : O.nn h) (hA : ∀ t, O.nn (A t)) :
    ∀ n, Le K O.toCone (sumN K (fun t => K.mul h (A t)) n)
      (K.add (K.mul h (A 0)) (K.mul h (sumN K (fun t => A (t + 1)) n)))
  | 0 => ⟨K.add (K.mul h (A 0)) (K.mul h K.zero), O.nn_add _ _ (O.nn_mul _ _ hh (hA 0)) (O.nn_mul _ _ hh O.nn_zero), by
      show K.add K.zero (K.add (K.mul h (A 0)) (K.mul h K.zero)) = K.add (K.mul h (A 0)) (K.mul h K.zero)
      generalize A 0 = y
      lib_ring⟩
  | k + 1 => by
    rw [AsumZb.sum_shift K (fun t => K.mul h (A t)) k, ← TailTime.mul_sum K h (fun t => A (t + 1)) k]
    refine ⟨K.mul h (A (k + 1)), O.nn_mul _ _ hh (hA _), ?_⟩
    show K.add (K.add (K.mul h (A 0)) (K.mul h (sumN K (fun t => A (t + 1)) k))) (K.mul h (A (k + 1)))
      = K.add (K.mul h (A 0)) (K.mul h (K.add (sumN K (fun t => A (t + 1)) k) (A (k + 1))))
    generalize sumN K (fun t => A (t + 1)) k = S
    generalize A (k + 1) = x
    generalize A 0 = y
    lib_ring

theorem drop_left (p q X : R) (hp : O.nn p) (H : Le K O.toCone (K.add p q) X) : Le K O.toCone q X :=
  le_trans' K O.toCone _ _ _ ⟨p, hp, by lib_ring⟩ H

theorem div_le (Dinv D h S X : R) (hDi : O.nn Dinv) (hD : K.mul D Dinv = K.one)
    (H : Le K O.toCone (K.mul h (K.mul D S)) X) : Le K O.toCone (K.mul h S) (K.mul Dinv X) := by
  have m := le_mul_nn K O.toCone Dinv _ _ hDi H
  have e : K.mul Dinv (K.mul h (K.mul D S)) = K.mul h S := by
    have e1 : K.mul Dinv (K.mul h (K.mul D S)) = K.mul (K.mul h S) (K.mul D Dinv) := by lib_ring
    rw [e1, hD]; lib_ring
  rw [e] at m
  exact m

include mul_inv h10 in
/-- **Truncation comparison from a uniform enstrophy level.** -/
theorem close_supz (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (M : Nat) (hM : ∀ p, p ∈ l → nrm (kz p) ≤ M + 1) (Rc t0 : Nat) (hRM : Rc ≤ M)
    (Rb R' t1 : Nat) (hR' : R' ≤ M)
    (ι h ν g : R) (hh : O.nn h) (hν : O.nn ν) (hν0 : ν ≠ K.zero) (a b : Nat → I → V3 R)
    (ha : ∀ t r, Step K h ν (wt K kz r) (a (t + 1) r) (a t r) (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (a t) (a t) r))
    (hb : ∀ t r, Step K h ν (wt K kz r) (b (t + 1) r) (b t r)
      (Nl K (l.filter (lowB Rb kz)) (TriadSparse.delta K kz) ι (kv K kz) (b t) (b t) r))
    (hβ : ∀ t, Le K O.toCone (betaT K inv ι Rc t0 l kz a t) (K.mul ν ν))
    (hg : Le K O.toCone K.one g) (hαg : ∀ t, Le K O.toCone (K.add ν (K.mul h (alphaT K inv ι Rc l kz a b t))) (K.mul ν g))
    (m aa bb C D Dinv : R) (T : Nat → R) (hm : O.nn m) (hbb : O.nn bb) (hC : O.nn C) (hDi : O.nn Dinv)
    (hDD : K.mul D Dinv = K.one)
    (stepb : ∀ t, Le K O.toCone (Q K ν h (Zs K l kz b) (As K l kz b) (t + 1))
      (K.add (K.mul ν (Zs K l kz b t)) (K.mul h (T t))))
    (hmix : ∀ t, Le K O.toCone (K.mul m (T t))
      (K.add (K.add (K.mul aa (As K l kz b (t + 1))) (K.mul bb (As K l kz b t)))
        (K.mul C (K.mul (Zs K l kz b t) (K.mul (Zs K l kz b t) (Zs K l kz b t))))))
    (hD : Le K O.toCone (K.add D (K.add aa bb)) (K.mul m (K.mul ν ν)))
    (Zb : R) (hZb : O.nn Zb) (n : Nat) (hsup : ∀ t, t < n → Le K O.toCone (Zs K l kz b t) Zb) :
    Le K O.toCone (Q K ν h (Zs K l kz (dS K a b)) (As K l kz (dS K a b)) n)
      (K.mul (GoodGron.gprod K (fun _ => g) n) (K.add (Q K ν h (Zs K l kz (dS K a b)) (As K l kz (dS K a b)) 0)
        (K.mul (K.mul (two K) (ErrAZ.kap K inv ι R' t1)) (K.mul Zb
          (K.add (K.mul h (As K l kz b 0)) (K.mul Dinv
            (K.add (K.add (K.mul m (K.mul ν (Zs K l kz b 0))) (K.mul h (K.mul bb (As K l kz b 0))))
              (K.mul h (K.mul C (K.mul (castN K n) (K.mul Zb (K.mul Zb Zb)))))))))))) := by
  have hw : ∀ r, O.nn (wt K kz r) := fun r => dot3_nn K O.toCone _
  have hA : ∀ t, O.nn (As K l kz b t) := fun t =>
    lsum_nn K O.toCone _ (fun r => O.nn_mul _ _ (O.nn_mul _ _ (hw r) (hw r)) (dot3_nn K O.toCone _)) l
  have hZ : ∀ t, O.nn (Zs K l kz b t) := fun t =>
    lsum_nn K O.toCone _ (fun r => O.nn_mul _ _ (hw r) (dot3_nn K O.toCone _)) l
  have S := SupZSum.sa_supz K O ν h m aa bb C D Zb (Zs K l kz b) (As K l kz b) T hh hm hbb hC hZb hZ hA stepb hmix hD
    n hsup
  have S2 := drop_left K O _ _ _ (O.nn_mul _ _ hm (O.nn_mul _ _ hν (hZ n))) S
  have S3 := div_le K O Dinv D h _ _ hDi hDD S2
  have SA := le_trans' K O.toCone _ _ _ (shift_le K O h (As K l kz b) hh hA n)
    (le_add' K O.toCone _ _ _ _ (le_refl' K O.toCone _) S3)
  exact CloseLevel.close_level K O inv mul_inv h10 l kz hd h1 M hM Rc t0 hRM Rb R' t1 hR' ι h ν g hh hν hν0 a b
    ha hb hβ hg hαg Zb _ n hsup SA hZb

end Gen
end CloseSupZ

#print axioms CloseSupZ.shift_le
#print axioms CloseSupZ.drop_left
#print axioms CloseSupZ.div_le
#print axioms CloseSupZ.close_supz

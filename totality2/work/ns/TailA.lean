/-
  ns/TailA.lean — G795-C3L-3c-3: the high-mode tail by the H² level. Above the cutoff R_b every weight is at least
  (R_b + 1)², so
      H_Z(b_t) ≤ (R_b + 1)⁻²·A_t(b)                                   (hz_le)
  and with a level A_t(b) ≤ Ab on the window the tail bound of ns/CloseEps is H* = (R_b + 1)⁻²·Ab (close_tail):
      Q_n(a − b) ≤ gⁿ·(Q_0(a − b) + 2(κ₁·Zb + κ₃(R_b + 1)⁻²·Ab)·S_A).
  Both coefficients now carry a negative power of the cutoffs; the open input is the H² level Ab of the truncated
  runs on the window, uniform in the cutoff.
    hz_le, close_tail
  Lean 4 core plus ns/CloseEps.
-/
import ns.CloseEps

namespace TailA
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge FourierGalerkin GalerkinForce ForceBound ForceSob
  ModeCount CubeCount ForceUniform NormCompare EnstStep EnstGlobal EnstGalerkin ForceTwoScale ForceBilin EnstDiff
  ForceDiff EnstGronwall LatticeSum EnstLipschitz TruncDefect TruncError WeightSplit TruncCloseErr ErrEps

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}
variable (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one) (h10 : K.one ≠ K.zero)

include mul_inv h10 in
/-- **The tail above the cutoff is controlled by the H² sum.** -/
theorem hz_le (l : List I) (kz : I → Mode) (Rb : Nat) (b : Nat → I → V3 R) (t : Nat) :
    Le K O.toCone (HZ K l kz Rb b t) (K.mul (K.mul (iv K inv (Rb + 1)) (iv K inv (Rb + 1))) (As K l kz b t)) := by
  have hw : ∀ r, O.nn (wt K kz r) := fun r => dot3_nn K O.toCone _
  -- high parts ≤ full sums
  have hHA : Le K O.toCone
      (lsum K (fun p => K.mul (K.mul (wt K kz p) (wt K kz p)) (dot3 K (hiF K (lowB Rb kz) (b t) p) (hiF K (lowB Rb kz) (b t) p))) l)
      (As K l kz b t) :=
    lsum_le K O.toCone _ _ (fun p => TruncBound.partH_leW K O (K.mul (wt K kz p) (wt K kz p))
      (O.nn_mul _ _ (hw p) (hw p)) (b t) p (lowB Rb kz p)) l
  have hcA := le_trans' K O.toCone _ _ _ (TruncBound.high_Z K O l kz Rb (b t)) hHA
  have hiv2 : O.nn (K.mul (iv K inv (Rb + 1)) (iv K inv (Rb + 1))) := O.nn_sq _
  have m := le_mul_nn K O.toCone _ _ _ hiv2 hcA
  have e : K.mul (K.mul (iv K inv (Rb + 1)) (iv K inv (Rb + 1)))
      (K.mul (K.mul (castN K (Rb + 1)) (castN K (Rb + 1)))
        (lsum K (fun p => K.mul (wt K kz p) (dot3 K (hiF K (lowB Rb kz) (b t) p) (hiF K (lowB Rb kz) (b t) p))) l))
      = K.mul (K.mul (K.mul (castN K (Rb + 1)) (iv K inv (Rb + 1))) (K.mul (castN K (Rb + 1)) (iv K inv (Rb + 1))))
        (lsum K (fun p => K.mul (wt K kz p) (dot3 K (hiF K (lowB Rb kz) (b t) p) (hiF K (lowB Rb kz) (b t) p))) l) := by
    generalize castN K (Rb + 1) = c
    generalize iv K inv (Rb + 1) = v
    generalize lsum K (fun p => K.mul (wt K kz p) (dot3 K (hiF K (lowB Rb kz) (b t) p) (hiF K (lowB Rb kz) (b t) p))) l = x
    lib_ring
  rw [e, iv_mul K O inv mul_inv h10 Rb] at m
  have e2 : K.mul (K.mul K.one K.one)
      (lsum K (fun p => K.mul (wt K kz p) (dot3 K (hiF K (lowB Rb kz) (b t) p) (hiF K (lowB Rb kz) (b t) p))) l)
      = lsum K (fun p => K.mul (wt K kz p) (dot3 K (hiF K (lowB Rb kz) (b t) p) (hiF K (lowB Rb kz) (b t) p))) l := by
    generalize lsum K (fun p => K.mul (wt K kz p) (dot3 K (hiF K (lowB Rb kz) (b t) p) (hiF K (lowB Rb kz) (b t) p))) l = x
    lib_ring
  rw [e2] at m
  show Le K O.toCone
      (lsum K (fun p => K.mul (wt K kz p) (dot3 K (hiF K (lowB Rb kz) (b t) p) (hiF K (lowB Rb kz) (b t) p))) l)
      (K.mul (K.mul (iv K inv (Rb + 1)) (iv K inv (Rb + 1))) (As K l kz b t))
  exact m

include mul_inv h10 in
/-- **Closeness with the tail bound from an H² level.** -/
theorem close_tail (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (M : Nat) (hM : ∀ p, p ∈ l → nrm (kz p) ≤ M + 1) (Rc t0 : Nat) (hRM : Rc ≤ M)
    (Rb R' t1 : Nat) (hR' : R' ≤ M)
    (ι h ν g : R) (hh : O.nn h) (hν : O.nn ν) (hν0 : ν ≠ K.zero) (a b : Nat → I → V3 R)
    (ha : ∀ t r, Step K h ν (wt K kz r) (a (t + 1) r) (a t r) (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (a t) (a t) r))
    (hb : ∀ t r, Step K h ν (wt K kz r) (b (t + 1) r) (b t r)
      (Nl K (l.filter (lowB Rb kz)) (TriadSparse.delta K kz) ι (kv K kz) (b t) (b t) r))
    (hβ : ∀ t, Le K O.toCone (betaT K inv ι Rc t0 l kz a t) (K.mul ν ν))
    (hg : Le K O.toCone K.one g) (hαg : ∀ t, Le K O.toCone (K.add ν (K.mul h (alphaT K inv ι Rc l kz a b t))) (K.mul ν g))
    (Zb Ab SA : R) (n : Nat)
    (hk1 : O.nn (kap1 K inv ι Rb R' t1)) (hk3 : O.nn (kap3 K ι))
    (hsup : ∀ t, t < n → Le K O.toCone (Zs K l kz b t) Zb)
    (hAb : ∀ t, t < n → Le K O.toCone (As K l kz b t) Ab)
    (hSA : Le K O.toCone (sumN K (fun t => K.mul h (As K l kz b t)) n) SA)
    (hc : O.nn (K.add (K.mul (kap1 K inv ι Rb R' t1) Zb)
      (K.mul (kap3 K ι) (K.mul (K.mul (iv K inv (Rb + 1)) (iv K inv (Rb + 1))) Ab)))) :
    Le K O.toCone (Q K ν h (Zs K l kz (dS K a b)) (As K l kz (dS K a b)) n)
      (K.mul (GoodGron.gprod K (fun _ => g) n) (K.add (Q K ν h (Zs K l kz (dS K a b)) (As K l kz (dS K a b)) 0)
        (K.mul (two K) (K.mul (K.add (K.mul (kap1 K inv ι Rb R' t1) Zb)
          (K.mul (kap3 K ι) (K.mul (K.mul (iv K inv (Rb + 1)) (iv K inv (Rb + 1))) Ab))) SA)))) :=
  CloseEps.close_eps K O inv mul_inv h10 l kz hd h1 M hM Rc t0 hRM Rb R' t1 hR' ι h ν g hh hν hν0 a b ha hb hβ hg hαg
    Zb _ SA n hk1 hk3 hsup
    (fun t ht => le_trans' K O.toCone _ _ _ (hz_le K O inv mul_inv h10 l kz Rb b t)
      (le_mul_nn K O.toCone _ _ _ (O.nn_sq _) (hAb t ht))) hSA hc

end Gen
end TailA

#print axioms TailA.hz_le
#print axioms TailA.close_tail

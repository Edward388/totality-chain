/-
  ns/TruncStart.lean — T37 cycle 1774 (goal G852h): the coarse scheme started at the restriction of the fine data.
  With B_0 = A_0|_N (l_N = modes with |k|_∞ ≤ R):
    W_restr_le   Σ_{l_N} W|u|_N|² ≤ Σ_l W|u|²   for any weight W ≥ 0
    qh_restr     Q_H2(B, 0) ≤ Q_H2(A, 0)        (so B is small whenever A is, with the same Aa)
    qd_zero      Q_d(0) = 0                      (d = A|_N − B)
    trunc_start  ν^T Q_d(T) ≤ (ν + hα)^T · T·h·S  for small H² data A_0 (TruncSmall with Ab = Aa)
  — the coarse truncations are Cauchy with the explicit source S = O(Aa²(C₁/(R+1)² + C₂)), uniformly in l.
  Lean 4 core plus ns/TruncSmall.
-/
import ns.TruncSmall

namespace TruncStart
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge FourierGalerkin GalerkinForce ForceBound ForceSob
  ModeCount CubeCount ForceUniform NormCompare EnstStep EnstGlobal EnstGalerkin ForceTwoScale ForceBilin EnstDiff
  ForceDiff TruncError TruncBound RestrStep GronwallSource EnstGronwall WeightSplit LatticeSum TruncCauchy TruncSmall

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}
variable (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one) (h10 : K.one ≠ K.zero)

theorem W_restr_le (W : I → R) (hW : ∀ p, O.nn (W p)) (l : List I) (inN : I → Bool) (u : I → V3 R) :
    Le K O.toCone (lsum K (fun p => K.mul (W p) (dot3 K (restr K inN u p) (restr K inN u p))) (l.filter inN))
      (lsum K (fun p => K.mul (W p) (dot3 K (u p) (u p))) l) := by
  have h1 := lsum_filter_le K O.toCone inN (fun p => K.mul (W p) (dot3 K (restr K inN u p) (restr K inN u p)))
    (fun p => O.nn_mul _ _ (hW p) (dot3_nn K O.toCone _)) l
  have h2 := lsum_le K O.toCone _ _ (fun p => part_leW K O (W p) (hW p) u p (inN p)) l
  exact le_trans' K O.toCone _ _ _ h1 h2

theorem qh_restr (ν h : R) (hν : O.nn ν) (hh : O.nn h) (kz : I → Mode) (l : List I) (inN : I → Bool)
    (A B : Nat → I → V3 R) (hB0 : B 0 = restr K inN (A 0)) :
    Le K O.toCone (QH K ν h kz (l.filter inN) B 0) (QH K ν h kz l A 0) := by
  have hw : ∀ p, O.nn (wt K kz p) := fun p => dot3_nn K O.toCone _
  show Le K O.toCone (K.add (K.mul ν (lsum K (fun p => K.mul (K.mul (wt K kz p) (wt K kz p)) (dot3 K (B 0 p) (B 0 p))) (l.filter inN)))
      (K.mul (K.mul h (K.mul ν ν)) (lsum K (fun p => K.mul (K.mul (K.mul (wt K kz p) (wt K kz p)) (wt K kz p)) (dot3 K (B 0 p) (B 0 p))) (l.filter inN))))
    (K.add (K.mul ν (lsum K (fun p => K.mul (K.mul (wt K kz p) (wt K kz p)) (dot3 K (A 0 p) (A 0 p))) l))
      (K.mul (K.mul h (K.mul ν ν)) (lsum K (fun p => K.mul (K.mul (K.mul (wt K kz p) (wt K kz p)) (wt K kz p)) (dot3 K (A 0 p) (A 0 p))) l)))
  rw [hB0]
  exact le_add' K O.toCone _ _ _ _
    (le_mul_nn K O.toCone ν _ _ hν (W_restr_le K O (fun p => K.mul (wt K kz p) (wt K kz p)) (fun p => O.nn_sq _) l inN (A 0)))
    (le_mul_nn K O.toCone _ _ _ (O.nn_mul _ _ hh (O.nn_sq ν))
      (W_restr_le K O (fun p => K.mul (K.mul (wt K kz p) (wt K kz p)) (wt K kz p))
        (fun p => O.nn_mul _ _ (O.nn_sq _) (hw p)) l inN (A 0)))

theorem lsum_self (W : I → R) (x : I → V3 R) :
    ∀ L : List I, lsum K (fun p => K.mul (W p) (dot3 K (dF K x x p) (dF K x x p))) L = K.zero
  | [] => rfl
  | p :: L => by
    show K.add (K.mul (W p) (K.add (K.add
        (K.mul (K.add (x p).x (K.neg (x p).x)) (K.add (x p).x (K.neg (x p).x)))
        (K.mul (K.add (x p).y (K.neg (x p).y)) (K.add (x p).y (K.neg (x p).y))))
        (K.mul (K.add (x p).z (K.neg (x p).z)) (K.add (x p).z (K.neg (x p).z)))))
      (lsum K (fun p => K.mul (W p) (dot3 K (dF K x x p) (dF K x x p))) L) = K.zero
    rw [lsum_self W x L]
    lib_ring

theorem qd_zero (ν h : R) (kz : I → Mode) (L : List I) (inN : I → Bool) (A B : Nat → I → V3 R)
    (hB0 : B 0 = restr K inN (A 0)) :
    Q K ν h (fun t => Zl K kz L (dF K (restr K inN (A t)) (B t)))
      (fun t => Al K kz L (dF K (restr K inN (A t)) (B t))) 0 = K.zero := by
  show K.add (K.mul ν (Zl K kz L (dF K (restr K inN (A 0)) (B 0))))
    (K.mul (K.mul h (K.mul ν ν)) (Al K kz L (dF K (restr K inN (A 0)) (B 0)))) = K.zero
  rw [hB0]
  show K.add (K.mul ν (lsum K (fun p => K.mul (wt K kz p) (dot3 K (dF K (restr K inN (A 0)) (restr K inN (A 0)) p)
      (dF K (restr K inN (A 0)) (restr K inN (A 0)) p))) L))
    (K.mul (K.mul h (K.mul ν ν)) (lsum K (fun p => K.mul (K.mul (wt K kz p) (wt K kz p))
      (dot3 K (dF K (restr K inN (A 0)) (restr K inN (A 0)) p) (dF K (restr K inN (A 0)) (restr K inN (A 0)) p))) L)) = K.zero
  rw [lsum_self K (wt K kz) _ L, lsum_self K (fun p => K.mul (wt K kz p) (wt K kz p)) _ L]
  lib_ring

theorem zero_add' (x : R) : K.add K.zero x = x := by lib_ring

include mul_inv h10 in
theorem trunc_start (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (M : Nat) (hM : ∀ p, p ∈ l → nrm (kz p) ≤ M + 1) (Rc R' t0 : Nat) (hRM : R' ≤ M)
    (ι h ν Aa iR : R) (hh : O.nn h) (hν : O.nn ν) (hν0 : ν ≠ K.zero) (hAa : O.nn Aa)
    (hiRn : O.nn iR) (hiR : K.mul (K.mul (castN K (Rc + 1)) (castN K (Rc + 1))) iR = K.one)
    (A B : Nat → I → V3 R)
    (hA : ∀ t r, Step K h ν (wt K kz r) (A (t + 1) r) (A t r) (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (A t) (A t) r))
    (hB : ∀ t r, Step K h ν (wt K kz r) (B (t + 1) r) (B t r)
      (Nl K (l.filter (lowB Rc kz)) (TriadSparse.delta K kz) ι (kv K kz) (B t) (B t) r))
    (smallA : Le K O.toCone (K.mul (K.mul (EnstH2.cH K) (K.mul ι ι)) (QH K ν h kz l A 0)) (K.mul ν (K.mul ν ν)))
    (hQA : Le K O.toCone (QH K ν h kz l A 0) (K.mul ν Aa))
    (hB0 : B 0 = restr K (lowB Rc kz) (A 0))
    (hβc : Le K O.toCone (K.mul (K.mul (two' K) (K.mul (two' K) (two' K))) (K.mul (K.mul ι ι) (K.mul (C2' K inv R' t0) Aa)))
      (K.mul ν ν)) (T : Nat) :
    Le K O.toCone (K.mul (pwr K ν T)
        (Q K ν h (fun t => Zl K kz (l.filter (lowB Rc kz)) (dF K (restr K (lowB Rc kz) (A t)) (B t)))
          (fun t => Al K kz (l.filter (lowB Rc kz)) (dF K (restr K (lowB Rc kz) (A t)) (B t))) T))
      (K.mul (pwr K (K.add ν (K.mul h
          (K.add (K.mul (K.mul (two' K) (K.mul (two' K) (two' K))) (K.mul (K.mul ι ι) (K.mul (C1' K inv R') Aa)))
            (K.mul (K.mul (two' K) (two' K)) (K.mul (K.mul ι ι) (K.mul (castN K 135) Aa)))))) T)
        (K.mul (castN K T) (K.mul h (K.mul (two' K)
            (K.add
              (K.mul (two' K) (K.add
                (K.mul (two' K) (K.mul (K.mul ι ι) (K.mul (K.mul Aa iR) (K.mul (C1' K inv R') Aa))))
                (K.mul (two' K) (K.mul (K.mul ι ι) (K.mul Aa (K.mul (C2' K inv R' t0) Aa))))))
              (K.mul (two' K) (K.mul (K.mul ι ι) (K.mul Aa (K.mul (castN K 135) (K.mul Aa iR)))))))))) := by
  have q := qh_restr K O ν h hν hh kz l (lowB Rc kz) A B hB0
  have two : O.nn (K.add K.one K.one) := O.nn_add _ _ (RatModel.nn_one' K O.toCone) (RatModel.nn_one' K O.toCone)
  have three : O.nn (K.add (K.add K.one K.one) K.one) := O.nn_add _ _ two (RatModel.nn_one' K O.toCone)
  have n135 : O.nn (castN K 135) := RatModel.nn_cast K O.toCone 135
  have ncH : O.nn (EnstH2.cH K) := O.nn_add _ _ (O.nn_mul _ _ two (O.nn_mul _ _ three n135)) (O.nn_mul _ _ two n135)
  have smallB := le_trans' K O.toCone _ _ _ (le_mul_nn K O.toCone _ _ _ (O.nn_mul _ _ ncH (O.nn_sq ι)) q) smallA
  have t := trunc_small K O inv mul_inv h10 l kz hd h1 M hM Rc R' t0 hRM ι h ν Aa Aa iR hh hν hν0 hAa hAa hiRn hiR A B
    hA hB smallA hQA smallB (le_trans' K O.toCone _ _ _ q hQA) hβc T
  rw [qd_zero K ν h kz (l.filter (lowB Rc kz)) (lowB Rc kz) A B hB0, zero_add' K] at t
  exact t

end Gen
end TruncStart

#print axioms TruncStart.W_restr_le
#print axioms TruncStart.qh_restr
#print axioms TruncStart.lsum_self
#print axioms TruncStart.qd_zero
#print axioms TruncStart.zero_add'
#print axioms TruncStart.trunc_start

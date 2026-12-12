/-
  ns/TruncStart3P.lean — T37 (goal G859c2-s3z): ns/TruncStart3 for the projected scheme (force Pm r (N_l(A, A)_r), Pm r additive,
  compatible with differences, |Pm r x|² ≤ |x|²): trunc_start3_P.
  Lean 4 core plus ns/TruncStart3 and the projected chain.
-/
import ns.TruncRate3P
import ns.TruncStartP
import ns.EnstH3
import ns.TruncStart3

namespace TruncStart3P
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge FourierGalerkin GalerkinForce ForceBound ForceSob
  ModeCount CubeCount ForceUniform NormCompare EnstStep EnstGlobal EnstGalerkin ForceTwoScale ForceBilin EnstDiff
  ForceDiff TruncError TruncBound RestrStep GronwallSource EnstGronwall WeightSplit LatticeSum TruncCauchy TruncSmall
  TruncStart TruncRate3 TruncStart3

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}
variable (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one) (h10 : K.one ≠ K.zero)

include mul_inv h10 in
theorem b_bound_P (L : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) L)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (M : Nat) (hM : ∀ p, p ∈ L → nrm (kz p) ≤ M + 1)
    (ι h ν Bb : R) (hh : O.nn h) (hν : O.nn ν) (hν0 : ν ≠ K.zero) (a : Nat → I → V3 R)
    (Pm : I → V3 R → V3 R) (hne : ∀ r x, Le K O.toCone (dot3 K (Pm r x) (Pm r x)) (dot3 K x x))
    (hs : ∀ t r, Step K h ν (wt K kz r) (a (t + 1) r) (a t r)
      (Pm r (Nl K L (TriadSparse.delta K kz) ι (kv K kz) (a t) (a t) r)))
    (small : Le K O.toCone (K.mul (K.mul (EnstH3.c3 K) (K.mul ι ι)) (QH3 K ν h kz L a 0)) (K.mul ν (K.mul ν ν)))
    (hQ : Le K O.toCone (QH3 K ν h kz L a 0) (K.mul ν Bb)) (t : Nat) :
    Le K O.toCone (Bl K kz L (a t)) Bb := by
  have g := EnstH3.h3_global K O inv mul_inv h10 L kz hd h1 M hM ι h ν hh hν hν0 a
    (fun t r => Pm r (Nl K L (TriadSparse.delta K kz) ι (kv K kz) (a t) (a t) r))
    (fun t => ForceBound.lsum_le K O.toCone _ _ (fun r => le_mul_nn K O.toCone (K.mul (wt K kz r) (wt K kz r)) _ _
      (O.nn_sq _) (hne r _)) L) hs small t
  have hB4 : O.nn (lsum K (fun p => K.mul (K.mul (K.mul (wt K kz p) (wt K kz p)) (K.mul (wt K kz p) (wt K kz p)))
      (dot3 K (a t p) (a t p))) L) :=
    lsum_nn K O.toCone _ (fun p => O.nn_mul _ _ (O.nn_mul _ _ (O.nn_sq _) (O.nn_sq _)) (dot3_nn K O.toCone _)) L
  have e1 : Le K O.toCone (K.mul ν (lsum K (fun p => K.mul (K.mul (wt K kz p) (K.mul (wt K kz p) (wt K kz p)))
      (dot3 K (a t p) (a t p))) L)) (QH3 K ν h kz L a t) :=
    ⟨_, O.nn_mul _ _ (O.nn_mul _ _ hh (O.nn_sq ν)) hB4, rfl⟩
  have hB := EnstGlobal.le_of_mul_le K O ν _ _ hν hν0 (le_trans' K O.toCone _ _ _ e1 (le_trans' K O.toCone _ _ _ g hQ))
  show Le K O.toCone (lsum K (fun p => K.mul (K.mul (K.mul (wt K kz p) (wt K kz p)) (wt K kz p)) (dot3 K (a t p) (a t p))) L) Bb
  rw [EnstH3.Bform K kz L (a t)]
  exact hB

include mul_inv h10 in
theorem trunc_start3_P (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (M : Nat) (hM : ∀ p, p ∈ l → nrm (kz p) ≤ M + 1) (Rc R' t0 : Nat) (hRM : R' ≤ M)
    (ι h ν Aa Bb iR : R) (hh : O.nn h) (hν : O.nn ν) (hν0 : ν ≠ K.zero) (hAa : O.nn Aa) (hBb : O.nn Bb)
    (hiRn : O.nn iR) (hiR : K.mul (K.mul (castN K (Rc + 1)) (castN K (Rc + 1))) iR = K.one)
    (A B : Nat → I → V3 R)
    (Pm : I → V3 R → V3 R) (hadd : ∀ r x y, Pm r (add3 K x y) = add3 K (Pm r x) (Pm r y))
    (hsub : ∀ r x y, Pm r (sub3 K x y) = sub3 K (Pm r x) (Pm r y))
    (hne : ∀ r x, Le K O.toCone (dot3 K (Pm r x) (Pm r x)) (dot3 K x x))
    (hA : ∀ t r, Step K h ν (wt K kz r) (A (t + 1) r) (A t r) (Pm r (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (A t) (A t) r)))
    (hB : ∀ t r, Step K h ν (wt K kz r) (B (t + 1) r) (B t r)
      (Pm r (Nl K (l.filter (lowB Rc kz)) (TriadSparse.delta K kz) ι (kv K kz) (B t) (B t) r)))
    (smallA : Le K O.toCone (K.mul (K.mul (EnstH2.cH K) (K.mul ι ι)) (QH K ν h kz l A 0)) (K.mul ν (K.mul ν ν)))
    (hQA : Le K O.toCone (QH K ν h kz l A 0) (K.mul ν Aa))
    (small3 : Le K O.toCone (K.mul (K.mul (EnstH3.c3 K) (K.mul ι ι)) (QH3 K ν h kz l A 0)) (K.mul ν (K.mul ν ν)))
    (hQ3 : Le K O.toCone (QH3 K ν h kz l A 0) (K.mul ν Bb))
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
                (K.mul (two' K) (K.mul (K.mul ι ι) (K.mul (K.mul Bb iR) (K.mul (C2' K inv R' t0) Aa))))))
              (K.mul (two' K) (K.mul (K.mul ι ι) (K.mul Aa (K.mul (castN K 135) (K.mul Aa iR)))))))))) := by
  have q := qh_restr K O ν h hν hh kz l (lowB Rc kz) A B hB0
  have two : O.nn (K.add K.one K.one) := O.nn_add _ _ (RatModel.nn_one' K O.toCone) (RatModel.nn_one' K O.toCone)
  have three : O.nn (K.add (K.add K.one K.one) K.one) := O.nn_add _ _ two (RatModel.nn_one' K O.toCone)
  have n135 : O.nn (castN K 135) := RatModel.nn_cast K O.toCone 135
  have ncH : O.nn (EnstH2.cH K) := O.nn_add _ _ (O.nn_mul _ _ two (O.nn_mul _ _ three n135)) (O.nn_mul _ _ two n135)
  have smallB := le_trans' K O.toCone _ _ _ (le_mul_nn K O.toCone _ _ _ (O.nn_mul _ _ ncH (O.nn_sq ι)) q) smallA
  have bA := TruncSmallP.a_bound_P K O inv mul_inv h10 l kz hd h1 M hM ι h ν Aa hh hν hν0 A Pm hne hA smallA hQA
  have bB := TruncSmallP.a_bound_P K O inv mul_inv h10 (l.filter (lowB Rc kz)) kz (pw_filter kz (lowB Rc kz) l hd) h1 M
    (fun p hp => hM p (mem_of_mem_filter (lowB Rc kz) p l hp)) ι h ν Aa hh hν hν0 B Pm hne hB smallB (le_trans' K O.toCone _ _ _ q hQA)
  have b3 := b_bound_P K O inv mul_inv h10 l kz hd h1 M hM ι h ν Bb hh hν hν0 A Pm hne hA small3 hQ3
  have t := TruncRate3P.trunc_rate3_P K O inv mul_inv h10 l kz hd h1 M hM Rc R' t0 hRM ι h ν Aa Aa Aa iR hh hν hAa hAa hAa hiRn hiR
    A B Pm hadd hsub hne hA (fun t r _ => hB t r) (fun t => (bA t).2) (fun t => (bA t).1) (fun t => (bB t).1) Bb hBb b3 hβc T
  rw [qd_zero K ν h kz (l.filter (lowB Rc kz)) (lowB Rc kz) A B hB0, zero_add' K] at t
  exact t

end Gen

end TruncStart3P

#print axioms TruncStart3P.b_bound_P
#print axioms TruncStart3P.trunc_start3_P

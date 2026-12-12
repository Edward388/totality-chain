/-
  ns/TruncStart3.lean — T37 cycle 1780 (goal G852j): TruncRate3 for small H² and H³ data, with the coarse scheme
  started at the restriction B_0 = A_0|_N. Q₃ = νB + hν²B₄ (B = Σw³|a|², B₄ = Σw⁴|a|²):
    b_bound       c₃ι²Q₃(0) ≤ ν³, Q₃(0) ≤ ν·Bb  ⇒  B(A_t) ≤ Bb for all t   (EnstH3.h3_global)
    trunc_start3  with the H² hypotheses of TruncStart as well:
                  ν^T Q_d(T) ≤ (ν + hα)^T · T·h·S,  every term of S carrying 1/(R+1)² (Zb = Ab = Aa),
  uniformly in the fine truncation l; α depends on R', Aa only.
  Lean 4 core plus ns/TruncRate3, ns/TruncStart, ns/EnstH3.
-/
import ns.TruncRate3
import ns.TruncStart
import ns.EnstH3

namespace TruncStart3
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge FourierGalerkin GalerkinForce ForceBound ForceSob
  ModeCount CubeCount ForceUniform NormCompare EnstStep EnstGlobal EnstGalerkin ForceTwoScale ForceBilin EnstDiff
  ForceDiff TruncError TruncBound RestrStep GronwallSource EnstGronwall WeightSplit LatticeSum TruncCauchy TruncSmall
  TruncStart TruncRate3

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}
variable (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one) (h10 : K.one ≠ K.zero)

def QH3 (ν h : R) (kz : I → Mode) (L : List I) (a : Nat → I → V3 R) (t : Nat) : R :=
  Q K ν h (fun t => lsum K (fun p => K.mul (K.mul (wt K kz p) (K.mul (wt K kz p) (wt K kz p))) (dot3 K (a t p) (a t p))) L)
    (fun t => lsum K (fun p => K.mul (K.mul (K.mul (wt K kz p) (wt K kz p)) (K.mul (wt K kz p) (wt K kz p)))
      (dot3 K (a t p) (a t p))) L) t

include mul_inv h10 in
theorem b_bound (L : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) L)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (M : Nat) (hM : ∀ p, p ∈ L → nrm (kz p) ≤ M + 1)
    (ι h ν Bb : R) (hh : O.nn h) (hν : O.nn ν) (hν0 : ν ≠ K.zero) (a : Nat → I → V3 R)
    (hs : ∀ t r, Step K h ν (wt K kz r) (a (t + 1) r) (a t r) (Nl K L (TriadSparse.delta K kz) ι (kv K kz) (a t) (a t) r))
    (small : Le K O.toCone (K.mul (K.mul (EnstH3.c3 K) (K.mul ι ι)) (QH3 K ν h kz L a 0)) (K.mul ν (K.mul ν ν)))
    (hQ : Le K O.toCone (QH3 K ν h kz L a 0) (K.mul ν Bb)) (t : Nat) :
    Le K O.toCone (Bl K kz L (a t)) Bb := by
  have g := EnstH3.h3_global K O inv mul_inv h10 L kz hd h1 M hM ι h ν hh hν hν0 a
    (fun t r => Nl K L (TriadSparse.delta K kz) ι (kv K kz) (a t) (a t) r) (fun t => le_refl' K O.toCone _) hs small t
  have hw : ∀ r, O.nn (wt K kz r) := fun r => dot3_nn K O.toCone _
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
theorem trunc_start3 (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (M : Nat) (hM : ∀ p, p ∈ l → nrm (kz p) ≤ M + 1) (Rc R' t0 : Nat) (hRM : R' ≤ M)
    (ι h ν Aa Bb iR : R) (hh : O.nn h) (hν : O.nn ν) (hν0 : ν ≠ K.zero) (hAa : O.nn Aa) (hBb : O.nn Bb)
    (hiRn : O.nn iR) (hiR : K.mul (K.mul (castN K (Rc + 1)) (castN K (Rc + 1))) iR = K.one)
    (A B : Nat → I → V3 R)
    (hA : ∀ t r, Step K h ν (wt K kz r) (A (t + 1) r) (A t r) (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (A t) (A t) r))
    (hB : ∀ t r, Step K h ν (wt K kz r) (B (t + 1) r) (B t r)
      (Nl K (l.filter (lowB Rc kz)) (TriadSparse.delta K kz) ι (kv K kz) (B t) (B t) r))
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
  have bA := a_bound K O inv mul_inv h10 l kz hd h1 M hM ι h ν Aa hh hν hν0 A hA smallA hQA
  have bB := a_bound K O inv mul_inv h10 (l.filter (lowB Rc kz)) kz (pw_filter kz (lowB Rc kz) l hd) h1 M
    (fun p hp => hM p (mem_of_mem_filter (lowB Rc kz) p l hp)) ι h ν Aa hh hν hν0 B hB smallB (le_trans' K O.toCone _ _ _ q hQA)
  have b3 := b_bound K O inv mul_inv h10 l kz hd h1 M hM ι h ν Bb hh hν hν0 A hA small3 hQ3
  have t := trunc_rate3 K O inv mul_inv h10 l kz hd h1 M hM Rc R' t0 hRM ι h ν Aa Aa Aa iR hh hν hAa hAa hAa hiRn hiR
    A B hA (fun t r _ => hB t r) (fun t => (bA t).2) (fun t => (bA t).1) (fun t => (bB t).1) Bb hBb b3 hβc T
  rw [qd_zero K ν h kz (l.filter (lowB Rc kz)) (lowB Rc kz) A B hB0, zero_add' K] at t
  exact t

end Gen
end TruncStart3

#print axioms TruncStart3.b_bound
#print axioms TruncStart3.trunc_start3

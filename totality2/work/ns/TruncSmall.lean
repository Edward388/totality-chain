/-
  ns/TruncSmall.lean — T37 cycle 1772 (goal G852g, piece d): the truncation Cauchy estimate for small H² data, with
  every coefficient hypothesis of TruncRate discharged by the uniform H² bound (EnstH2.h2_global). If the l-scheme A and
  the l_N-scheme B (l_N = modes with |k|_∞ ≤ R) both start small, cH·ι²·Q_H2(0) ≤ ν³, and Q_H2(0) ≤ ν·Aa resp. ν·Ab, then
    a_bound      A(u_t) ≤ Aa and Z(u_t) ≤ Aa for all t   (νA_t ≤ Q_H2(t) ≤ Q_H2(0), Z ≤ A)
    trunc_small  ν^T Q_d(T) ≤ (ν + hα)^T (Q_d(0) + T·h·S)  with Zb = Aa in TruncRate's α and S,
  so S = O(Aa²(C₁/(R+1)² + C₂)) → 0 as R → ∞ (and C₂ → 0 by the internal cutoffs), uniformly in the truncation l.
  Lean 4 core plus ns/TruncRate, ns/EnstH2.
-/
import ns.TruncRate
import ns.EnstH2

namespace TruncSmall
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge FourierGalerkin GalerkinForce ForceBound ForceSob
  ModeCount CubeCount ForceUniform NormCompare EnstStep EnstGlobal EnstGalerkin ForceTwoScale ForceBilin EnstDiff
  ForceDiff TruncError TruncBound RestrStep GronwallSource EnstGronwall WeightSplit LatticeSum TruncCauchy

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}
variable (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one) (h10 : K.one ≠ K.zero)

def QH (ν h : R) (kz : I → Mode) (L : List I) (a : Nat → I → V3 R) (t : Nat) : R :=
  Q K ν h (fun t => lsum K (fun p => K.mul (K.mul (wt K kz p) (wt K kz p)) (dot3 K (a t p) (a t p))) L)
    (fun t => lsum K (fun p => K.mul (K.mul (K.mul (wt K kz p) (wt K kz p)) (wt K kz p)) (dot3 K (a t p) (a t p))) L) t

include mul_inv h10 in
theorem a_bound (L : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) L)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (M : Nat) (hM : ∀ p, p ∈ L → nrm (kz p) ≤ M + 1)
    (ι h ν Aa : R) (hh : O.nn h) (hν : O.nn ν) (hν0 : ν ≠ K.zero) (a : Nat → I → V3 R)
    (hs : ∀ t r, Step K h ν (wt K kz r) (a (t + 1) r) (a t r) (Nl K L (TriadSparse.delta K kz) ι (kv K kz) (a t) (a t) r))
    (small : Le K O.toCone (K.mul (K.mul (EnstH2.cH K) (K.mul ι ι)) (QH K ν h kz L a 0)) (K.mul ν (K.mul ν ν)))
    (hQ : Le K O.toCone (QH K ν h kz L a 0) (K.mul ν Aa)) (t : Nat) :
    Le K O.toCone (Al K kz L (a t)) Aa ∧ Le K O.toCone (Zl K kz L (a t)) Aa := by
  have g := EnstH2.h2_global K O inv mul_inv h10 L kz hd h1 M hM ι h ν hh hν hν0 a
    (fun t r => Nl K L (TriadSparse.delta K kz) ι (kv K kz) (a t) (a t) r) (fun t => le_refl' K O.toCone _) hs small t
  have hB : O.nn (lsum K (fun p => K.mul (K.mul (K.mul (wt K kz p) (wt K kz p)) (wt K kz p)) (dot3 K (a t p) (a t p))) L) :=
    lsum_nn K O.toCone _ (fun p => O.nn_mul _ _ (O.nn_mul _ _ (O.nn_sq _) (dot3_nn K O.toCone _)) (dot3_nn K O.toCone _)) L
  have e1 : Le K O.toCone (K.mul ν (Al K kz L (a t))) (QH K ν h kz L a t) :=
    ⟨_, O.nn_mul _ _ (O.nn_mul _ _ hh (O.nn_sq ν)) hB, rfl⟩
  have hA : Le K O.toCone (Al K kz L (a t)) Aa :=
    EnstGlobal.le_of_mul_le K O ν _ _ hν hν0 (le_trans' K O.toCone _ _ _ e1 (le_trans' K O.toCone _ _ _ g hQ))
  exact ⟨hA, le_trans' K O.toCone _ _ _ (EnstH2.Z_le_A K O kz h1 L (a t)) hA⟩

include mul_inv h10 in
theorem trunc_small (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (M : Nat) (hM : ∀ p, p ∈ l → nrm (kz p) ≤ M + 1) (Rc R' t0 : Nat) (hRM : R' ≤ M)
    (ι h ν Aa Ab iR : R) (hh : O.nn h) (hν : O.nn ν) (hν0 : ν ≠ K.zero) (hAa : O.nn Aa) (hAb : O.nn Ab)
    (hiRn : O.nn iR) (hiR : K.mul (K.mul (castN K (Rc + 1)) (castN K (Rc + 1))) iR = K.one)
    (A B : Nat → I → V3 R)
    (hA : ∀ t r, Step K h ν (wt K kz r) (A (t + 1) r) (A t r) (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (A t) (A t) r))
    (hB : ∀ t r, Step K h ν (wt K kz r) (B (t + 1) r) (B t r)
      (Nl K (l.filter (lowB Rc kz)) (TriadSparse.delta K kz) ι (kv K kz) (B t) (B t) r))
    (smallA : Le K O.toCone (K.mul (K.mul (EnstH2.cH K) (K.mul ι ι)) (QH K ν h kz l A 0)) (K.mul ν (K.mul ν ν)))
    (hQA : Le K O.toCone (QH K ν h kz l A 0) (K.mul ν Aa))
    (smallB : Le K O.toCone (K.mul (K.mul (EnstH2.cH K) (K.mul ι ι)) (QH K ν h kz (l.filter (lowB Rc kz)) B 0))
      (K.mul ν (K.mul ν ν)))
    (hQB : Le K O.toCone (QH K ν h kz (l.filter (lowB Rc kz)) B 0) (K.mul ν Ab))
    (hβc : Le K O.toCone (K.mul (K.mul (two' K) (K.mul (two' K) (two' K))) (K.mul (K.mul ι ι) (K.mul (C2' K inv R' t0) Aa)))
      (K.mul ν ν)) (T : Nat) :
    Le K O.toCone (K.mul (pwr K ν T)
        (Q K ν h (fun t => Zl K kz (l.filter (lowB Rc kz)) (dF K (restr K (lowB Rc kz) (A t)) (B t)))
          (fun t => Al K kz (l.filter (lowB Rc kz)) (dF K (restr K (lowB Rc kz) (A t)) (B t))) T))
      (K.mul (pwr K (K.add ν (K.mul h
          (K.add (K.mul (K.mul (two' K) (K.mul (two' K) (two' K))) (K.mul (K.mul ι ι) (K.mul (C1' K inv R') Aa)))
            (K.mul (K.mul (two' K) (two' K)) (K.mul (K.mul ι ι) (K.mul (castN K 135) Ab)))))) T)
        (K.add (Q K ν h (fun t => Zl K kz (l.filter (lowB Rc kz)) (dF K (restr K (lowB Rc kz) (A t)) (B t)))
          (fun t => Al K kz (l.filter (lowB Rc kz)) (dF K (restr K (lowB Rc kz) (A t)) (B t))) 0)
          (K.mul (castN K T) (K.mul h (K.mul (two' K)
            (K.add
              (K.mul (two' K) (K.add
                (K.mul (two' K) (K.mul (K.mul ι ι) (K.mul (K.mul Aa iR) (K.mul (C1' K inv R') Aa))))
                (K.mul (two' K) (K.mul (K.mul ι ι) (K.mul Aa (K.mul (C2' K inv R' t0) Aa))))))
              (K.mul (two' K) (K.mul (K.mul ι ι) (K.mul Aa (K.mul (castN K 135) (K.mul Aa iR))))))))))) := by
  have bA := a_bound K O inv mul_inv h10 l kz hd h1 M hM ι h ν Aa hh hν hν0 A hA smallA hQA
  have bB := a_bound K O inv mul_inv h10 (l.filter (lowB Rc kz)) kz (pw_filter kz (lowB Rc kz) l hd) h1 M
    (fun p hp => hM p (mem_of_mem_filter (lowB Rc kz) p l hp)) ι h ν Ab hh hν hν0 B hB smallB hQB
  exact TruncRate.trunc_rate K O inv mul_inv h10 l kz hd h1 M hM Rc R' t0 hRM ι h ν Aa Aa Ab iR hh hν hAa hAa hAb hiRn hiR
    A B hA (fun t r _ => hB t r) (fun t => (bA t).2) (fun t => (bA t).1) (fun t => (bB t).1) hβc T

end Gen
end TruncSmall

#print axioms TruncSmall.a_bound
#print axioms TruncSmall.trunc_small

/-
  ns/TruncUniform0.lean — T37 cycle 1866 (goal G859b, piece b): TruncUniform without B_0 = A_0|_N.
    trunc_uniform0       the coarse scheme B starts from any small state (cH·ι²·Q₂(B, 0) ≤ ν³, Q₂(B, 0) ≤ ν·Aa):
                         ν²·Q_d(n) ≤ ν²·Q_d(0) + iR·κ·2Q₂(A, 0)  for every n
    trunc_uniform0_from  the same for the schemes shifted by t₂ (A(t₂ + ·), B(t₂ + ·)), so the initial difference
                         Q_d(0) is the difference at time t₂ left by a finite-time estimate on [0, t₂].
  Lean 4 core plus ns/TruncUniform, ns/TruncDamp0.
-/
import ns.TruncUniform
import ns.TruncDamp0

namespace TruncUniform0
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge FourierGalerkin GalerkinForce ForceBound ForceSob
  ModeCount CubeCount ForceUniform NormCompare EnstStep EnstGlobal EnstGalerkin ForceTwoScale ForceBilin EnstDiff
  ForceDiff TruncError TruncBound RestrStep GronwallSource EnstGronwall WeightSplit LatticeSum TruncCauchy TruncSmall
  TruncStart TruncRate3 TruncStart3 SchemeTele TruncDampSum TruncUniform

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}
variable (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one) (h10 : K.one ≠ K.zero)

include mul_inv h10 in
theorem trunc_uniform0 (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (M : Nat) (hM : ∀ p, p ∈ l → nrm (kz p) ≤ M + 1) (Rc R' t0 : Nat) (hRM : R' ≤ M)
    (ι h ν Aa iR : R) (hh : O.nn h) (hν : O.nn ν) (hν0 : ν ≠ K.zero) (hAa : O.nn Aa)
    (hiRn : O.nn iR) (hiR : K.mul (K.mul (castN K (Rc + 1)) (castN K (Rc + 1))) iR = K.one)
    (A B : Nat → I → V3 R)
    (hA : ∀ t r, Step K h ν (wt K kz r) (A (t + 1) r) (A t r) (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (A t) (A t) r))
    (hB : ∀ t r, Step K h ν (wt K kz r) (B (t + 1) r) (B t r)
      (Nl K (l.filter (lowB Rc kz)) (TriadSparse.delta K kz) ι (kv K kz) (B t) (B t) r))
    (hQA : Le K O.toCone (QH K ν h kz l A 0) (K.mul ν Aa))
    (smallB : Le K O.toCone (K.mul (K.mul (EnstH2.cH K) (K.mul ι ι)) (QH K ν h kz (l.filter (lowB Rc kz)) B 0)) (K.mul ν (K.mul ν ν)))
    (hQB : Le K O.toCone (QH K ν h kz (l.filter (lowB Rc kz)) B 0) (K.mul ν Aa))
    (hsm : Le K O.toCone (K.add (K.add (K.mul (K.mul (two' K) (K.mul (two' K) (two' K))) (K.mul (K.mul ι ι) (K.mul (C1' K inv R') Aa))) (K.mul (K.mul (two' K) (two' K)) (K.mul (K.mul ι ι) (K.mul (castN K 135) Aa))))
      (K.mul (K.mul (two' K) (K.mul (two' K) (two' K))) (K.mul (K.mul ι ι) (K.mul (C2' K inv R' t0) Aa)))) (K.mul ν ν)) (n : Nat)
    (small2 : Le K O.toCone (K.mul (K.add (K.mul (EnstH2.cH K) (K.mul ι ι)) (K.mul (EnstH2.cH K) (K.mul ι ι))) (QH K ν h kz l A 0))
      (K.mul ν (K.mul ν ν))) :
    Le K O.toCone (K.mul (K.mul ν ν) (Q K ν h (fun t => Zl K kz (l.filter (lowB Rc kz)) (dF K (restr K (lowB Rc kz) (A t)) (B t)))
        (fun t => Al K kz (l.filter (lowB Rc kz)) (dF K (restr K (lowB Rc kz) (A t)) (B t))) n))
      (K.add (K.mul (K.mul ν ν) (Q K ν h (fun t => Zl K kz (l.filter (lowB Rc kz)) (dF K (restr K (lowB Rc kz) (A t)) (B t)))
        (fun t => Al K kz (l.filter (lowB Rc kz)) (dF K (restr K (lowB Rc kz) (A t)) (B t))) 0)) (K.mul (K.mul iR (K.mul (two' K) (K.add (K.mul (two' K) (K.add (K.mul (two' K) (K.mul (K.mul ι ι) (K.mul (C1' K inv R') Aa))) (K.mul (two' K) (K.mul (K.mul ι ι) (K.mul (C2' K inv R' t0) Aa))))) (K.mul (two' K) (K.mul (K.mul ι ι) (K.mul Aa (castN K 135))))))) (K.mul (K.add K.one K.one) (QH K ν h kz l A 0)))) := by
  have two : O.nn (K.add K.one K.one) := O.nn_add _ _ (RatModel.nn_one' K O.toCone) (RatModel.nn_one' K O.toCone)
  have three : O.nn (K.add (K.add K.one K.one) K.one) := O.nn_add _ _ two (RatModel.nn_one' K O.toCone)
  have n135 : O.nn (castN K 135) := RatModel.nn_cast K O.toCone 135
  have ncH : O.nn (EnstH2.cH K) := O.nn_add _ _ (O.nn_mul _ _ two (O.nn_mul _ _ three n135)) (O.nn_mul _ _ two n135)
  have nc : O.nn (K.mul (EnstH2.cH K) (K.mul ι ι)) := O.nn_mul _ _ ncH (O.nn_sq ι)
  have hw : ∀ r, O.nn (wt K kz r) := fun r => dot3_nn K O.toCone _
  have hQ0 : O.nn (QH K ν h kz l A 0) :=
    O.nn_add _ _ (O.nn_mul _ _ hν (lsum_nn K O.toCone _ (fun p => O.nn_mul _ _ (O.nn_sq _) (dot3_nn K O.toCone _)) l))
      (O.nn_mul _ _ (O.nn_mul _ _ hh (O.nn_sq ν))
        (lsum_nn K O.toCone _ (fun p => O.nn_mul _ _ (O.nn_mul _ _ (O.nn_sq _) (hw p)) (dot3_nn K O.toCone _)) l))
  have smallA : Le K O.toCone (K.mul (K.mul (EnstH2.cH K) (K.mul ι ι)) (QH K ν h kz l A 0)) (K.mul ν (K.mul ν ν)) :=
    le_trans' K O.toCone _ _ _ ⟨K.mul (K.mul (EnstH2.cH K) (K.mul ι ι)) (QH K ν h kz l A 0), O.nn_mul _ _ nc hQ0,
      by lib_ring⟩ small2
  have n2 : O.nn (two' K) := two
  have hiv : O.nn (iv K inv (R' + 1)) := iv_nn K O inv mul_inv h10 R'
  have nC1 : O.nn (C1' K inv R') := O.nn_add _ _ (O.nn_mul _ _ (RatModel.nn_cast K O.toCone _) (RatModel.nn_one' K O.toCone))
    (O.nn_mul _ _ (RatModel.nn_cast K O.toCone _) hiv)
  have nC2 : O.nn (C2' K inv R' t0) := O.nn_add _ _ (O.nn_mul _ _ (RatModel.nn_cast K O.toCone _) (O.nn_sq _))
    (O.nn_mul _ _ (RatModel.nn_cast K O.toCone _) hiv)
  have nii : O.nn (K.mul ι ι) := O.nn_sq ι
  have nkap : O.nn (K.mul (two' K) (K.add (K.mul (two' K) (K.add (K.mul (two' K) (K.mul (K.mul ι ι) (K.mul (C1' K inv R') Aa))) (K.mul (two' K) (K.mul (K.mul ι ι) (K.mul (C2' K inv R' t0) Aa))))) (K.mul (two' K) (K.mul (K.mul ι ι) (K.mul Aa (castN K 135)))))) :=
    O.nn_mul _ _ n2 (O.nn_add _ _ (O.nn_mul _ _ n2 (O.nn_add _ _ (O.nn_mul _ _ n2 (O.nn_mul _ _ nii (O.nn_mul _ _ nC1 hAa)))
      (O.nn_mul _ _ n2 (O.nn_mul _ _ nii (O.nn_mul _ _ nC2 hAa))))) (O.nn_mul _ _ n2 (O.nn_mul _ _ nii (O.nn_mul _ _ hAa n135))))
  have hS : ∀ t, Le K O.toCone (St K inv kz l R' t0 ι Aa iR A t) (K.mul (K.mul iR (K.mul (two' K) (K.add (K.mul (two' K) (K.add (K.mul (two' K) (K.mul (K.mul ι ι) (K.mul (C1' K inv R') Aa))) (K.mul (two' K) (K.mul (K.mul ι ι) (K.mul (C2' K inv R' t0) Aa))))) (K.mul (two' K) (K.mul (K.mul ι ι) (K.mul Aa (castN K 135))))))) (Bl K kz l (A t))) := by
    intro t
    obtain ⟨d, hdn, hde⟩ := A_le_B K O kz h1 l (A t)
    refine ⟨K.mul (K.mul iR (K.add (K.mul (K.mul (two' K) (K.mul (two' K) (two' K))) (K.mul (K.mul ι ι) (K.mul (C1' K inv R') Aa)))
      (K.mul (K.mul (two' K) (two' K)) (K.mul (K.mul ι ι) (K.mul Aa (castN K 135)))))) d,
      O.nn_mul _ _ (O.nn_mul _ _ hiRn (O.nn_add _ _ (O.nn_mul _ _ (O.nn_mul _ _ n2 (O.nn_mul _ _ n2 n2)) (O.nn_mul _ _ nii (O.nn_mul _ _ nC1 hAa)))
        (O.nn_mul _ _ (O.nn_mul _ _ n2 n2) (O.nn_mul _ _ nii (O.nn_mul _ _ hAa n135))))) hdn, ?_⟩
    unfold St
    rw [← hde]
    generalize Al K kz l (A t) = Av
    generalize castN K 135 = c135
    lib_ring
  have t := TruncDamp0.trunc_damp_sum0 K O inv mul_inv h10 l kz hd h1 M hM Rc R' t0 hRM ι h ν Aa iR hh hν hν0 hAa hiRn hiR A B hA hB smallA hQA smallB hQB hsm n
  have hs := IntForce.tsum_le K O h hh _ _ hS n
  rw [tsum_hc K h (K.mul iR (K.mul (two' K) (K.add (K.mul (two' K) (K.add (K.mul (two' K) (K.mul (K.mul ι ι) (K.mul (C1' K inv R') Aa))) (K.mul (two' K) (K.mul (K.mul ι ι) (K.mul (C2' K inv R' t0) Aa))))) (K.mul (two' K) (K.mul (K.mul ι ι) (K.mul Aa (castN K 135))))))) (fun t => Bl K kz l (A t)) n] at hs
  have d : Le K O.toCone (K.mul (K.mul h (K.mul ν ν)) (sumN K (fun t => Bl K kz l (A t)) n))
      (K.mul (K.add K.one K.one) (QH K ν h kz l A 0)) := diss_B K O inv mul_inv h10 l kz hd h1 M hM ι h ν hh hν hν0 A hA small2 n
  have u := le_trans' K O.toCone _ _ _ t (le_add' K O.toCone _ _ _ _ (le_refl' K O.toCone _) hs)
  have t2 := le_mul_nn K O.toCone (K.mul ν ν) _ _ (O.nn_sq ν) u
  refine le_trans' K O.toCone _ _ _ t2 (le_trans' K O.toCone _ _ _ ⟨K.zero, O.nn_zero, ?_⟩
    (le_add' K O.toCone _ _ _ _ (le_refl' K O.toCone _)
    (le_mul_nn K O.toCone (K.mul iR (K.mul (two' K) (K.add (K.mul (two' K) (K.add (K.mul (two' K) (K.mul (K.mul ι ι) (K.mul (C1' K inv R') Aa))) (K.mul (two' K) (K.mul (K.mul ι ι) (K.mul (C2' K inv R' t0) Aa))))) (K.mul (two' K) (K.mul (K.mul ι ι) (K.mul Aa (castN K 135))))))) _ _ (O.nn_mul _ _ hiRn nkap) d)))
  generalize sumN K (fun t => Bl K kz l (A t)) n = X
  generalize castN K 135 = c135
  lib_ring

include mul_inv h10 in
theorem trunc_uniform0_from (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (M : Nat) (hM : ∀ p, p ∈ l → nrm (kz p) ≤ M + 1) (Rc R' t0 : Nat) (hRM : R' ≤ M)
    (ι h ν Aa iR : R) (hh : O.nn h) (hν : O.nn ν) (hν0 : ν ≠ K.zero) (hAa : O.nn Aa)
    (hiRn : O.nn iR) (hiR : K.mul (K.mul (castN K (Rc + 1)) (castN K (Rc + 1))) iR = K.one)
    (A B : Nat → I → V3 R) (t2 : Nat)
    (hA : ∀ t r, Step K h ν (wt K kz r) (A (t + 1) r) (A t r) (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (A t) (A t) r))
    (hB : ∀ t r, Step K h ν (wt K kz r) (B (t + 1) r) (B t r)
      (Nl K (l.filter (lowB Rc kz)) (TriadSparse.delta K kz) ι (kv K kz) (B t) (B t) r))
    (hQA : Le K O.toCone (QH K ν h kz l (fun t => A (t2 + t)) 0) (K.mul ν Aa))
    (smallB : Le K O.toCone (K.mul (K.mul (EnstH2.cH K) (K.mul ι ι)) (QH K ν h kz (l.filter (lowB Rc kz)) (fun t => B (t2 + t)) 0)) (K.mul ν (K.mul ν ν)))
    (hQB : Le K O.toCone (QH K ν h kz (l.filter (lowB Rc kz)) (fun t => B (t2 + t)) 0) (K.mul ν Aa))
    (hsm : Le K O.toCone (K.add (K.add (K.mul (K.mul (two' K) (K.mul (two' K) (two' K))) (K.mul (K.mul ι ι) (K.mul (C1' K inv R') Aa))) (K.mul (K.mul (two' K) (two' K)) (K.mul (K.mul ι ι) (K.mul (castN K 135) Aa))))
      (K.mul (K.mul (two' K) (K.mul (two' K) (two' K))) (K.mul (K.mul ι ι) (K.mul (C2' K inv R' t0) Aa)))) (K.mul ν ν)) (n : Nat)
    (small2 : Le K O.toCone (K.mul (K.add (K.mul (EnstH2.cH K) (K.mul ι ι)) (K.mul (EnstH2.cH K) (K.mul ι ι))) (QH K ν h kz l (fun t => A (t2 + t)) 0))
      (K.mul ν (K.mul ν ν))) :
    Le K O.toCone (K.mul (K.mul ν ν) (Q K ν h (fun t => Zl K kz (l.filter (lowB Rc kz)) (dF K (restr K (lowB Rc kz) (A (t2 + t))) (B (t2 + t))))
        (fun t => Al K kz (l.filter (lowB Rc kz)) (dF K (restr K (lowB Rc kz) (A (t2 + t))) (B (t2 + t)))) n))
      (K.add (K.mul (K.mul ν ν) (Q K ν h (fun t => Zl K kz (l.filter (lowB Rc kz)) (dF K (restr K (lowB Rc kz) (A (t2 + t))) (B (t2 + t))))
        (fun t => Al K kz (l.filter (lowB Rc kz)) (dF K (restr K (lowB Rc kz) (A (t2 + t))) (B (t2 + t)))) 0))
      (K.mul (K.mul iR (K.mul (two' K) (K.add (K.mul (two' K) (K.add (K.mul (two' K) (K.mul (K.mul ι ι) (K.mul (C1' K inv R') Aa))) (K.mul (two' K) (K.mul (K.mul ι ι) (K.mul (C2' K inv R' t0) Aa))))) (K.mul (two' K) (K.mul (K.mul ι ι) (K.mul Aa (castN K 135))))))) (K.mul (K.add K.one K.one) (QH K ν h kz l (fun t => A (t2 + t)) 0)))) :=
  trunc_uniform0 K O inv mul_inv h10 l kz hd h1 M hM Rc R' t0 hRM ι h ν Aa iR hh hν hν0 hAa hiRn hiR
    (fun t => A (t2 + t)) (fun t => B (t2 + t)) (fun t r => hA (t2 + t) r) (fun t r => hB (t2 + t) r) hQA smallB hQB hsm n small2

end Gen
end TruncUniform0

#print axioms TruncUniform0.trunc_uniform0
#print axioms TruncUniform0.trunc_uniform0_from

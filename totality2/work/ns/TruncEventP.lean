/-
  ns/TruncEventP.lean — T37 (goal G859c2-s3z-6): eventual small-data truncation Cauchy bound for the projected scheme.
  For a per-mode projection Pm (additive, difference-compatible, nonexpansive) and energy-neutral projected forces, the
  fine scheme A (modes l) and the coarse scheme B (modes l_N, |k|_∞ ≤ R) each reach a time with
  κ₂·Q_H2 ≤ ν³ after which Q_H2 does not increase (EventH2K.h2_eventual_k, from the CFL data only). At the later of the
  two times t₂ both are small, and TruncUniform0P.trunc_uniform0_from_P gives the truncation bound for all n:
    trunc_event_P   ∃ t₂, ∀ n, ν²·Q_d(t₂ + n) ≤ ν²·Q_d(t₂) + κ·2·Q_H2(A, t₂)
  (κ the explicit truncation constant, O(1/(R+1)²)). Waiting times and bounds do not depend on the truncation.
  Lean 4 core plus ns/TruncUniform0P, ns/EventH2K.
-/
import ns.TruncUniform0P
import ns.EventH2K

namespace TruncEventP
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge FourierGalerkin GalerkinForce ForceBound ForceSob
  ModeCount CubeCount ForceUniform NormCompare EnstStep EnstGlobal EnstGalerkin ForceTwoScale ForceBilin EnstDiff
  ForceDiff TruncError TruncBound RestrStep GronwallSource EnstGronwall WeightSplit LatticeSum TruncCauchy TruncSmall
  TruncStart TruncRate3 TruncStart3 SchemeTele TruncDampSum TruncUniform TruncUniform0 CFLStep CFLGlobal

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}
variable (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one) (h10 : K.one ≠ K.zero)

/-- From κ·Q ≤ ν³ and ν² ≤ κ·Aa (κ ≠ 0): Q ≤ ν·Aa. -/
theorem q_le_aa (κ ν Aa q : R) (hκ : O.nn κ) (hκ0 : κ ≠ K.zero) (hν : O.nn ν)
    (h : Le K O.toCone (K.mul κ q) (K.mul ν (K.mul ν ν))) (ha : Le K O.toCone (K.mul ν ν) (K.mul κ Aa)) :
    Le K O.toCone q (K.mul ν Aa) := by
  have e : Le K O.toCone (K.mul ν (K.mul ν ν)) (K.mul κ (K.mul ν Aa)) := by
    have t := le_mul_nn K O.toCone ν _ _ hν ha
    have e2 : K.mul ν (K.mul κ Aa) = K.mul κ (K.mul ν Aa) := by lib_ring
    rw [e2] at t
    exact t
  exact EnstGlobal.le_of_mul_le K O κ _ _ hκ hκ0 (le_trans' K O.toCone _ _ _ h e)

/-- From c ≤ κ, q ≥ 0 and κ·q ≤ ν³: c·q ≤ ν³. -/
theorem c_le (c κ ν q : R) (hq : O.nn q) (hc : Le K O.toCone c κ)
    (h : Le K O.toCone (K.mul κ q) (K.mul ν (K.mul ν ν))) : Le K O.toCone (K.mul c q) (K.mul ν (K.mul ν ν)) :=
  le_trans' K O.toCone _ _ _ (le_mul_right' K O.toCone hc hq) h

include mul_inv h10 in
theorem trunc_event_P (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (M : Nat) (hM : ∀ p, p ∈ l → nrm (kz p) ≤ M + 1) (Rc R' t0 : Nat) (hRM : R' ≤ M)
    (ι h ν Aa iR κ2 : R) (hh : O.nn h) (hν : O.nn ν) (hh0 : h ≠ K.zero) (hν0 : ν ≠ K.zero) (hι0 : ι ≠ K.zero)
    (hAa : O.nn Aa) (hiRn : O.nn iR) (hiR : K.mul (K.mul (castN K (Rc + 1)) (castN K (Rc + 1))) iR = K.one)
    (hκ2 : O.nn κ2) (hκ0 : κ2 ≠ K.zero)
    (hκ : Le K O.toCone (K.add (K.mul (EnstH2.cH K) (K.mul ι ι)) (K.mul (EnstH2.cH K) (K.mul ι ι))) κ2)
    (hAk : Le K O.toCone (K.mul ν ν) (K.mul κ2 Aa))
    (hstepM : Le K O.toCone (K.mul (K.mul h ν) (cM K M)) K.one)
    (A B : Nat → I → V3 R)
    (Pm : I → V3 R → V3 R) (hadd : ∀ r x y, Pm r (add3 K x y) = add3 K (Pm r x) (Pm r y))
    (hsub : ∀ r x y, Pm r (sub3 K x y) = sub3 K (Pm r x) (Pm r y))
    (hne : ∀ r x, Le K O.toCone (dot3 K (Pm r x) (Pm r x)) (dot3 K x x))
    (hA : ∀ t r, Step K h ν (wt K kz r) (A (t + 1) r) (A t r) (Pm r (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (A t) (A t) r)))
    (hB : ∀ t r, Step K h ν (wt K kz r) (B (t + 1) r) (B t r)
      (Pm r (Nl K (l.filter (lowB Rc kz)) (TriadSparse.delta K kz) ι (kv K kz) (B t) (B t) r)))
    (EsA : R) (hEsA : O.nn EsA)
    (hneutA : ∀ t, lsum K (fun r => dot3 K (Pm r (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (A t) (A t) r)) (A t r)) l = K.zero)
    (hcflA : Le K O.toCone (beta K M ι h ν EsA) (K.mul h ν))
    (h0A : Le K O.toCone (K.add (lsum K (fun r => dot3 K (A 0 r) (A 0 r)) l)
      (K.mul (beta K M ι h ν EsA) (lsum K (fun r => K.mul (wt K kz r) (dot3 K (A 0 r) (A 0 r))) l))) EsA) (nA : Nat)
    (htime1A : Le K O.toCone
      (K.mul (K.add K.one K.one) (K.mul (K.add (K.mul (castN K 135) (K.mul ι ι)) (K.mul (castN K 135) (K.mul ι ι)))
        (K.add (lsum K (fun r => dot3 K (A 0 r) (A 0 r)) l)
          (K.mul (K.mul h ν) (lsum K (fun r => K.mul (wt K kz r) (dot3 K (A 0 r) (A 0 r))) l)))))
      (K.mul (K.mul ν ν) (K.mul (castN K (nA + 1)) (K.mul h ν))))
    (EsB : R) (hEsB : O.nn EsB)
    (hneutB : ∀ t, lsum K (fun r => dot3 K (Pm r (Nl K (l.filter (lowB Rc kz)) (TriadSparse.delta K kz) ι (kv K kz) (B t) (B t) r)) (B t r)) (l.filter (lowB Rc kz)) = K.zero)
    (hcflB : Le K O.toCone (beta K M ι h ν EsB) (K.mul h ν))
    (h0B : Le K O.toCone (K.add (lsum K (fun r => dot3 K (B 0 r) (B 0 r)) (l.filter (lowB Rc kz)))
      (K.mul (beta K M ι h ν EsB) (lsum K (fun r => K.mul (wt K kz r) (dot3 K (B 0 r) (B 0 r))) (l.filter (lowB Rc kz))))) EsB) (nB : Nat)
    (htime1B : Le K O.toCone
      (K.mul (K.add K.one K.one) (K.mul (K.add (K.mul (castN K 135) (K.mul ι ι)) (K.mul (castN K 135) (K.mul ι ι)))
        (K.add (lsum K (fun r => dot3 K (B 0 r) (B 0 r)) (l.filter (lowB Rc kz)))
          (K.mul (K.mul h ν) (lsum K (fun r => K.mul (wt K kz r) (dot3 K (B 0 r) (B 0 r))) (l.filter (lowB Rc kz)))))))
      (K.mul (K.mul ν ν) (K.mul (castN K (nB + 1)) (K.mul h ν))))
    (n2 : Nat)
    (htime2 : Le K O.toCone (K.mul (K.add K.one K.one) κ2)
      (K.mul (K.mul (castN K 135) (K.mul ι ι)) (K.mul (castN K (n2 + 1)) (K.mul h ν))))
    (hsm : Le K O.toCone (K.add (K.add (K.mul (K.mul (two' K) (K.mul (two' K) (two' K))) (K.mul (K.mul ι ι) (K.mul (C1' K inv R') Aa))) (K.mul (K.mul (two' K) (two' K)) (K.mul (K.mul ι ι) (K.mul (castN K 135) Aa))))
      (K.mul (K.mul (two' K) (K.mul (two' K) (two' K))) (K.mul (K.mul ι ι) (K.mul (C2' K inv R' t0) Aa)))) (K.mul ν ν)) :
    ∃ t2, ∀ n : Nat,
    Le K O.toCone (K.mul (K.mul ν ν) (Q K ν h (fun t => Zl K kz (l.filter (lowB Rc kz)) (dF K (restr K (lowB Rc kz) (A (t2 + t))) (B (t2 + t))))
        (fun t => Al K kz (l.filter (lowB Rc kz)) (dF K (restr K (lowB Rc kz) (A (t2 + t))) (B (t2 + t)))) n))
      (K.add (K.mul (K.mul ν ν) (Q K ν h (fun t => Zl K kz (l.filter (lowB Rc kz)) (dF K (restr K (lowB Rc kz) (A (t2 + t))) (B (t2 + t))))
        (fun t => Al K kz (l.filter (lowB Rc kz)) (dF K (restr K (lowB Rc kz) (A (t2 + t))) (B (t2 + t)))) 0))
      (K.mul (K.mul iR (K.mul (two' K) (K.add (K.mul (two' K) (K.add (K.mul (two' K) (K.mul (K.mul ι ι) (K.mul (C1' K inv R') Aa))) (K.mul (two' K) (K.mul (K.mul ι ι) (K.mul (C2' K inv R' t0) Aa))))) (K.mul (two' K) (K.mul (K.mul ι ι) (K.mul Aa (castN K 135))))))) (K.mul (K.add K.one K.one) (QH K ν h kz l (fun t => A (t2 + t)) 0)))) := by
  have hw : ∀ r, O.nn (wt K kz r) := fun r => dot3_nn K O.toCone _
  have two : O.nn (K.add K.one K.one) := O.nn_add _ _ (RatModel.nn_one' K O.toCone) (RatModel.nn_one' K O.toCone)
  have three : O.nn (K.add (K.add K.one K.one) K.one) := O.nn_add _ _ two (RatModel.nn_one' K O.toCone)
  have n135 : O.nn (castN K 135) := RatModel.nn_cast K O.toCone 135
  have ncH : O.nn (EnstH2.cH K) := O.nn_add _ _ (O.nn_mul _ _ two (O.nn_mul _ _ three n135)) (O.nn_mul _ _ two n135)
  have nc : O.nn (K.mul (EnstH2.cH K) (K.mul ι ι)) := O.nn_mul _ _ ncH (O.nn_sq ι)
  have hκle : Le K O.toCone (K.mul (EnstH2.cH K) (K.mul ι ι)) κ2 :=
    le_trans' K O.toCone _ _ _ ⟨_, nc, rfl⟩ hκ
  have hdN := pw_filter kz (lowB Rc kz) l hd
  have hMN : ∀ p, p ∈ (l.filter (lowB Rc kz)) → nrm (kz p) ≤ M + 1 := fun p hp => hM p (mem_of_mem_filter (lowB Rc kz) p l hp)
  have ⟨tA, gA, mA⟩ := EventH2K.h2_eventual_k K O inv mul_inv h10 l kz hd h1 M hM ι h ν EsA hh hν hh0 hν0 hι0 hEsA
    κ2 hκ2 hκle hstepM A (fun t r => Pm r (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (A t) (A t) r)) hA hneutA
    (fun t => ForceBound.lsum_le K O.toCone _ _ (fun r => hne r _) l)
    (fun t => ForceBound.lsum_le K O.toCone _ _ (fun r => le_mul_nn K O.toCone (wt K kz r) _ _ (hw r) (hne r _)) l)
    hcflA h0A nA n2 htime1A htime2
  have ⟨tB, gB, mB⟩ := EventH2K.h2_eventual_k K O inv mul_inv h10 (l.filter (lowB Rc kz)) kz hdN h1 M hMN ι h ν EsB hh hν hh0 hν0 hι0 hEsB
    κ2 hκ2 hκle hstepM B (fun t r => Pm r (Nl K (l.filter (lowB Rc kz)) (TriadSparse.delta K kz) ι (kv K kz) (B t) (B t) r)) hB hneutB
    (fun t => ForceBound.lsum_le K O.toCone _ _ (fun r => hne r _) (l.filter (lowB Rc kz)))
    (fun t => ForceBound.lsum_le K O.toCone _ _ (fun r => le_mul_nn K O.toCone (wt K kz r) _ _ (hw r) (hne r _)) (l.filter (lowB Rc kz)))
    hcflB h0B nB n2 htime1B htime2
  have qn : ∀ (L : List I) (a : Nat → I → V3 R) (t : Nat), O.nn (QH K ν h kz L a t) := fun L a t =>
    O.nn_add _ _ (O.nn_mul _ _ hν (lsum_nn K O.toCone _ (fun p => O.nn_mul _ _ (O.nn_sq _) (dot3_nn K O.toCone _)) L))
      (O.nn_mul _ _ (O.nn_mul _ _ hh (O.nn_sq ν))
        (lsum_nn K O.toCone _ (fun p => O.nn_mul _ _ (O.nn_mul _ _ (O.nn_sq _) (hw p)) (dot3_nn K O.toCone _)) L))
  -- both small at t₂ = tA + tB
  have kA : Le K O.toCone (K.mul κ2 (QH K ν h kz l A (tA + tB))) (K.mul ν (K.mul ν ν)) :=
    le_trans' K O.toCone _ _ _ (le_mul_nn K O.toCone κ2 _ _ hκ2 (mA tB)) gA
  have mB' : Le K O.toCone (QH K ν h kz (l.filter (lowB Rc kz)) B (tA + tB)) (QH K ν h kz (l.filter (lowB Rc kz)) B tB) := by
    rw [Nat.add_comm tA tB]; exact mB tA
  have kB : Le K O.toCone (K.mul κ2 (QH K ν h kz (l.filter (lowB Rc kz)) B (tA + tB))) (K.mul ν (K.mul ν ν)) :=
    le_trans' K O.toCone _ _ _ (le_mul_nn K O.toCone κ2 _ _ hκ2 mB') gB
  refine ⟨tA + tB, fun n => ?_⟩
  exact TruncUniform0P.trunc_uniform0_from_P K O inv mul_inv h10 l kz hd h1 M hM Rc R' t0 hRM ι h ν Aa iR hh hν hν0 hAa
    hiRn hiR A B (tA + tB) Pm hadd hsub hne hA hB
    (q_le_aa K O κ2 ν Aa _ hκ2 hκ0 hν kA hAk)
    (c_le K O _ κ2 ν _ (qn _ _ _) hκle kB)
    (q_le_aa K O κ2 ν Aa _ hκ2 hκ0 hν kB hAk)
    hsm n
    (c_le K O _ κ2 ν _ (qn _ _ _) hκ kA)

end Gen

end TruncEventP

#print axioms TruncEventP.q_le_aa
#print axioms TruncEventP.c_le
#print axioms TruncEventP.trunc_event_P

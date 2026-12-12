/-
  ns/TruncL2P.lean — T37 (goal G859c2-s5a): the truncation Cauchy bounds of the projected scheme in the energy norm.
  With E_d(t) = Σ_{l_N} |A_t|_N − B_t|² (d = A|_N − B):
    E_le_Z        Σ|u|² ≤ Σ w|u|²   (w = |k|² ≥ 1)
    q_ge          ν·E_d(t) ≤ Q_d(t) = νZ_d(t) + hν²A_d(t)
    trunc_l2_P    small H² data, B_0 = A_0|_N:  ν³·E_d(n) ≤ (the bound of TruncUniformP.trunc_uniform_P), every n
    event_l2_P    CFL data: ∃ t₂, ∀ n, ν³·E_d(t₂ + n) ≤ (the bound of TruncEventP.trunc_event_P)
  so the coarse truncations converge in L² uniformly in time, at the rate O(1/(R+1)²) of the truncation constant.
  Lean 4 core plus ns/TruncUniformP, ns/TruncEventP, ns/CFLDecayG.
-/
import ns.TruncEventP
import ns.CFLDecayG

namespace TruncL2P
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge FourierGalerkin GalerkinForce ForceBound ForceSob
  ModeCount CubeCount ForceUniform NormCompare EnstStep EnstGlobal EnstGalerkin ForceTwoScale ForceBilin EnstDiff
  ForceDiff TruncError TruncBound RestrStep GronwallSource EnstGronwall WeightSplit LatticeSum TruncCauchy TruncSmall
  TruncStart TruncRate3 TruncStart3 SchemeTele TruncDampSum TruncUniform TruncUniform0 CFLStep CFLGlobal

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}
variable (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one) (h10 : K.one ≠ K.zero)

/-- Energy of the truncation difference. -/
def Ed (kz : I → Mode) (l : List I) (Rc : Nat) (A B : Nat → I → V3 R) (t : Nat) : R :=
  lsum K (fun p => dot3 K (dF K (restr K (lowB Rc kz) (A t)) (B t) p) (dF K (restr K (lowB Rc kz) (A t)) (B t) p))
    (l.filter (lowB Rc kz))

theorem E_le_Z (kz : I → Mode) (h1 : ∀ p, 1 ≤ nrm (kz p)) (L : List I) (u : I → V3 R) :
    Le K O.toCone (lsum K (fun p => dot3 K (u p) (u p)) L) (Zl K kz L u) := by
  refine ForceBound.lsum_le K O.toCone _ _ (fun p => ?_) L
  have t := le_mul_right' K O.toCone (CFLDecayG.wt_ge_one K O kz p (h1 p)) (dot3_nn K O.toCone (u p))
  have e : K.mul K.one (dot3 K (u p) (u p)) = dot3 K (u p) (u p) := by lib_ring
  rw [e] at t
  exact t

theorem q_ge (kz : I → Mode) (h1 : ∀ p, 1 ≤ nrm (kz p)) (l : List I) (Rc : Nat) (ν h : R) (hν : O.nn ν) (hh : O.nn h)
    (A B : Nat → I → V3 R) (n : Nat) :
    Le K O.toCone (K.mul ν (Ed K kz l Rc A B n))
      (Q K ν h (fun t => Zl K kz (l.filter (lowB Rc kz)) (dF K (restr K (lowB Rc kz) (A t)) (B t)))
        (fun t => Al K kz (l.filter (lowB Rc kz)) (dF K (restr K (lowB Rc kz) (A t)) (B t))) n) := by
  have a := le_mul_nn K O.toCone ν _ _ hν (E_le_Z K O kz h1 (l.filter (lowB Rc kz)) (dF K (restr K (lowB Rc kz) (A n)) (B n)))
  have hA : O.nn (Al K kz (l.filter (lowB Rc kz)) (dF K (restr K (lowB Rc kz) (A n)) (B n))) :=
    lsum_nn K O.toCone _ (fun r => O.nn_mul _ _ (O.nn_sq _) (dot3_nn K O.toCone _)) _
  exact le_trans' K O.toCone _ _ _ a ⟨_, O.nn_mul _ _ (O.nn_mul _ _ hh (O.nn_sq ν)) hA, rfl⟩

include mul_inv h10 in
theorem trunc_l2_P (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (M : Nat) (hM : ∀ p, p ∈ l → nrm (kz p) ≤ M + 1) (Rc R' t0 : Nat) (hRM : R' ≤ M)
    (ι h ν Aa iR : R) (hh : O.nn h) (hν : O.nn ν) (hν0 : ν ≠ K.zero) (hAa : O.nn Aa)
    (hiRn : O.nn iR) (hiR : K.mul (K.mul (castN K (Rc + 1)) (castN K (Rc + 1))) iR = K.one)
    (A B : Nat → I → V3 R)
    (Pm : I → V3 R → V3 R) (hadd : ∀ r x y, Pm r (add3 K x y) = add3 K (Pm r x) (Pm r y))
    (hsub : ∀ r x y, Pm r (sub3 K x y) = sub3 K (Pm r x) (Pm r y))
    (hne : ∀ r x, Le K O.toCone (dot3 K (Pm r x) (Pm r x)) (dot3 K x x))
    (hA : ∀ t r, Step K h ν (wt K kz r) (A (t + 1) r) (A t r) (Pm r (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (A t) (A t) r)))
    (hB : ∀ t r, Step K h ν (wt K kz r) (B (t + 1) r) (B t r)
      (Pm r (Nl K (l.filter (lowB Rc kz)) (TriadSparse.delta K kz) ι (kv K kz) (B t) (B t) r)))
    (hQA : Le K O.toCone (QH K ν h kz l A 0) (K.mul ν Aa))
    (hB0 : B 0 = restr K (lowB Rc kz) (A 0))
    (hsm : Le K O.toCone (K.add (K.add (K.mul (K.mul (two' K) (K.mul (two' K) (two' K))) (K.mul (K.mul ι ι) (K.mul (C1' K inv R') Aa))) (K.mul (K.mul (two' K) (two' K)) (K.mul (K.mul ι ι) (K.mul (castN K 135) Aa))))
      (K.mul (K.mul (two' K) (K.mul (two' K) (two' K))) (K.mul (K.mul ι ι) (K.mul (C2' K inv R' t0) Aa)))) (K.mul ν ν)) (n : Nat)
    (small2 : Le K O.toCone (K.mul (K.add (K.mul (EnstH2.cH K) (K.mul ι ι)) (K.mul (EnstH2.cH K) (K.mul ι ι))) (QH K ν h kz l A 0))
      (K.mul ν (K.mul ν ν))) :
    Le K O.toCone (K.mul (K.mul ν ν) (K.mul ν (Ed K kz l Rc A B n)))
      (K.mul (K.mul iR (K.mul (two' K) (K.add (K.mul (two' K) (K.add (K.mul (two' K) (K.mul (K.mul ι ι) (K.mul (C1' K inv R') Aa))) (K.mul (two' K) (K.mul (K.mul ι ι) (K.mul (C2' K inv R' t0) Aa))))) (K.mul (two' K) (K.mul (K.mul ι ι) (K.mul Aa (castN K 135))))))) (K.mul (K.add K.one K.one) (QH K ν h kz l A 0))) :=
  le_trans' K O.toCone _ _ _ (le_mul_nn K O.toCone (K.mul ν ν) _ _ (O.nn_sq ν) (q_ge K O kz h1 l Rc ν h hν hh A B n))
    (TruncUniformP.trunc_uniform_P K O inv mul_inv h10 l kz hd h1 M hM Rc R' t0 hRM ι h ν Aa iR hh hν hν0 hAa hiRn hiR
      A B Pm hadd hsub hne hA hB hQA hB0 hsm n small2)

include mul_inv h10 in
theorem event_l2_P (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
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
    Le K O.toCone (K.mul (K.mul ν ν) (K.mul ν (Ed K kz l Rc (fun t => A (t2 + t)) (fun t => B (t2 + t)) n)))
      (K.add (K.mul (K.mul ν ν) (Q K ν h (fun t => Zl K kz (l.filter (lowB Rc kz)) (dF K (restr K (lowB Rc kz) (A (t2 + t))) (B (t2 + t))))
        (fun t => Al K kz (l.filter (lowB Rc kz)) (dF K (restr K (lowB Rc kz) (A (t2 + t))) (B (t2 + t)))) 0))
      (K.mul (K.mul iR (K.mul (two' K) (K.add (K.mul (two' K) (K.add (K.mul (two' K) (K.mul (K.mul ι ι) (K.mul (C1' K inv R') Aa))) (K.mul (two' K) (K.mul (K.mul ι ι) (K.mul (C2' K inv R' t0) Aa))))) (K.mul (two' K) (K.mul (K.mul ι ι) (K.mul Aa (castN K 135))))))) (K.mul (K.add K.one K.one) (QH K ν h kz l (fun t => A (t2 + t)) 0)))) := by
  have ⟨t2, ht⟩ := TruncEventP.trunc_event_P K O inv mul_inv h10 l kz hd h1 M hM Rc R' t0 hRM ι h ν Aa iR κ2 hh hν hh0 hν0
    hι0 hAa hiRn hiR hκ2 hκ0 hκ hAk hstepM A B Pm hadd hsub hne hA hB EsA hEsA hneutA hcflA h0A nA htime1A
    EsB hEsB hneutB hcflB h0B nB htime1B n2 htime2 hsm
  exact ⟨t2, fun n => le_trans' K O.toCone _ _ _
    (le_mul_nn K O.toCone (K.mul ν ν) _ _ (O.nn_sq ν) (q_ge K O kz h1 l Rc ν h hν hh (fun t => A (t2 + t)) (fun t => B (t2 + t)) n))
    (ht n)⟩

end Gen

end TruncL2P

#print axioms TruncL2P.E_le_Z
#print axioms TruncL2P.q_ge
#print axioms TruncL2P.trunc_l2_P
#print axioms TruncL2P.event_l2_P

/-
  ns/GlobalCauchyP.lean — T37 (goal G859c2-s5c): the truncation Cauchy bound of the projected scheme on all of [0, ∞),
  from the H² energy bounds of the two truncations with linear growth (the window hypotheses of LargeCauchyP for every
  time) and the CFL data of TruncEventP. There is a time t₂ such that
    on [0, t₂]   the Gronwall window bound of LargeCauchyP.large_cauchy_P (window length n = t₂) holds, and
    after t₂     the uniform bound of TruncEventP.trunc_event_P holds,
  so every time is covered (global_cauchy_P).
  Lean 4 core plus ns/LargeCauchyP, ns/TruncEventP.
-/
import ns.LargeCauchyP
import ns.TruncEventP

namespace GlobalCauchyP
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge FourierGalerkin GalerkinForce ForceBound ForceSob
  ModeCount CubeCount ForceUniform NormCompare EnstStep EnstGlobal EnstGalerkin ForceTwoScale ForceBilin EnstDiff
  ForceDiff TruncError TruncBound RestrStep GronwallSource EnstGronwall WeightSplit LatticeSum TruncCauchy TruncRate
  TruncSmall TruncStart TruncRate3 TruncStart3 SchemeTele TruncDampSum TruncUniform TruncUniform0 CFLStep CFLGlobal

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}
variable (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one) (h10 : K.one ≠ K.zero)

include mul_inv h10 in
/-- **Truncation Cauchy for every time: window bound on [0, t₂], uniform bound after t₂.** -/
theorem global_cauchy_P (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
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
      (K.mul (K.mul (two' K) (K.mul (two' K) (two' K))) (K.mul (K.mul ι ι) (K.mul (C2' K inv R' t0) Aa)))) (K.mul ν ν))
    (Zb : R) (hZb : O.nn Zb) (Aw Bw : Nat → R) (hAw : ∀ n, O.nn (Aw n)) (hBw : ∀ n, O.nn (Bw n))
    (hZA : ∀ t, Le K O.toCone (Zl K kz l (A t)) Zb)
    (εA εB DA DB EA EB : R) (hεA : O.nn εA) (hεB : O.nn εB) (hDA : O.nn DA) (hDB : O.nn DB)
    (hEA : ∀ t, Le K O.toCone (K.add (K.mul ν (Al K kz l (A t)))
      (K.mul (K.mul h εA) (lsum K (fun p => K.mul (K.mul (K.mul (wt K kz p) (wt K kz p)) (wt K kz p)) (dot3 K (A t p) (A t p))) l)))
      (K.add EA (K.mul (castN K t) (K.mul h DA))))
    (hEB : ∀ t, Le K O.toCone (K.add (K.mul ν (Al K kz (l.filter (lowB Rc kz)) (B t)))
      (K.mul (K.mul h εB) (lsum K (fun p => K.mul (K.mul (K.mul (wt K kz p) (wt K kz p)) (wt K kz p)) (dot3 K (B t p) (B t p)))
        (l.filter (lowB Rc kz)))))
      (K.add EB (K.mul (castN K t) (K.mul h DB))))
    (hAw_def : ∀ n, Aw n = K.mul (K.add EA (K.mul (castN K n) (K.mul h DA))) (inv ν))
    (hBw_def : ∀ n, Bw n = K.mul (K.add EB (K.mul (castN K n) (K.mul h DB))) (inv ν))
    (hβc : Le K O.toCone (K.mul (K.mul (two' K) (K.mul (two' K) (two' K))) (K.mul (K.mul ι ι) (K.mul (C2' K inv R' t0) Zb)))
      (K.mul ν ν)) :
    ∃ t2, (∀ T : Nat, T ≤ t2 →
    Le K O.toCone (K.mul (pwr K ν T)
        (Q K ν h (fun t => Zl K kz (l.filter (lowB Rc kz)) (dF K (restr K (lowB Rc kz) (A t)) (B t)))
          (fun t => Al K kz (l.filter (lowB Rc kz)) (dF K (restr K (lowB Rc kz) (A t)) (B t))) T))
      (K.mul (pwr K (K.add ν (K.mul h
          (K.add (K.mul (K.mul (two' K) (K.mul (two' K) (two' K))) (K.mul (K.mul ι ι) (K.mul (C1' K inv R') Zb)))
            (K.mul (K.mul (two' K) (two' K)) (K.mul (K.mul ι ι) (K.mul (castN K 135) (Bw t2))))))) T)
        (K.add (Q K ν h (fun t => Zl K kz (l.filter (lowB Rc kz)) (dF K (restr K (lowB Rc kz) (A t)) (B t)))
          (fun t => Al K kz (l.filter (lowB Rc kz)) (dF K (restr K (lowB Rc kz) (A t)) (B t))) 0)
          (K.mul (castN K T) (K.mul h (K.mul (two' K)
            (K.add
              (K.mul (two' K) (K.add
                (K.mul (two' K) (K.mul (K.mul ι ι) (K.mul (K.mul (Aw t2) iR) (K.mul (C1' K inv R') Zb))))
                (K.mul (two' K) (K.mul (K.mul ι ι) (K.mul (Aw t2) (K.mul (C2' K inv R' t0) Zb))))))
              (K.mul (two' K) (K.mul (K.mul ι ι) (K.mul (Aw t2) (K.mul (castN K 135) (K.mul (Aw t2) iR)))))))))))) ∧
    ∀ n : Nat,
    Le K O.toCone (K.mul (K.mul ν ν) (Q K ν h (fun t => Zl K kz (l.filter (lowB Rc kz)) (dF K (restr K (lowB Rc kz) (A (t2 + t))) (B (t2 + t))))
        (fun t => Al K kz (l.filter (lowB Rc kz)) (dF K (restr K (lowB Rc kz) (A (t2 + t))) (B (t2 + t)))) n))
      (K.add (K.mul (K.mul ν ν) (Q K ν h (fun t => Zl K kz (l.filter (lowB Rc kz)) (dF K (restr K (lowB Rc kz) (A (t2 + t))) (B (t2 + t))))
        (fun t => Al K kz (l.filter (lowB Rc kz)) (dF K (restr K (lowB Rc kz) (A (t2 + t))) (B (t2 + t)))) 0))
      (K.mul (K.mul iR (K.mul (two' K) (K.add (K.mul (two' K) (K.add (K.mul (two' K) (K.mul (K.mul ι ι) (K.mul (C1' K inv R') Aa))) (K.mul (two' K) (K.mul (K.mul ι ι) (K.mul (C2' K inv R' t0) Aa))))) (K.mul (two' K) (K.mul (K.mul ι ι) (K.mul Aa (castN K 135))))))) (K.mul (K.add K.one K.one) (QH K ν h kz l (fun t => A (t2 + t)) 0)))) := by
  have ⟨t2, ht⟩ := TruncEventP.trunc_event_P K O inv mul_inv h10 l kz hd h1 M hM Rc R' t0 hRM ι h ν Aa iR κ2 hh hν hh0 hν0
    hι0 hAa hiRn hiR hκ2 hκ0 hκ hAk hstepM A B Pm hadd hsub hne hA hB EsA hEsA hneutA hcflA h0A nA htime1A
    EsB hEsB hneutB hcflB h0B nB htime1B n2 htime2 hsm
  exact ⟨t2, fun T hT => LargeCauchyP.large_cauchy_P K O inv mul_inv h10 l kz hd h1 M hM Rc R' t0 hRM ι h ν Zb (Aw t2) (Bw t2) iR
    hh hν hZb (hAw t2) (hBw t2) hiRn hiR A B Pm hadd hsub hne hA (fun t r _ => hB t r) t2 (fun t _ => hZA t) εA εB DA DB EA EB hεA hεB hDA hDB
    hν0 (fun t _ => hEA t) (fun t _ => hEB t) (hAw_def t2) (hBw_def t2) hβc T hT, ht⟩

end Gen

end GlobalCauchyP

#print axioms GlobalCauchyP.global_cauchy_P

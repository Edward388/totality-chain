/-
  ns/GlobalCondP.lean — T37 (goal G859c2-s5p): conditional whole-time truncation Cauchy bound for the projected scheme.
  The window chain (WindowClosedP: cutoff-uniform enstrophy and energy bounds on every window of length n up to
  time n·K′) bounds the truncation difference at time n·K′; the scalar gap condition at s = n·K′ (ChooseShiftP)
  bounds it at every later time (global_cond_P). The open part is thereby exactly the cutoff-uniform bounds on [0, s].
  Lean 4 core plus ns/WindowClosedP, ns/ChooseShiftP.
-/
import ns.WindowClosedP
import ns.ChooseShiftP

namespace GlobalCondP
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge FourierGalerkin GalerkinForce ForceBound ForceSob
  ModeCount CubeCount ForceUniform NormCompare EnstStep EnstGlobal EnstGalerkin ForceTwoScale ForceBilin EnstDiff
  ForceDiff TruncError TruncBound RestrStep GronwallSource EnstGronwall WeightSplit LatticeSum TruncCauchy TruncRate
  TruncSmall TruncStart TruncRate3 TruncStart3 SchemeTele TruncDampSum TruncUniform TruncUniform0 CFLStep CFLGlobal
  WindowClosed

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}
variable (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one) (h10 : K.one ≠ K.zero)

include mul_inv h10 in
/-- **Window chain up to s = n·K′ and the scalar gap condition at s.** -/
theorem global_cond_P (l : List I)
    (kz : I → Mode)
    (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p))
    (M : Nat)
    (hM : ∀ p, p ∈ l → nrm (kz p) ≤ M + 1)
    (Rc R' t0 : Nat)
    (hRM : R' ≤ M)
    (ι h ν Zb Aa Ab iR : R)
    (hh : O.nn h)
    (hν : O.nn ν)
    (hZb : O.nn Zb)
    (hAa : O.nn Aa)
    (hAb : O.nn Ab)
    (hiRn : O.nn iR)
    (hiR : K.mul (K.mul (castN K (Rc + 1)) (castN K (Rc + 1))) iR = K.one)
    (A B : Nat → I → V3 R)
    (Pm : I → V3 R → V3 R)
    (hadd : ∀ r x y, Pm r (add3 K x y) = add3 K (Pm r x) (Pm r y))
    (hsub : ∀ r x y, Pm r (sub3 K x y) = sub3 K (Pm r x) (Pm r y))
    (hne : ∀ r x, Le K O.toCone (dot3 K (Pm r x) (Pm r x)) (dot3 K x x))
    (hA : ∀ t r, Step K h ν (wt K kz r) (A (t + 1) r) (A t r) (Pm r (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (A t) (A t) r)))
    (hB : ∀ t r, Step K h ν (wt K kz r) (B (t + 1) r) (B t r)
      (Pm r (Nl K (l.filter (lowB Rc kz)) (TriadSparse.delta K kz) ι (kv K kz) (B t) (B t) r)))
    (n : Nat)
    (hZA : ∀ k t, t < n → Le K O.toCone (Zl K kz l (A (n * k + t))) Zb)
    (εA εB DA DB EA EB : R)
    (hεA : O.nn εA)
    (hεB : O.nn εB)
    (hDA : O.nn DA)
    (hDB : O.nn DB)
    (hν0 : ν ≠ K.zero)
    (hEA : ∀ k t, t ≤ n → Le K O.toCone (K.add (K.mul ν (Al K kz l (A (n * k + t))))
      (K.mul (K.mul h εA) (lsum K (fun p => K.mul (K.mul (K.mul (wt K kz p) (wt K kz p)) (wt K kz p))
        (dot3 K (A (n * k + t) p) (A (n * k + t) p))) l)))
      (K.add EA (K.mul (castN K t) (K.mul h DA))))
    (hEB : ∀ k t, t ≤ n → Le K O.toCone (K.add (K.mul ν (Al K kz (l.filter (lowB Rc kz)) (B (n * k + t))))
      (K.mul (K.mul h εB) (lsum K (fun p => K.mul (K.mul (K.mul (wt K kz p) (wt K kz p)) (wt K kz p))
        (dot3 K (B (n * k + t) p) (B (n * k + t) p))) (l.filter (lowB Rc kz)))))
      (K.add EB (K.mul (castN K t) (K.mul h DB))))
    (hAa_def : Aa = K.mul (K.add EA (K.mul (castN K n) (K.mul h DA))) (inv ν))
    (hAb_def : Ab = K.mul (K.add EB (K.mul (castN K n) (K.mul h DB))) (inv ν))
    (hβc : Le K O.toCone (K.mul (K.mul (two' K) (K.mul (two' K) (two' K))) (K.mul (K.mul ι ι) (K.mul (C2' K inv R' t0) Zb)))
      (K.mul ν ν))
    (S0 : R)
    (hS0def : S0 = K.mul (castN K n) (K.mul h (K.mul (two' K)
            (K.add
              (K.mul (two' K) (K.add
                (K.mul (two' K) (K.mul (K.mul ι ι) (K.mul (K.mul Aa iR) (K.mul (C1' K inv R') Zb))))
                (K.mul (two' K) (K.mul (K.mul ι ι) (K.mul Aa (K.mul (C2' K inv R' t0) Zb))))))
              (K.mul (two' K) (K.mul (K.mul ι ι) (K.mul Aa (K.mul (castN K 135) (K.mul Aa iR)))))))))
    (iν : R)
    (hνi : K.mul ν iν = K.one)
    (hiν : O.nn iν)
    (m k : Nat)
    (hn : n = m * k)
    (ha : O.nn (K.mul (K.mul h (K.add (K.mul (K.mul (two' K) (K.mul (two' K) (two' K))) (K.mul (K.mul ι ι) (K.mul (C1' K inv R') Zb)))
            (K.mul (K.mul (two' K) (two' K)) (K.mul (K.mul ι ι) (K.mul (castN K 135) Ab))))) iν))
    (hm : Le K O.toCone (K.mul (K.add K.one K.one) (K.mul (castN K m) (K.mul (K.mul h (K.add (K.mul (K.mul (two' K) (K.mul (two' K) (two' K))) (K.mul (K.mul ι ι) (K.mul (C1' K inv R') Zb)))
            (K.mul (K.mul (two' K) (two' K)) (K.mul (K.mul ι ι) (K.mul (castN K 135) Ab))))) iν))) K.one)
    (hS0 : O.nn S0)
    (hk : 1 ≤ k)
    (K' : Nat)
    (Mm₂ : Nat)
    (hMm₂ : ∀ p, p ∈ l → nrm (kz p) ≤ Mm₂ + 2)
    (Rd₂ td₂ : Nat)
    (hRd₂ : Rd₂ ≤ Mm₂ + 1)
    (Zb₂ ZbB₂ : R)
    (hZb₂ : O.nn Zb₂)
    (hZbB₂ : O.nn ZbB₂)
    (choiceA₂ : Le K O.toCone (K.mul (EnstLocalGalerkin.cc K ι (EnstLocalGalerkin.C2 K inv Rd₂ td₂)) Zb₂) (K.mul ν ν))
    (hZ0A₂ : K.mul ν Zb₂ = K.add (EnstGlobal.Q K ν h (EnstGalerkin.Zs K l kz (fun t => A ((n * K') + t))) (EnstGalerkin.As K l kz (fun t => A ((n * K') + t))) 0)
      (EnstGlobal.Q K ν h (EnstGalerkin.Zs K l kz (fun t => A ((n * K') + t))) (EnstGalerkin.As K l kz (fun t => A ((n * K') + t))) 0))
    (choiceB₂ : Le K O.toCone (K.mul (EnstLocalGalerkin.cc K ι (EnstLocalGalerkin.C2 K inv Rd₂ td₂)) ZbB₂) (K.mul ν ν))
    (hZ0B₂ : K.mul ν ZbB₂ = K.add (EnstGlobal.Q K ν h (EnstGalerkin.Zs K (l.filter (lowB Rc kz)) kz (fun t => B ((n * K') + t))) (EnstGalerkin.As K (l.filter (lowB Rc kz)) kz (fun t => B ((n * K') + t))) 0)
      (EnstGlobal.Q K ν h (EnstGalerkin.Zs K (l.filter (lowB Rc kz)) kz (fun t => B ((n * K') + t))) (EnstGalerkin.As K (l.filter (lowB Rc kz)) kz (fun t => B ((n * K') + t))) 0))
    (h9₂ : castN K 9 ≠ K.zero)
    (S₂ : R)
    (hS₂ : S₂ = K.mul (K.mul ι ι) (K.add (AgmonCollapse.k1 K (castN K 3) (castN K 9) (castN K 108)) (K.mul (AgmonCollapse.k2 K (castN K 9) (castN K 108)) (K.add K.one (castN K 2)))))
    (hSn₂ : O.nn S₂)
    (hS0₂ : S₂ ≠ K.zero)
    (hβc₂ : Le K O.toCone (K.mul (K.mul (two' K) (K.mul (two' K) (two' K))) (K.mul (K.mul ι ι) (K.mul (C2' K inv R' t0) Zb₂)))
      (K.mul ν ν))
    (Aa₂ κ2₂ : R)
    (hh0₂ : h ≠ K.zero)
    (hι0₂ : ι ≠ K.zero)
    (hAa₂ : O.nn Aa₂)
    (hκ2₂ : O.nn κ2₂)
    (hκ0₂ : κ2₂ ≠ K.zero)
    (hκ₂ : Le K O.toCone (K.add (K.mul (EnstH2.cH K) (K.mul ι ι)) (K.mul (EnstH2.cH K) (K.mul ι ι))) κ2₂)
    (hAk₂ : Le K O.toCone (K.mul ν ν) (K.mul κ2₂ Aa₂))
    (hstepM₂ : Le K O.toCone (K.mul (K.mul h ν) (cM K M)) K.one)
    (EsA₂ : R)
    (hEsA₂ : O.nn EsA₂)
    (hneutA₂ : ∀ t, lsum K (fun r => dot3 K (Pm r (Nl K l (TriadSparse.delta K kz) ι (kv K kz) ((fun t => A ((n * K') + t)) t) ((fun t => A ((n * K') + t)) t) r)) ((fun t => A ((n * K') + t)) t r)) l = K.zero)
    (hcflA₂ : Le K O.toCone (beta K M ι h ν EsA₂) (K.mul h ν))
    (h0A₂ : Le K O.toCone (K.add (lsum K (fun r => dot3 K ((fun t => A ((n * K') + t)) 0 r) ((fun t => A ((n * K') + t)) 0 r)) l)
      (K.mul (beta K M ι h ν EsA₂) (lsum K (fun r => K.mul (wt K kz r) (dot3 K ((fun t => A ((n * K') + t)) 0 r) ((fun t => A ((n * K') + t)) 0 r))) l))) EsA₂)
    (nA₂ : Nat)
    (htime1A₂ : Le K O.toCone
      (K.mul (K.add K.one K.one) (K.mul (K.add (K.mul (castN K 135) (K.mul ι ι)) (K.mul (castN K 135) (K.mul ι ι)))
        (K.add (lsum K (fun r => dot3 K ((fun t => A ((n * K') + t)) 0 r) ((fun t => A ((n * K') + t)) 0 r)) l)
          (K.mul (K.mul h ν) (lsum K (fun r => K.mul (wt K kz r) (dot3 K ((fun t => A ((n * K') + t)) 0 r) ((fun t => A ((n * K') + t)) 0 r))) l)))))
      (K.mul (K.mul ν ν) (K.mul (castN K (nA₂ + 1)) (K.mul h ν))))
    (EsB₂ : R)
    (hEsB₂ : O.nn EsB₂)
    (hneutB₂ : ∀ t, lsum K (fun r => dot3 K (Pm r (Nl K (l.filter (lowB Rc kz)) (TriadSparse.delta K kz) ι (kv K kz) ((fun t => B ((n * K') + t)) t) ((fun t => B ((n * K') + t)) t) r)) ((fun t => B ((n * K') + t)) t r)) (l.filter (lowB Rc kz)) = K.zero)
    (hcflB₂ : Le K O.toCone (beta K M ι h ν EsB₂) (K.mul h ν))
    (h0B₂ : Le K O.toCone (K.add (lsum K (fun r => dot3 K ((fun t => B ((n * K') + t)) 0 r) ((fun t => B ((n * K') + t)) 0 r)) (l.filter (lowB Rc kz)))
      (K.mul (beta K M ι h ν EsB₂) (lsum K (fun r => K.mul (wt K kz r) (dot3 K ((fun t => B ((n * K') + t)) 0 r) ((fun t => B ((n * K') + t)) 0 r))) (l.filter (lowB Rc kz))))) EsB₂)
    (nB₂ : Nat)
    (htime1B₂ : Le K O.toCone
      (K.mul (K.add K.one K.one) (K.mul (K.add (K.mul (castN K 135) (K.mul ι ι)) (K.mul (castN K 135) (K.mul ι ι)))
        (K.add (lsum K (fun r => dot3 K ((fun t => B ((n * K') + t)) 0 r) ((fun t => B ((n * K') + t)) 0 r)) (l.filter (lowB Rc kz)))
          (K.mul (K.mul h ν) (lsum K (fun r => K.mul (wt K kz r) (dot3 K ((fun t => B ((n * K') + t)) 0 r) ((fun t => B ((n * K') + t)) 0 r))) (l.filter (lowB Rc kz)))))))
      (K.mul (K.mul ν ν) (K.mul (castN K (nB₂ + 1)) (K.mul h ν))))
    (n2₂ : Nat)
    (htime2₂ : Le K O.toCone (K.mul (K.add K.one K.one) κ2₂)
      (K.mul (K.mul (castN K 135) (K.mul ι ι)) (K.mul (castN K (n2₂ + 1)) (K.mul h ν))))
    (hsm₂ : Le K O.toCone (K.add (K.add (K.mul (K.mul (two' K) (K.mul (two' K) (two' K))) (K.mul (K.mul ι ι) (K.mul (C1' K inv R') Aa₂))) (K.mul (K.mul (two' K) (two' K)) (K.mul (K.mul ι ι) (K.mul (castN K 135) Aa₂))))
      (K.mul (K.mul (two' K) (K.mul (two' K) (two' K))) (K.mul (K.mul ι ι) (K.mul (C2' K inv R' t0) Aa₂)))) (K.mul ν ν))
    (hnB₂ : Le K O.toCone (K.mul (castN K ((nA₂ + 1 + n2₂) + (nB₂ + 1 + n2₂))) (K.mul h (K.mul (EnstLocalGalerkin.cc K ι (EnstLocalGalerkin.C1 K inv Rd₂))
      (K.mul ZbB₂ ZbB₂)))) (EnstGlobal.Q K ν h (EnstGalerkin.Zs K (l.filter (lowB Rc kz)) kz (fun t => B ((n * K') + t))) (EnstGalerkin.As K (l.filter (lowB Rc kz)) kz (fun t => B ((n * K') + t))) 0))
    (hnA₂ : Le K O.toCone (K.mul (castN K ((nA₂ + 1 + n2₂) + (nB₂ + 1 + n2₂))) (K.mul h (K.mul (EnstLocalGalerkin.cc K ι (EnstLocalGalerkin.C1 K inv Rd₂))
      (K.mul Zb₂ Zb₂)))) (EnstGlobal.Q K ν h (EnstGalerkin.Zs K l kz (fun t => A ((n * K') + t))) (EnstGalerkin.As K l kz (fun t => A ((n * K') + t))) 0)) :
    (Le K O.toCone ((Q K ν h (fun t => Zl K kz (l.filter (lowB Rc kz)) (dF K (restr K (lowB Rc kz) (A t)) (B t)))
          (fun t => Al K kz (l.filter (lowB Rc kz)) (dF K (restr K (lowB Rc kz) (A t)) (B t)))) (n * K'))
      (K.mul (pwr K (pwr K (K.add K.one K.one) k) K') (K.add ((Q K ν h (fun t => Zl K kz (l.filter (lowB Rc kz)) (dF K (restr K (lowB Rc kz) (A t)) (B t)))
          (fun t => Al K kz (l.filter (lowB Rc kz)) (dF K (restr K (lowB Rc kz) (A t)) (B t)))) (n * 0)) (K.mul (pwr K (K.add K.one K.one) k) S0)))) ∧
    ((∃ Aa₂ Ab : R, O.nn Aa₂ ∧ O.nn Ab ∧ ∀ T : Nat, T ≤ ((nA₂ + 1 + n2₂) + (nB₂ + 1 + n2₂)) →
    Le K O.toCone (K.mul (pwr K ν T)
        (Q K ν h (fun t => Zl K kz (l.filter (lowB Rc kz)) (dF K (restr K (lowB Rc kz) ((fun t => A ((n * K') + t)) t)) ((fun t => B ((n * K') + t)) t)))
          (fun t => Al K kz (l.filter (lowB Rc kz)) (dF K (restr K (lowB Rc kz) ((fun t => A ((n * K') + t)) t)) ((fun t => B ((n * K') + t)) t))) T))
      (K.mul (pwr K (K.add ν (K.mul h
          (K.add (K.mul (K.mul (two' K) (K.mul (two' K) (two' K))) (K.mul (K.mul ι ι) (K.mul (C1' K inv R') Zb₂)))
            (K.mul (K.mul (two' K) (two' K)) (K.mul (K.mul ι ι) (K.mul (castN K 135) Ab)))))) T)
        (K.add (Q K ν h (fun t => Zl K kz (l.filter (lowB Rc kz)) (dF K (restr K (lowB Rc kz) ((fun t => A ((n * K') + t)) t)) ((fun t => B ((n * K') + t)) t)))
          (fun t => Al K kz (l.filter (lowB Rc kz)) (dF K (restr K (lowB Rc kz) ((fun t => A ((n * K') + t)) t)) ((fun t => B ((n * K') + t)) t))) 0)
          (K.mul (castN K T) (K.mul h (K.mul (two' K)
            (K.add
              (K.mul (two' K) (K.add
                (K.mul (two' K) (K.mul (K.mul ι ι) (K.mul (K.mul Aa₂ iR) (K.mul (C1' K inv R') Zb₂))))
                (K.mul (two' K) (K.mul (K.mul ι ι) (K.mul Aa₂ (K.mul (C2' K inv R' t0) Zb₂))))))
              (K.mul (two' K) (K.mul (K.mul ι ι) (K.mul Aa₂ (K.mul (castN K 135) (K.mul Aa₂ iR)))))))))))) ∧
    ∃ t2, t2 ≤ ((nA₂ + 1 + n2₂) + (nB₂ + 1 + n2₂)) ∧ ∀ m : Nat,
    Le K O.toCone (K.mul (K.mul ν ν) (Q K ν h (fun t => Zl K kz (l.filter (lowB Rc kz)) (dF K (restr K (lowB Rc kz) ((fun t => A ((n * K') + t)) (t2 + t))) ((fun t => B ((n * K') + t)) (t2 + t))))
        (fun t => Al K kz (l.filter (lowB Rc kz)) (dF K (restr K (lowB Rc kz) ((fun t => A ((n * K') + t)) (t2 + t))) ((fun t => B ((n * K') + t)) (t2 + t)))) m))
      (K.add (K.mul (K.mul ν ν) (Q K ν h (fun t => Zl K kz (l.filter (lowB Rc kz)) (dF K (restr K (lowB Rc kz) ((fun t => A ((n * K') + t)) (t2 + t))) ((fun t => B ((n * K') + t)) (t2 + t))))
        (fun t => Al K kz (l.filter (lowB Rc kz)) (dF K (restr K (lowB Rc kz) ((fun t => A ((n * K') + t)) (t2 + t))) ((fun t => B ((n * K') + t)) (t2 + t)))) 0))
      (K.mul (K.mul iR (K.mul (two' K) (K.add (K.mul (two' K) (K.add (K.mul (two' K) (K.mul (K.mul ι ι) (K.mul (C1' K inv R') Aa₂))) (K.mul (two' K) (K.mul (K.mul ι ι) (K.mul (C2' K inv R' t0) Aa₂))))) (K.mul (two' K) (K.mul (K.mul ι ι) (K.mul Aa₂ (castN K 135))))))) (K.mul (K.add K.one K.one) (QH K ν h kz l (fun t => (fun t => A ((n * K') + t)) (t2 + t)) 0))))) :=
  ⟨WindowClosedP.large_closed_P K O inv mul_inv h10 l kz hd h1 M hM Rc R' t0 hRM ι h ν Zb Aa Ab iR hh hν hZb hAa hAb hiRn hiR A B Pm hadd hsub hne hA (fun t r _ => hB t r) n hZA εA εB DA DB EA EB hεA hεB hDA hDB hν0 hEA hEB hAa_def hAb_def hβc S0 hS0def iν hνi hiν m k hn ha hm hS0 hk K',
   ChooseShiftP.choose_shift_P K O inv mul_inv h10 l kz hd h1 M hM Rc R' t0 hRM Mm₂ hMm₂ Rd₂ td₂ hRd₂ ι h ν Zb₂ ZbB₂ iR hh hν hν0 hZb₂ hZbB₂ hiRn hiR A B (n * K') Pm hadd hsub hne hA hB choiceA₂ hZ0A₂ choiceB₂ hZ0B₂ h9₂ S₂ hS₂ hSn₂ hS0₂ hβc₂ Aa₂ κ2₂ hh0₂ hι0₂ hAa₂ hκ2₂ hκ0₂ hκ₂ hAk₂ hstepM₂ EsA₂ hEsA₂ hneutA₂ hcflA₂ h0A₂ nA₂ htime1A₂ EsB₂ hEsB₂ hneutB₂ hcflB₂ h0B₂ nB₂ htime1B₂ n2₂ htime2₂ hsm₂ hnB₂ hnA₂⟩

end Gen

end GlobalCondP

#print axioms GlobalCondP.global_cond_P

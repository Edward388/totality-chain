/-
  ns/ChooseShiftP.lean — T37 (goal G859c2-s5o): GapChooseP started at any time s. If the projected truncations step at
  every time and the data at time s satisfy the hypotheses of GapChooseP (the step counts n_A, n_B, n₂ chosen from the
  energy decay of the data at s and the two scalar inequalities hnA, hnB at s), then the truncation Cauchy bound holds
  at every time after s (choose_shift_P).
  Lean 4 core plus ns/GapChooseP.
-/
import ns.GapChooseP

namespace ChooseShiftP
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge FourierGalerkin GalerkinForce ForceBound ForceSob
  ModeCount CubeCount ForceUniform NormCompare EnstStep EnstGlobal EnstGalerkin ForceTwoScale ForceBilin EnstDiff
  ForceDiff TruncError TruncBound RestrStep GronwallSource EnstGronwall WeightSplit LatticeSum TruncCauchy TruncRate
  TruncSmall TruncStart TruncRate3 TruncStart3 SchemeTele TruncDampSum TruncUniform TruncUniform0 CFLStep CFLGlobal

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}
variable (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one) (h10 : K.one ≠ K.zero)

include mul_inv h10 in
/-- **The scalar gap condition at any time s gives the bound after s.** -/
theorem choose_shift_P (l : List I)
    (kz : I → Mode)
    (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p))
    (M : Nat)
    (hM : ∀ p, p ∈ l → nrm (kz p) ≤ M + 1)
    (Rc R' t0 : Nat)
    (hRM : R' ≤ M)
    (Mm : Nat)
    (hMm : ∀ p, p ∈ l → nrm (kz p) ≤ Mm + 2)
    (Rd td : Nat)
    (hRd : Rd ≤ Mm + 1)
    (ι h ν Zb ZbB iR : R)
    (hh : O.nn h)
    (hν : O.nn ν)
    (hν0 : ν ≠ K.zero)
    (hZb : O.nn Zb)
    (hZbB : O.nn ZbB)
    (hiRn : O.nn iR)
    (hiR : K.mul (K.mul (castN K (Rc + 1)) (castN K (Rc + 1))) iR = K.one)
    (A B : Nat → I → V3 R) (s : Nat)
    (Pm : I → V3 R → V3 R)
    (hadd : ∀ r x y, Pm r (add3 K x y) = add3 K (Pm r x) (Pm r y))
    (hsub : ∀ r x y, Pm r (sub3 K x y) = sub3 K (Pm r x) (Pm r y))
    (hne : ∀ r x, Le K O.toCone (dot3 K (Pm r x) (Pm r x)) (dot3 K x x))
    (hA : ∀ t r, Step K h ν (wt K kz r) (A (t + 1) r) (A t r) (Pm r (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (A t) (A t) r)))
    (hB : ∀ t r, Step K h ν (wt K kz r) (B (t + 1) r) (B t r)
      (Pm r (Nl K (l.filter (lowB Rc kz)) (TriadSparse.delta K kz) ι (kv K kz) (B t) (B t) r)))
    (choiceA : Le K O.toCone (K.mul (EnstLocalGalerkin.cc K ι (EnstLocalGalerkin.C2 K inv Rd td)) Zb) (K.mul ν ν))
    (hZ0A : K.mul ν Zb = K.add (EnstGlobal.Q K ν h (EnstGalerkin.Zs K l kz (fun t => A (s + t))) (EnstGalerkin.As K l kz (fun t => A (s + t))) 0)
      (EnstGlobal.Q K ν h (EnstGalerkin.Zs K l kz (fun t => A (s + t))) (EnstGalerkin.As K l kz (fun t => A (s + t))) 0))
    (choiceB : Le K O.toCone (K.mul (EnstLocalGalerkin.cc K ι (EnstLocalGalerkin.C2 K inv Rd td)) ZbB) (K.mul ν ν))
    (hZ0B : K.mul ν ZbB = K.add (EnstGlobal.Q K ν h (EnstGalerkin.Zs K (l.filter (lowB Rc kz)) kz (fun t => B (s + t))) (EnstGalerkin.As K (l.filter (lowB Rc kz)) kz (fun t => B (s + t))) 0)
      (EnstGlobal.Q K ν h (EnstGalerkin.Zs K (l.filter (lowB Rc kz)) kz (fun t => B (s + t))) (EnstGalerkin.As K (l.filter (lowB Rc kz)) kz (fun t => B (s + t))) 0))
    (h9 : castN K 9 ≠ K.zero)
    (S : R)
    (hS : S = K.mul (K.mul ι ι) (K.add (AgmonCollapse.k1 K (castN K 3) (castN K 9) (castN K 108)) (K.mul (AgmonCollapse.k2 K (castN K 9) (castN K 108)) (K.add K.one (castN K 2)))))
    (hSn : O.nn S)
    (hS0 : S ≠ K.zero)
    (hβc : Le K O.toCone (K.mul (K.mul (two' K) (K.mul (two' K) (two' K))) (K.mul (K.mul ι ι) (K.mul (C2' K inv R' t0) Zb)))
      (K.mul ν ν))
    (Aa κ2 : R)
    (hh0 : h ≠ K.zero)
    (hι0 : ι ≠ K.zero)
    (hAa : O.nn Aa)
    (hκ2 : O.nn κ2)
    (hκ0 : κ2 ≠ K.zero)
    (hκ : Le K O.toCone (K.add (K.mul (EnstH2.cH K) (K.mul ι ι)) (K.mul (EnstH2.cH K) (K.mul ι ι))) κ2)
    (hAk : Le K O.toCone (K.mul ν ν) (K.mul κ2 Aa))
    (hstepM : Le K O.toCone (K.mul (K.mul h ν) (cM K M)) K.one)
    (EsA : R)
    (hEsA : O.nn EsA)
    (hneutA : ∀ t, lsum K (fun r => dot3 K (Pm r (Nl K l (TriadSparse.delta K kz) ι (kv K kz) ((fun t => A (s + t)) t) ((fun t => A (s + t)) t) r)) ((fun t => A (s + t)) t r)) l = K.zero)
    (hcflA : Le K O.toCone (beta K M ι h ν EsA) (K.mul h ν))
    (h0A : Le K O.toCone (K.add (lsum K (fun r => dot3 K ((fun t => A (s + t)) 0 r) ((fun t => A (s + t)) 0 r)) l)
      (K.mul (beta K M ι h ν EsA) (lsum K (fun r => K.mul (wt K kz r) (dot3 K ((fun t => A (s + t)) 0 r) ((fun t => A (s + t)) 0 r))) l))) EsA)
    (nA : Nat)
    (htime1A : Le K O.toCone
      (K.mul (K.add K.one K.one) (K.mul (K.add (K.mul (castN K 135) (K.mul ι ι)) (K.mul (castN K 135) (K.mul ι ι)))
        (K.add (lsum K (fun r => dot3 K ((fun t => A (s + t)) 0 r) ((fun t => A (s + t)) 0 r)) l)
          (K.mul (K.mul h ν) (lsum K (fun r => K.mul (wt K kz r) (dot3 K ((fun t => A (s + t)) 0 r) ((fun t => A (s + t)) 0 r))) l)))))
      (K.mul (K.mul ν ν) (K.mul (castN K (nA + 1)) (K.mul h ν))))
    (EsB : R)
    (hEsB : O.nn EsB)
    (hneutB : ∀ t, lsum K (fun r => dot3 K (Pm r (Nl K (l.filter (lowB Rc kz)) (TriadSparse.delta K kz) ι (kv K kz) ((fun t => B (s + t)) t) ((fun t => B (s + t)) t) r)) ((fun t => B (s + t)) t r)) (l.filter (lowB Rc kz)) = K.zero)
    (hcflB : Le K O.toCone (beta K M ι h ν EsB) (K.mul h ν))
    (h0B : Le K O.toCone (K.add (lsum K (fun r => dot3 K ((fun t => B (s + t)) 0 r) ((fun t => B (s + t)) 0 r)) (l.filter (lowB Rc kz)))
      (K.mul (beta K M ι h ν EsB) (lsum K (fun r => K.mul (wt K kz r) (dot3 K ((fun t => B (s + t)) 0 r) ((fun t => B (s + t)) 0 r))) (l.filter (lowB Rc kz))))) EsB)
    (nB : Nat)
    (htime1B : Le K O.toCone
      (K.mul (K.add K.one K.one) (K.mul (K.add (K.mul (castN K 135) (K.mul ι ι)) (K.mul (castN K 135) (K.mul ι ι)))
        (K.add (lsum K (fun r => dot3 K ((fun t => B (s + t)) 0 r) ((fun t => B (s + t)) 0 r)) (l.filter (lowB Rc kz)))
          (K.mul (K.mul h ν) (lsum K (fun r => K.mul (wt K kz r) (dot3 K ((fun t => B (s + t)) 0 r) ((fun t => B (s + t)) 0 r))) (l.filter (lowB Rc kz)))))))
      (K.mul (K.mul ν ν) (K.mul (castN K (nB + 1)) (K.mul h ν))))
    (n2 : Nat)
    (htime2 : Le K O.toCone (K.mul (K.add K.one K.one) κ2)
      (K.mul (K.mul (castN K 135) (K.mul ι ι)) (K.mul (castN K (n2 + 1)) (K.mul h ν))))
    (hsm : Le K O.toCone (K.add (K.add (K.mul (K.mul (two' K) (K.mul (two' K) (two' K))) (K.mul (K.mul ι ι) (K.mul (C1' K inv R') Aa))) (K.mul (K.mul (two' K) (two' K)) (K.mul (K.mul ι ι) (K.mul (castN K 135) Aa))))
      (K.mul (K.mul (two' K) (K.mul (two' K) (two' K))) (K.mul (K.mul ι ι) (K.mul (C2' K inv R' t0) Aa)))) (K.mul ν ν))
    (hnB : Le K O.toCone (K.mul (castN K ((nA + 1 + n2) + (nB + 1 + n2))) (K.mul h (K.mul (EnstLocalGalerkin.cc K ι (EnstLocalGalerkin.C1 K inv Rd))
      (K.mul ZbB ZbB)))) (EnstGlobal.Q K ν h (EnstGalerkin.Zs K (l.filter (lowB Rc kz)) kz (fun t => B (s + t))) (EnstGalerkin.As K (l.filter (lowB Rc kz)) kz (fun t => B (s + t))) 0))
    (hnA : Le K O.toCone (K.mul (castN K ((nA + 1 + n2) + (nB + 1 + n2))) (K.mul h (K.mul (EnstLocalGalerkin.cc K ι (EnstLocalGalerkin.C1 K inv Rd))
      (K.mul Zb Zb)))) (EnstGlobal.Q K ν h (EnstGalerkin.Zs K l kz (fun t => A (s + t))) (EnstGalerkin.As K l kz (fun t => A (s + t))) 0)) :
    (∃ Aa Ab : R, O.nn Aa ∧ O.nn Ab ∧ ∀ T : Nat, T ≤ ((nA + 1 + n2) + (nB + 1 + n2)) →
    Le K O.toCone (K.mul (pwr K ν T)
        (Q K ν h (fun t => Zl K kz (l.filter (lowB Rc kz)) (dF K (restr K (lowB Rc kz) ((fun t => A (s + t)) t)) ((fun t => B (s + t)) t)))
          (fun t => Al K kz (l.filter (lowB Rc kz)) (dF K (restr K (lowB Rc kz) ((fun t => A (s + t)) t)) ((fun t => B (s + t)) t))) T))
      (K.mul (pwr K (K.add ν (K.mul h
          (K.add (K.mul (K.mul (two' K) (K.mul (two' K) (two' K))) (K.mul (K.mul ι ι) (K.mul (C1' K inv R') Zb)))
            (K.mul (K.mul (two' K) (two' K)) (K.mul (K.mul ι ι) (K.mul (castN K 135) Ab)))))) T)
        (K.add (Q K ν h (fun t => Zl K kz (l.filter (lowB Rc kz)) (dF K (restr K (lowB Rc kz) ((fun t => A (s + t)) t)) ((fun t => B (s + t)) t)))
          (fun t => Al K kz (l.filter (lowB Rc kz)) (dF K (restr K (lowB Rc kz) ((fun t => A (s + t)) t)) ((fun t => B (s + t)) t))) 0)
          (K.mul (castN K T) (K.mul h (K.mul (two' K)
            (K.add
              (K.mul (two' K) (K.add
                (K.mul (two' K) (K.mul (K.mul ι ι) (K.mul (K.mul Aa iR) (K.mul (C1' K inv R') Zb))))
                (K.mul (two' K) (K.mul (K.mul ι ι) (K.mul Aa (K.mul (C2' K inv R' t0) Zb))))))
              (K.mul (two' K) (K.mul (K.mul ι ι) (K.mul Aa (K.mul (castN K 135) (K.mul Aa iR)))))))))))) ∧
    ∃ t2, t2 ≤ ((nA + 1 + n2) + (nB + 1 + n2)) ∧ ∀ m : Nat,
    Le K O.toCone (K.mul (K.mul ν ν) (Q K ν h (fun t => Zl K kz (l.filter (lowB Rc kz)) (dF K (restr K (lowB Rc kz) ((fun t => A (s + t)) (t2 + t))) ((fun t => B (s + t)) (t2 + t))))
        (fun t => Al K kz (l.filter (lowB Rc kz)) (dF K (restr K (lowB Rc kz) ((fun t => A (s + t)) (t2 + t))) ((fun t => B (s + t)) (t2 + t)))) m))
      (K.add (K.mul (K.mul ν ν) (Q K ν h (fun t => Zl K kz (l.filter (lowB Rc kz)) (dF K (restr K (lowB Rc kz) ((fun t => A (s + t)) (t2 + t))) ((fun t => B (s + t)) (t2 + t))))
        (fun t => Al K kz (l.filter (lowB Rc kz)) (dF K (restr K (lowB Rc kz) ((fun t => A (s + t)) (t2 + t))) ((fun t => B (s + t)) (t2 + t)))) 0))
      (K.mul (K.mul iR (K.mul (two' K) (K.add (K.mul (two' K) (K.add (K.mul (two' K) (K.mul (K.mul ι ι) (K.mul (C1' K inv R') Aa))) (K.mul (two' K) (K.mul (K.mul ι ι) (K.mul (C2' K inv R' t0) Aa))))) (K.mul (two' K) (K.mul (K.mul ι ι) (K.mul Aa (castN K 135))))))) (K.mul (K.add K.one K.one) (QH K ν h kz l (fun t => (fun t => A (s + t)) (t2 + t)) 0)))) :=
  GapChooseP.gap_choose_P K O inv mul_inv h10 l kz hd h1 M hM Rc R' t0 hRM Mm hMm Rd td hRd ι h ν Zb ZbB iR hh hν hν0 hZb hZbB hiRn hiR (fun t => A (s + t)) (fun t => B (s + t)) Pm hadd hsub hne (fun t r => hA (s + t) r) (fun t r => hB (s + t) r) choiceA hZ0A choiceB hZ0B h9 S hS hSn hS0 hβc Aa κ2 hh0 hι0 hAa hκ2 hκ0 hκ hAk hstepM EsA hEsA hneutA hcflA h0A nA htime1A EsB hEsB hneutB hcflB h0B nB htime1B n2 htime2 hsm hnB hnA

end Gen

end ChooseShiftP

#print axioms ChooseShiftP.choose_shift_P

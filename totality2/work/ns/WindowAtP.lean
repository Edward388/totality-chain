/-
  ns/WindowAtP.lean — T37 (goal G859c2-s3z): ns/WindowAt for the projected scheme (force Pm r (N_l(A, A)_r), Pm r additive,
  compatible with differences, |Pm r x|² ≤ |x|²): large_window_at_P.
  Lean 4 core plus ns/WindowAt and the projected chain.
-/
import ns.WindowShiftP
import ns.WindowAt

namespace WindowAtP
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge FourierGalerkin GalerkinForce ForceBound ForceSob
  ModeCount CubeCount ForceUniform NormCompare EnstStep EnstGlobal EnstGalerkin ForceTwoScale ForceBilin EnstDiff
  ForceDiff TruncError TruncBound RestrStep GronwallSource EnstGronwall WeightSplit LatticeSum TruncCauchy TruncRate
  WindowShift WindowAt

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}
variable (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one) (h10 : K.one ≠ K.zero)

include mul_inv h10 in
/-- **LargeCauchy on the window [m, m + n], any start m** -/
theorem large_window_at_P (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (M : Nat) (hM : ∀ p, p ∈ l → nrm (kz p) ≤ M + 1) (Rc R' t0 : Nat) (hRM : R' ≤ M)
    (ι h ν Zb Aa Ab iR : R) (hh : O.nn h) (hν : O.nn ν) (hZb : O.nn Zb) (hAa : O.nn Aa) (hAb : O.nn Ab) (hiRn : O.nn iR)
    (hiR : K.mul (K.mul (castN K (Rc + 1)) (castN K (Rc + 1))) iR = K.one)
    (A B : Nat → I → V3 R)
    (Pm : I → V3 R → V3 R) (hadd : ∀ r x y, Pm r (add3 K x y) = add3 K (Pm r x) (Pm r y))
    (hsub : ∀ r x y, Pm r (sub3 K x y) = sub3 K (Pm r x) (Pm r y))
    (hne : ∀ r x, Le K O.toCone (dot3 K (Pm r x) (Pm r x)) (dot3 K x x))
    (hA : ∀ t r, Step K h ν (wt K kz r) (A (t + 1) r) (A t r) (Pm r (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (A t) (A t) r)))
    (hB : ∀ t r, r ∈ l.filter (lowB Rc kz) → Step K h ν (wt K kz r) (B (t + 1) r) (B t r)
      (Pm r (Nl K (l.filter (lowB Rc kz)) (TriadSparse.delta K kz) ι (kv K kz) (B t) (B t) r)))
    (n m : Nat) (hZA : ∀ t, t < n → Le K O.toCone (Zl K kz l (A (m + t))) Zb)
    (εA εB DA DB EA EB : R) (hεA : O.nn εA) (hεB : O.nn εB) (hDA : O.nn DA) (hDB : O.nn DB) (hν0 : ν ≠ K.zero)
    (hEA : ∀ t, t ≤ n → Le K O.toCone (K.add (K.mul ν (Al K kz l (A (m + t))))
      (K.mul (K.mul h εA) (lsum K (fun p => K.mul (K.mul (K.mul (wt K kz p) (wt K kz p)) (wt K kz p))
        (dot3 K (A (m + t) p) (A (m + t) p))) l)))
      (K.add EA (K.mul (castN K t) (K.mul h DA))))
    (hEB : ∀ t, t ≤ n → Le K O.toCone (K.add (K.mul ν (Al K kz (l.filter (lowB Rc kz)) (B (m + t))))
      (K.mul (K.mul h εB) (lsum K (fun p => K.mul (K.mul (K.mul (wt K kz p) (wt K kz p)) (wt K kz p))
        (dot3 K (B (m + t) p) (B (m + t) p))) (l.filter (lowB Rc kz)))))
      (K.add EB (K.mul (castN K t) (K.mul h DB))))
    (hAa_def : Aa = K.mul (K.add EA (K.mul (castN K n) (K.mul h DA))) (inv ν))
    (hAb_def : Ab = K.mul (K.add EB (K.mul (castN K n) (K.mul h DB))) (inv ν))
    (hβc : Le K O.toCone (K.mul (K.mul (two' K) (K.mul (two' K) (two' K))) (K.mul (K.mul ι ι) (K.mul (C2' K inv R' t0) Zb)))
      (K.mul ν ν)) :
    Le K O.toCone (K.mul (pwr K ν n)
        (Q K ν h (fun t => Zl K kz (l.filter (lowB Rc kz)) (dF K (restr K (lowB Rc kz) (A t)) (B t)))
          (fun t => Al K kz (l.filter (lowB Rc kz)) (dF K (restr K (lowB Rc kz) (A t)) (B t))) (m + n)))
      (K.mul (pwr K (K.add ν (K.mul h
          (K.add (K.mul (K.mul (two' K) (K.mul (two' K) (two' K))) (K.mul (K.mul ι ι) (K.mul (C1' K inv R') Zb)))
            (K.mul (K.mul (two' K) (two' K)) (K.mul (K.mul ι ι) (K.mul (castN K 135) Ab)))))) n)
        (K.add (Q K ν h (fun t => Zl K kz (l.filter (lowB Rc kz)) (dF K (restr K (lowB Rc kz) (A t)) (B t)))
          (fun t => Al K kz (l.filter (lowB Rc kz)) (dF K (restr K (lowB Rc kz) (A t)) (B t))) (m))
          (K.mul (castN K n) (K.mul h (K.mul (two' K)
            (K.add
              (K.mul (two' K) (K.add
                (K.mul (two' K) (K.mul (K.mul ι ι) (K.mul (K.mul Aa iR) (K.mul (C1' K inv R') Zb))))
                (K.mul (two' K) (K.mul (K.mul ι ι) (K.mul Aa (K.mul (C2' K inv R' t0) Zb))))))
              (K.mul (two' K) (K.mul (K.mul ι ι) (K.mul Aa (K.mul (castN K 135) (K.mul Aa iR))))))))))) :=
  LargeCauchyP.large_cauchy_P K O inv mul_inv h10 l kz hd h1 M hM Rc R' t0 hRM ι h ν Zb Aa Ab iR hh hν hZb hAa hAb
    hiRn hiR (fun t => A (m + t)) (fun t => B (m + t)) Pm hadd hsub hne (fun t r => hA (m + t) r)
    (fun t r hr => hB (m + t) r hr) n hZA εA εB DA DB EA EB hεA hεB hDA hDB hν0 hEA hEB hAa_def hAb_def hβc
    n (Nat.le.refl)

end Gen

end WindowAtP

#print axioms WindowAtP.large_window_at_P

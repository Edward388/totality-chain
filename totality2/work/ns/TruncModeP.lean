/-
  ns/TruncModeP.lean — T37 (goal G859c2-s5b): the truncation Cauchy bound of the projected scheme mode by mode.
  For every mode r of the coarse list l_N and every time n, with d = A|_N − B:
    mode_le       |d_n(r)|² ≤ E_d(n)   (one term of a sum of squares)
    mode_l2_P     ν³·|d_n(r)|² ≤ (the bound of TruncL2P.trunc_l2_P)
  so each Fourier coefficient of the coarse scheme stays within O(1/(R+1)) of the fine one, uniformly in time.
  Lean 4 core plus ns/TruncL2P, ns/DyadicCoef.
-/
import ns.TruncL2P
import ns.DyadicCoef

namespace TruncModeP
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge FourierGalerkin GalerkinForce ForceBound ForceSob
  ModeCount CubeCount ForceUniform NormCompare EnstStep EnstGlobal EnstGalerkin ForceTwoScale ForceBilin EnstDiff
  ForceDiff TruncError TruncBound RestrStep GronwallSource EnstGronwall WeightSplit LatticeSum TruncCauchy TruncSmall
  TruncStart TruncRate3 TruncStart3 SchemeTele TruncDampSum TruncUniform TruncUniform0 CFLStep CFLGlobal TruncL2P

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}
variable (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one) (h10 : K.one ≠ K.zero)

theorem mode_le (kz : I → Mode) (l : List I) (Rc : Nat) (A B : Nat → I → V3 R) (n : Nat) (r : I)
    (hr : r ∈ l.filter (lowB Rc kz)) :
    Le K O.toCone (dot3 K (dF K (restr K (lowB Rc kz) (A n)) (B n) r) (dF K (restr K (lowB Rc kz) (A n)) (B n) r))
      (Ed K kz l Rc A B n) :=
  DyadicCoef.term_le K O (fun p => dot3 K (dF K (restr K (lowB Rc kz) (A n)) (B n) p) (dF K (restr K (lowB Rc kz) (A n)) (B n) p))
    (fun _ => dot3_nn K O.toCone _) (l.filter (lowB Rc kz)) r hr

include mul_inv h10 in
theorem mode_l2_P (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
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
      (K.mul ν (K.mul ν ν))) (r : I) (hr : r ∈ l.filter (lowB Rc kz)) :
    Le K O.toCone (K.mul (K.mul ν ν) (K.mul ν
      (dot3 K (dF K (restr K (lowB Rc kz) (A n)) (B n) r) (dF K (restr K (lowB Rc kz) (A n)) (B n) r))))
      (K.mul (K.mul iR (K.mul (two' K) (K.add (K.mul (two' K) (K.add (K.mul (two' K) (K.mul (K.mul ι ι) (K.mul (C1' K inv R') Aa))) (K.mul (two' K) (K.mul (K.mul ι ι) (K.mul (C2' K inv R' t0) Aa))))) (K.mul (two' K) (K.mul (K.mul ι ι) (K.mul Aa (castN K 135))))))) (K.mul (K.add K.one K.one) (QH K ν h kz l A 0))) :=
  le_trans' K O.toCone _ _ _
    (le_mul_nn K O.toCone (K.mul ν ν) _ _ (O.nn_sq ν) (le_mul_nn K O.toCone ν _ _ hν (mode_le K O kz l Rc A B n r hr)))
    (trunc_l2_P K O inv mul_inv h10 l kz hd h1 M hM Rc R' t0 hRM ι h ν Aa iR hh hν hν0 hAa hiRn hiR
      A B Pm hadd hsub hne hA hB hQA hB0 hsm n small2)

end Gen

end TruncModeP

#print axioms TruncModeP.mode_le
#print axioms TruncModeP.mode_l2_P

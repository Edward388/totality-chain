/-
  ns/LocalCauchyLe.lean — T37: (G859c2-s5v) LocalCauchyLeP for the plain Galerkin scheme (projection = identity).
  Lean 4 core plus ns/LocalCauchyLeP.
-/
import ns.LocalCauchyLeP

namespace LocalCauchyLe
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge FourierGalerkin GalerkinForce ForceBound ForceSob
  ModeCount CubeCount ForceUniform NormCompare EnstStep EnstGlobal EnstGalerkin ForceTwoScale ForceBilin EnstDiff
  ForceDiff TruncError TruncBound RestrStep GronwallSource EnstGronwall WeightSplit LatticeSum TruncCauchy TruncRate LocalCauchyP LocalCauchyLeP

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}
variable (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one) (h10 : K.one ≠ K.zero)

include mul_inv h10 in
/-- **Plain-scheme version of LocalCauchyLeP.local_cauchy_le_P.** -/
theorem local_cauchy_le (l : List I)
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
    (A B : Nat → I → V3 R)
    (hA : ∀ t r, Step K h ν (wt K kz r) (A (t + 1) r) (A t r) ((Nl K l (TriadSparse.delta K kz) ι (kv K kz) (A t) (A t) r)))
    (hB : ∀ t r, Step K h ν (wt K kz r) (B (t + 1) r) (B t r)
      ((Nl K (l.filter (lowB Rc kz)) (TriadSparse.delta K kz) ι (kv K kz) (B t) (B t) r)))
    (n : Nat)
    (choiceA : Le K O.toCone (K.mul (EnstLocalGalerkin.cc K ι (EnstLocalGalerkin.C2 K inv Rd td)) Zb) (K.mul ν ν))
    (budgetA : Le K O.toCone (K.add (EnstGlobal.Q K ν h (EnstGalerkin.Zs K l kz A) (EnstGalerkin.As K l kz A) 0)
      (K.mul (castN K n) (K.mul h (K.mul (EnstLocalGalerkin.cc K ι (EnstLocalGalerkin.C1 K inv Rd)) (K.mul Zb Zb)))))
      (K.mul ν Zb))
    (choiceB : Le K O.toCone (K.mul (EnstLocalGalerkin.cc K ι (EnstLocalGalerkin.C2 K inv Rd td)) ZbB) (K.mul ν ν))
    (budgetB : Le K O.toCone (K.add (EnstGlobal.Q K ν h (EnstGalerkin.Zs K (l.filter (lowB Rc kz)) kz B) (EnstGalerkin.As K (l.filter (lowB Rc kz)) kz B) 0)
      (K.mul (castN K n) (K.mul h (K.mul (EnstLocalGalerkin.cc K ι (EnstLocalGalerkin.C1 K inv Rd)) (K.mul ZbB ZbB)))))
      (K.mul ν ZbB))
    (h9 : castN K 9 ≠ K.zero)
    (S : R)
    (hS : S = K.mul (K.mul ι ι) (K.add (AgmonCollapse.k1 K (castN K 3) (castN K 9) (castN K 108)) (K.mul (AgmonCollapse.k2 K (castN K 9) (castN K 108)) (K.add K.one (castN K 2)))))
    (hSn : O.nn S)
    (hS0 : S ≠ K.zero)
    (hβc : Le K O.toCone (K.mul (K.mul (two' K) (K.mul (two' K) (two' K))) (K.mul (K.mul ι ι) (K.mul (C2' K inv R' t0) Zb)))
      (K.mul ν ν)) :
    ∃ Aa Ab : R, O.nn Aa ∧ O.nn Ab ∧ ∀ T : Nat, T ≤ n →
    Le K O.toCone (K.mul (pwr K ν T)
        (Q K ν h (fun t => Zl K kz (l.filter (lowB Rc kz)) (dF K (restr K (lowB Rc kz) (A t)) (B t)))
          (fun t => Al K kz (l.filter (lowB Rc kz)) (dF K (restr K (lowB Rc kz) (A t)) (B t))) T))
      (K.mul (pwr K (K.add ν (K.mul h
          (K.add (K.mul (K.mul (two' K) (K.mul (two' K) (two' K))) (K.mul (K.mul ι ι) (K.mul (C1' K inv R') Zb)))
            (K.mul (K.mul (two' K) (two' K)) (K.mul (K.mul ι ι) (K.mul (castN K 135) Ab)))))) T)
        (K.add (Q K ν h (fun t => Zl K kz (l.filter (lowB Rc kz)) (dF K (restr K (lowB Rc kz) (A t)) (B t)))
          (fun t => Al K kz (l.filter (lowB Rc kz)) (dF K (restr K (lowB Rc kz) (A t)) (B t))) 0)
          (K.mul (castN K T) (K.mul h (K.mul (two' K)
            (K.add
              (K.mul (two' K) (K.add
                (K.mul (two' K) (K.mul (K.mul ι ι) (K.mul (K.mul Aa iR) (K.mul (C1' K inv R') Zb))))
                (K.mul (two' K) (K.mul (K.mul ι ι) (K.mul Aa (K.mul (C2' K inv R' t0) Zb))))))
              (K.mul (two' K) (K.mul (K.mul ι ι) (K.mul Aa (K.mul (castN K 135) (K.mul Aa iR))))))))))) :=
  LocalCauchyLeP.local_cauchy_le_P K O inv mul_inv h10 l kz hd h1 M hM Rc R' t0 hRM Mm hMm Rd td hRd ι h ν Zb ZbB iR hh hν hν0 hZb hZbB hiRn hiR A B (fun _ x => x) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ x => le_refl' K O.toCone (dot3 K x x)) hA hB n choiceA budgetA choiceB budgetB h9 S hS hSn hS0 hβc

end Gen

end LocalCauchyLe

#print axioms LocalCauchyLe.local_cauchy_le

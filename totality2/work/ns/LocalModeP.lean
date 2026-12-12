/-
  ns/LocalModeP.lean — T37 (goal G859c2-s5g): the local-time truncation Cauchy bound of the projected scheme mode by
  mode, from the data sizes. For every coarse mode r and T ≤ n (n the local time of LocalCauchyP):
    local_mode_P   ∃ Aa Ab ≥ 0, ν^T·(ν·|d_T(r)|²) ≤ (the bound of LocalCauchyP.local_cauchy_P)
  (|d_T(r)|² ≤ E_d(T), ν·E_d ≤ Q_d: TruncModeP.mode_le, TruncL2P.q_ge).
  Lean 4 core plus ns/LocalCauchyP, ns/TruncModeP.
-/
import ns.LocalCauchyP
import ns.TruncModeP

namespace LocalModeP
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge FourierGalerkin GalerkinForce ForceBound ForceSob
  ModeCount CubeCount ForceUniform NormCompare EnstStep EnstGlobal EnstGalerkin ForceTwoScale ForceBilin EnstDiff
  ForceDiff TruncError TruncBound RestrStep GronwallSource EnstGronwall WeightSplit LatticeSum TruncCauchy TruncRate

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}
variable (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one) (h10 : K.one ≠ K.zero)

include mul_inv h10 in
/-- **Mode-by-mode local-time truncation Cauchy for the projected scheme, from the data sizes.** -/
theorem local_mode_P (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (M : Nat) (hM : ∀ p, p ∈ l → nrm (kz p) ≤ M + 1) (Rc R' t0 : Nat) (hRM : R' ≤ M)
    (Mm : Nat) (hMm : ∀ p, p ∈ l → nrm (kz p) ≤ Mm + 2) (Rd td : Nat) (hRd : Rd ≤ Mm + 1)
    (ι h ν Zb ZbB iR : R) (hh : O.nn h) (hν : O.nn ν) (hν0 : ν ≠ K.zero) (hZb : O.nn Zb) (hZbB : O.nn ZbB)
    (hiRn : O.nn iR) (hiR : K.mul (K.mul (castN K (Rc + 1)) (castN K (Rc + 1))) iR = K.one)
    (A B : Nat → I → V3 R)
    (Pm : I → V3 R → V3 R) (hadd : ∀ r x y, Pm r (add3 K x y) = add3 K (Pm r x) (Pm r y))
    (hsub : ∀ r x y, Pm r (sub3 K x y) = sub3 K (Pm r x) (Pm r y))
    (hne : ∀ r x, Le K O.toCone (dot3 K (Pm r x) (Pm r x)) (dot3 K x x))
    (hA : ∀ t r, Step K h ν (wt K kz r) (A (t + 1) r) (A t r) (Pm r (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (A t) (A t) r)))
    (hB : ∀ t r, Step K h ν (wt K kz r) (B (t + 1) r) (B t r)
      (Pm r (Nl K (l.filter (lowB Rc kz)) (TriadSparse.delta K kz) ι (kv K kz) (B t) (B t) r)))
    (n : Nat)
    (choiceA : Le K O.toCone (K.mul (EnstLocalGalerkin.cc K ι (EnstLocalGalerkin.C2 K inv Rd td)) Zb) (K.mul ν ν))
    (hZ0A : K.mul ν Zb = K.add (EnstGlobal.Q K ν h (EnstGalerkin.Zs K l kz A) (EnstGalerkin.As K l kz A) 0)
      (EnstGlobal.Q K ν h (EnstGalerkin.Zs K l kz A) (EnstGalerkin.As K l kz A) 0))
    (hnA : Le K O.toCone (K.mul (castN K n) (K.mul h (K.mul (EnstLocalGalerkin.cc K ι (EnstLocalGalerkin.C1 K inv Rd))
      (K.mul Zb Zb)))) (EnstGlobal.Q K ν h (EnstGalerkin.Zs K l kz A) (EnstGalerkin.As K l kz A) 0))
    (choiceB : Le K O.toCone (K.mul (EnstLocalGalerkin.cc K ι (EnstLocalGalerkin.C2 K inv Rd td)) ZbB) (K.mul ν ν))
    (hZ0B : K.mul ν ZbB = K.add (EnstGlobal.Q K ν h (EnstGalerkin.Zs K (l.filter (lowB Rc kz)) kz B) (EnstGalerkin.As K (l.filter (lowB Rc kz)) kz B) 0)
      (EnstGlobal.Q K ν h (EnstGalerkin.Zs K (l.filter (lowB Rc kz)) kz B) (EnstGalerkin.As K (l.filter (lowB Rc kz)) kz B) 0))
    (hnB : Le K O.toCone (K.mul (castN K n) (K.mul h (K.mul (EnstLocalGalerkin.cc K ι (EnstLocalGalerkin.C1 K inv Rd))
      (K.mul ZbB ZbB)))) (EnstGlobal.Q K ν h (EnstGalerkin.Zs K (l.filter (lowB Rc kz)) kz B) (EnstGalerkin.As K (l.filter (lowB Rc kz)) kz B) 0))
    (h9 : castN K 9 ≠ K.zero)
    (S : R) (hS : S = K.mul (K.mul ι ι) (K.add (AgmonCollapse.k1 K (castN K 3) (castN K 9) (castN K 108)) (K.mul (AgmonCollapse.k2 K (castN K 9) (castN K 108)) (K.add K.one (castN K 2)))))
    (hSn : O.nn S) (hS0 : S ≠ K.zero)
    (hβc : Le K O.toCone (K.mul (K.mul (two' K) (K.mul (two' K) (two' K))) (K.mul (K.mul ι ι) (K.mul (C2' K inv R' t0) Zb)))
      (K.mul ν ν)) :
    ∃ Aa Ab : R, O.nn Aa ∧ O.nn Ab ∧ ∀ T : Nat, T ≤ n → ∀ r : I, r ∈ l.filter (lowB Rc kz) →
    Le K O.toCone (K.mul (pwr K ν T) (K.mul ν
        (dot3 K (dF K (restr K (lowB Rc kz) (A T)) (B T) r) (dF K (restr K (lowB Rc kz) (A T)) (B T) r))))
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
              (K.mul (two' K) (K.mul (K.mul ι ι) (K.mul Aa (K.mul (castN K 135) (K.mul Aa iR))))))))))) := by
  have ⟨Aa, Ab, hAa, hAb, H⟩ := LocalCauchyP.local_cauchy_P K O inv mul_inv h10 l kz hd h1 M hM Rc R' t0 hRM Mm hMm Rd td hRd ι h ν Zb ZbB iR hh hν hν0 hZb hZbB hiRn hiR A B Pm hadd hsub hne hA hB n choiceA hZ0A hnA choiceB hZ0B hnB h9 S hS hSn hS0 hβc
  refine ⟨Aa, Ab, hAa, hAb, fun T hT r hr => ?_⟩
  have m := le_mul_nn K O.toCone ν _ _ hν (TruncModeP.mode_le K O kz l Rc A B T r hr)
  have q := TruncL2P.q_ge K O kz h1 l Rc ν h hν hh A B T
  exact le_trans' K O.toCone _ _ _
    (le_mul_nn K O.toCone (pwr K ν T) _ _ (EnstGronwall.pwr_nn K O ν hν T) (le_trans' K O.toCone _ _ _ m q)) (H T hT)

end Gen

end LocalModeP

#print axioms LocalModeP.local_mode_P

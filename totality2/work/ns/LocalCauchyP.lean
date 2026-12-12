/-
  ns/LocalCauchyP.lean — T37 (goal G859c2-s5e): the large-data local-time truncation Cauchy bound of the projected
  scheme from the data sizes alone. H2LargeAll is generic in the force N (only |N|² ≤ |Nl|² and the weighted form are
  used), so it applies to the projected forces Pm r (Nl …) (|Pm r x|² ≤ |x|²), for the fine truncation A on l and the
  coarse truncation B on l_N. Its window bounds (Z_t ≤ Zb, H² energy of linear growth for t ≤ n) are the window
  hypotheses of LargeCauchyP.large_cauchy_P, so under the local-time data conditions (choice, hZ0, hn) alone:
    local_cauchy_P   ∃ Aa Ab ≥ 0, ∀ T ≤ n, ν^T Q_d(T) ≤ (ν + hα)^T (Q_d(0) + T·h·S)
  (Aa, Ab the explicit H² bounds (E + n·h·D)/ν of the two truncations).
  Lean 4 core plus ns/LargeCauchyP, ns/H2LargeAll.
-/
import ns.LargeCauchyP
import ns.H2LargeAll

namespace LocalCauchyP
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge FourierGalerkin GalerkinForce ForceBound ForceSob
  ModeCount CubeCount ForceUniform NormCompare EnstStep EnstGlobal EnstGalerkin ForceTwoScale ForceBilin EnstDiff
  ForceDiff TruncError TruncBound RestrStep GronwallSource EnstGronwall WeightSplit LatticeSum TruncCauchy TruncRate

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}
variable (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one) (h10 : K.one ≠ K.zero)

/-- the H² absorption coefficient ι²(k₁e + k₂(e + 2e)) -/
def epsE (ι e : R) : R := K.mul (K.mul ι ι) (K.add (K.mul (AgmonCollapse.k1 K (castN K 3) (castN K 9) (castN K 108)) e)
  (K.mul (AgmonCollapse.k2 K (castN K 9) (castN K 108)) (K.add e (K.mul (castN K 2) e))))
/-- the growth rate of the H² energy -/
def rateD (ι Zb D1 D2 D3 : R) : R := K.mul (K.mul ι ι)
  (K.add (K.mul (AgmonCollapse.k1 K (castN K 3) (castN K 9) (castN K 108))
      (K.add D1 (K.mul (AgmonAbsorb.c3 K (castN K 2)) (K.mul Zb Zb))))
    (K.mul (AgmonCollapse.k2 K (castN K 9) (castN K 108)) (K.add D2 (K.mul (castN K 2) D3))))

theorem k1_nn : O.nn (AgmonCollapse.k1 K (castN K 3) (castN K 9) (castN K 108)) :=
  O.nn_mul _ _ (O.nn_add _ _ (RatModel.nn_one' K O.toCone) (RatModel.nn_cast K O.toCone 9))
    (O.nn_mul _ _ (O.nn_add _ _ (RatModel.nn_one' K O.toCone) (RatModel.nn_one' K O.toCone))
      (O.nn_mul _ _ (RatModel.nn_cast K O.toCone 3) (O.nn_add _ _ (RatModel.nn_cast K O.toCone 108) (RatModel.nn_cast K O.toCone 108))))

theorem k2_nn : O.nn (AgmonCollapse.k2 K (castN K 9) (castN K 108)) :=
  O.nn_mul _ _ (O.nn_add _ _ (RatModel.nn_one' K O.toCone) (RatModel.nn_cast K O.toCone 9))
    (O.nn_mul _ _ (O.nn_add _ _ (RatModel.nn_one' K O.toCone) (RatModel.nn_one' K O.toCone))
      (O.nn_add _ _ (RatModel.nn_cast K O.toCone 108) (RatModel.nn_cast K O.toCone 108)))

theorem epsE_nn (ι e : R) (he : O.nn e) : O.nn (epsE K ι e) :=
  O.nn_mul _ _ (O.nn_sq ι) (O.nn_add _ _ (O.nn_mul _ _ (k1_nn K O) he)
    (O.nn_mul _ _ (k2_nn K O) (O.nn_add _ _ he (O.nn_mul _ _ (RatModel.nn_cast K O.toCone 2) he))))

theorem rateD_nn (ι Zb D1 D2 D3 : R) (hZb : O.nn Zb) (h1 : O.nn D1) (h2 : O.nn D2) (h3 : O.nn D3) :
    O.nn (rateD K ι Zb D1 D2 D3) :=
  O.nn_mul _ _ (O.nn_sq ι) (O.nn_add _ _
    (O.nn_mul _ _ (k1_nn K O) (O.nn_add _ _ h1 (O.nn_mul _ _
      (O.nn_mul _ _ (O.nn_mul _ _ (RatModel.nn_cast K O.toCone 2) (RatModel.nn_cast K O.toCone 2)) (RatModel.nn_cast K O.toCone 2))
      (O.nn_mul _ _ hZb hZb))))
    (O.nn_mul _ _ (k2_nn K O) (O.nn_add _ _ h2 (O.nn_mul _ _ (RatModel.nn_cast K O.toCone 2) h3))))

theorem en_nn (kz : I → Mode) (L : List I) (ν h ε : R) (hν : O.nn ν) (hh : O.nn h) (hε : O.nn ε) (a : Nat → I → V3 R)
    (s : Nat) :
    O.nn (H2Linear.En K ν h ε (fun s => ForceAbsorb.As K kz L (a s)) (fun s => ForceAbsorb.Bs K kz L (a s)) s) :=
  O.nn_add _ _ (O.nn_mul _ _ hν (lsum_nn K O.toCone _ (fun _ => O.nn_mul _ _ (O.nn_mul _ _ (dot3_nn K O.toCone _)
      (dot3_nn K O.toCone _)) (dot3_nn K O.toCone _)) L))
    (O.nn_mul _ _ (O.nn_mul _ _ hh hε) (lsum_nn K O.toCone _ (fun _ => O.nn_mul _ _ (O.nn_mul _ _ (O.nn_mul _ _
      (dot3_nn K O.toCone _) (dot3_nn K O.toCone _)) (dot3_nn K O.toCone _)) (dot3_nn K O.toCone _)) L))

include mul_inv h10 in
/-- **Large-data local-time truncation Cauchy for the projected scheme, from the data sizes.** -/
theorem local_cauchy_P (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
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
              (K.mul (two' K) (K.mul (K.mul ι ι) (K.mul Aa (K.mul (castN K 135) (K.mul Aa iR))))))))))) := by
  have hw : ∀ r, O.nn (wt K kz r) := fun r => dot3_nn K O.toCone _
  have hdN := pw_filter kz (lowB Rc kz) l hd
  have hMN : ∀ p, p ∈ l.filter (lowB Rc kz) → nrm (kz p) ≤ Mm + 2 := fun p hp => hMm p (mem_of_mem_filter (lowB Rc kz) p l hp)
  have ⟨e, D1, D2, D3, he, hD1, hD2, hD3, H1, H2, H3, hε⟩ :=
    H2LargeExplicit.params K O inv mul_inv ι ν Zb h10 hν0 hZb h9 S hS hSn hS0
  have ⟨f, F1, F2, F3, hf, hF1, hF2, hF3, G1, G2, G3, hεf⟩ :=
    H2LargeExplicit.params K O inv mul_inv ι ν ZbB h10 hν0 hZbB h9 S hS hSn hS0
  have WA := fun t (ht : t ≤ n) => H2Large.h2_large K O inv mul_inv h10 l kz hd h1 Mm hMm Rd td hRd ι h ν Zb hh hν hν0 hZb
    A (fun t r => Pm r (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (A t) (A t) r))
    (fun t => ForceBound.lsum_le K O.toCone _ _ (fun r => hne r _) l)
    (fun t => ForceBound.lsum_le K O.toCone _ _ (fun r => le_mul_nn K O.toCone (wt K kz r) _ _ (hw r) (hne r _)) l)
    hA choiceA hZ0A n hnA e D1 D2 D3 he hD1 hD2 hD3 H1 H2 H3 hε t ht
  have WB := fun t (ht : t ≤ n) => H2Large.h2_large K O inv mul_inv h10 (l.filter (lowB Rc kz)) kz hdN h1 Mm hMN Rd td hRd
    ι h ν ZbB hh hν hν0 hZbB
    B (fun t r => Pm r (Nl K (l.filter (lowB Rc kz)) (TriadSparse.delta K kz) ι (kv K kz) (B t) (B t) r))
    (fun t => ForceBound.lsum_le K O.toCone _ _ (fun r => hne r _) _)
    (fun t => ForceBound.lsum_le K O.toCone _ _ (fun r => le_mul_nn K O.toCone (wt K kz r) _ _ (hw r) (hne r _)) _)
    hB choiceB hZ0B n hnB f F1 F2 F3 hf hF1 hF2 hF3 G1 G2 G3 hεf t ht
  have hεA := epsE_nn K O ι e he
  have hεB := epsE_nn K O ι f hf
  have hDA := rateD_nn K O ι Zb D1 D2 D3 hZb hD1 hD2 hD3
  have hDB := rateD_nn K O ι ZbB F1 F2 F3 hZbB hF1 hF2 hF3
  have hEA0 := en_nn K O kz l ν h (epsE K ι e) hν hh hεA A 0
  have hEB0 := en_nn K O kz (l.filter (lowB Rc kz)) ν h (epsE K ι f) hν hh hεB B 0
  have hiν := H2LargeExplicit.inv_nn K O inv mul_inv ν h10 hν hν0
  refine ⟨_, _, O.nn_mul _ _ (O.nn_add _ _ hEA0 (O.nn_mul _ _ (RatModel.nn_cast K O.toCone n) (O.nn_mul _ _ hh hDA))) hiν,
    O.nn_mul _ _ (O.nn_add _ _ hEB0 (O.nn_mul _ _ (RatModel.nn_cast K O.toCone n) (O.nn_mul _ _ hh hDB))) hiν,
    fun T hT => ?_⟩
  exact LargeCauchyP.large_cauchy_P K O inv mul_inv h10 l kz hd h1 M hM Rc R' t0 hRM ι h ν Zb _ _ iR hh hν hZb
    (O.nn_mul _ _ (O.nn_add _ _ hEA0 (O.nn_mul _ _ (RatModel.nn_cast K O.toCone n) (O.nn_mul _ _ hh hDA))) hiν)
    (O.nn_mul _ _ (O.nn_add _ _ hEB0 (O.nn_mul _ _ (RatModel.nn_cast K O.toCone n) (O.nn_mul _ _ hh hDB))) hiν)
    hiRn hiR A B Pm hadd hsub hne hA (fun t r _ => hB t r) n (fun t ht => (WA t (Nat.le_of_lt ht)).1)
    (epsE K ι e) (epsE K ι f) (rateD K ι Zb D1 D2 D3) (rateD K ι ZbB F1 F2 F3)
    (H2Linear.En K ν h (epsE K ι e) (fun s => ForceAbsorb.As K kz l (A s)) (fun s => ForceAbsorb.Bs K kz l (A s)) 0)
    (H2Linear.En K ν h (epsE K ι f) (fun s => ForceAbsorb.As K kz (l.filter (lowB Rc kz)) (B s))
      (fun s => ForceAbsorb.Bs K kz (l.filter (lowB Rc kz)) (B s)) 0)
    hεA hεB hDA hDB hν0 (fun t ht => (WA t ht).2) (fun t ht => (WB t ht).2) rfl rfl hβc T hT

end Gen

end LocalCauchyP

#print axioms LocalCauchyP.k1_nn
#print axioms LocalCauchyP.k2_nn
#print axioms LocalCauchyP.epsE_nn
#print axioms LocalCauchyP.rateD_nn
#print axioms LocalCauchyP.en_nn
#print axioms LocalCauchyP.local_cauchy_P

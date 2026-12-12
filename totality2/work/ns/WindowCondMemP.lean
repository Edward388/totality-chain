/-
  ns/WindowCondMemP.lean — T37 (goal G859c2-s3z): ns/WindowCondMem for the projected scheme (force Pm r (N_l(A, A)_r), Pm r additive,
  compatible with differences, |Pm r x|² ≤ |x|²): large_cond_mem_P.
  Lean 4 core plus ns/WindowCondMem and the projected chain.
-/
import ns.WindowCondUpto
import ns.StepZeroExt
import ns.WindowHypsMem
import ns.WindowShiftUptoP
import ns.WindowCondMem

namespace WindowCondMemP
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge FourierGalerkin GalerkinForce ForceBound ForceSob
  ModeCount CubeCount ForceUniform NormCompare EnstStep EnstGlobal EnstGalerkin ForceTwoScale ForceBilin EnstDiff
  ForceDiff TruncError TruncBound RestrStep GronwallSource EnstGronwall WeightSplit LatticeSum TruncCauchy TruncRate WindowCondMem

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}
variable (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one) (h10 : K.one ≠ K.zero)

include mul_inv h10 in
/-- **Truncation Cauchy chain over K′ windows from Qmax_A and Qmax_B alone.** -/
theorem large_cond_mem_P (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (M Mm : Nat) (hMm : M = Mm + 1) (hM : ∀ p, p ∈ l → nrm (kz p) ≤ M + 1) (Rc R' t0 : Nat) (hRM : R' ≤ M)
    (ι h ν Zb Aa Ab iR : R) (hh : O.nn h) (hν : O.nn ν) (hZb : O.nn Zb) (hAa : O.nn Aa) (hAb : O.nn Ab) (hiRn : O.nn iR)
    (hiR : K.mul (K.mul (castN K (Rc + 1)) (castN K (Rc + 1))) iR = K.one)
    (A B : Nat → I → V3 R)
    (Pm : I → V3 R → V3 R) (hadd : ∀ r x y, Pm r (add3 K x y) = add3 K (Pm r x) (Pm r y))
    (hsub : ∀ r x y, Pm r (sub3 K x y) = sub3 K (Pm r x) (Pm r y))
    (hne : ∀ r x, Le K O.toCone (dot3 K (Pm r x) (Pm r x)) (dot3 K x x))
    (hA : ∀ t r, Step K h ν (wt K kz r) (A (t + 1) r) (A t r) (Pm r (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (A t) (A t) r)))
    (hB : ∀ t r, r ∈ l.filter (lowB Rc kz) → Step K h ν (wt K kz r) (B (t + 1) r) (B t r)
      (Pm r (Nl K (l.filter (lowB Rc kz)) (TriadSparse.delta K kz) ι (kv K kz) (B t) (B t) r)))
    (n K' : Nat)
    (εA εB DA DB EA EB : R) (hεA : O.nn εA) (hεB : O.nn εB) (hDA : O.nn DA) (hDB : O.nn DB) (hν0 : ν ≠ K.zero)
    (Rl t1 : Nat) (hRl : Rl ≤ M)
    (choice : Le K O.toCone (K.mul (EnstLocalGalerkin.cc K ι (EnstLocalGalerkin.C2 K inv Rl t1)) Zb) (K.mul ν ν))
    (Qmax : R)
    (hQ : ∀ j, Le K O.toCone (EnstGlobal.Q K ν h (EnstGalerkin.Zs K l kz A) (EnstGalerkin.As K l kz A) (n * j)) Qmax)
    (hbud : Le K O.toCone (K.add Qmax
      (K.mul (castN K n) (K.mul h (K.mul (EnstLocalGalerkin.cc K ι (EnstLocalGalerkin.C1 K inv Rl)) (K.mul Zb Zb)))))
      (K.mul ν Zb))
    (e D1 D2 D3 : R) (he : O.nn e) (hD1 : O.nn D1) (hD2 : O.nn D2) (hD3 : O.nn D3)
    (H1 : Le K O.toCone (K.mul (AgmonAbsorb.c3 K (castN K 16)) (AgmonAbsorb.q5 K Zb))
      (K.mul (AgmonAbsorb.c3 K (castN K 9)) (K.mul (RootYoung.four K) (K.mul (AgmonAbsorb.c3 K e) D1))))
    (H2 : Le K O.toCone (K.mul (castN K 16) (AgmonAbsorb.q5 K Zb))
      (K.mul (castN K 9) (K.mul (RootYoung.four K) (K.mul (AgmonAbsorb.c3 K e) D2))))
    (H3 : Le K O.toCone (AgmonAbsorb.c3 K Zb) (K.mul (RootYoung.four K) (K.mul e D3)))
    (hε : Le K O.toCone (K.mul (K.mul ι ι) (K.add (K.mul (AgmonCollapse.k1 K (castN K 3) (castN K 9) (castN K 108)) e)
        (K.mul (AgmonCollapse.k2 K (castN K 9) (castN K 108)) (K.add e (K.mul (castN K 2) e))))) (K.mul ν ν))
    (hεAdef : εA = (K.mul (K.mul ι ι) (K.add (K.mul (AgmonCollapse.k1 K (castN K 3) (castN K 9) (castN K 108)) e)
        (K.mul (AgmonCollapse.k2 K (castN K 9) (castN K 108)) (K.add e (K.mul (castN K 2) e)))))) (hDAdef : DA = (K.mul (K.mul ι ι)
          (K.add (K.mul (AgmonCollapse.k1 K (castN K 3) (castN K 9) (castN K 108))
              (K.add D1 (K.mul (AgmonAbsorb.c3 K (castN K 2)) (K.mul Zb Zb))))
            (K.mul (AgmonCollapse.k2 K (castN K 9) (castN K 108)) (K.add D2 (K.mul (castN K 2) D3))))))
    (hEAdef : EA = K.add (H2Linear.En K ν h (K.mul (K.mul ι ι) (K.add (K.mul (AgmonCollapse.k1 K (castN K 3) (castN K 9) (castN K 108)) e)
        (K.mul (AgmonCollapse.k2 K (castN K 9) (castN K 108)) (K.add e (K.mul (castN K 2) e)))))
        (fun s => ForceAbsorb.As K kz l (A s)) (fun s => ForceAbsorb.Bs K kz l (A s)) (n * 0)) (K.mul (castN K K') (K.mul (castN K n) (K.mul h DA))))
    (QmaxB : R)
    (hQB : ∀ j, Le K O.toCone (EnstGlobal.Q K ν h (EnstGalerkin.Zs K (l.filter (lowB Rc kz)) kz B) (EnstGalerkin.As K (l.filter (lowB Rc kz)) kz B) (n * j)) QmaxB)
    (hbudB : Le K O.toCone (K.add QmaxB
      (K.mul (castN K n) (K.mul h (K.mul (EnstLocalGalerkin.cc K ι (EnstLocalGalerkin.C1 K inv Rl)) (K.mul Zb Zb)))))
      (K.mul ν Zb))
    (memb : I → Bool) (hm : ∀ r, r ∈ (l.filter (lowB Rc kz)) → memb r = true) (hm' : ∀ r, memb r = true → r ∈ (l.filter (lowB Rc kz)))
    (hεBdef : εB = (K.mul (K.mul ι ι) (K.add (K.mul (AgmonCollapse.k1 K (castN K 3) (castN K 9) (castN K 108)) e)
        (K.mul (AgmonCollapse.k2 K (castN K 9) (castN K 108)) (K.add e (K.mul (castN K 2) e)))))) (hDBdef : DB = (K.mul (K.mul ι ι)
          (K.add (K.mul (AgmonCollapse.k1 K (castN K 3) (castN K 9) (castN K 108))
              (K.add D1 (K.mul (AgmonAbsorb.c3 K (castN K 2)) (K.mul Zb Zb))))
            (K.mul (AgmonCollapse.k2 K (castN K 9) (castN K 108)) (K.add D2 (K.mul (castN K 2) D3))))))
    (hEBdef : EB = K.add (H2Linear.En K ν h (K.mul (K.mul ι ι) (K.add (K.mul (AgmonCollapse.k1 K (castN K 3) (castN K 9) (castN K 108)) e)
        (K.mul (AgmonCollapse.k2 K (castN K 9) (castN K 108)) (K.add e (K.mul (castN K 2) e)))))
        (fun s => ForceAbsorb.As K kz (l.filter (lowB Rc kz)) (B s)) (fun s => ForceAbsorb.Bs K kz (l.filter (lowB Rc kz)) (B s)) (n * 0)) (K.mul (castN K K') (K.mul (castN K n) (K.mul h DB))))
    (hAa_def : Aa = K.mul (K.add EA (K.mul (castN K n) (K.mul h DA))) (inv ν))
    (hAb_def : Ab = K.mul (K.add EB (K.mul (castN K n) (K.mul h DB))) (inv ν))
    (hβc : Le K O.toCone (K.mul (K.mul (two' K) (K.mul (two' K) (two' K))) (K.mul (K.mul ι ι) (K.mul (C2' K inv R' t0) Zb)))
      (K.mul ν ν))
    (P S0 : R)
    (hPdef : P = pwr K (K.add ν (K.mul h
          (K.add (K.mul (K.mul (two' K) (K.mul (two' K) (two' K))) (K.mul (K.mul ι ι) (K.mul (C1' K inv R') Zb)))
            (K.mul (K.mul (two' K) (two' K)) (K.mul (K.mul ι ι) (K.mul (castN K 135) Ab)))))) n)
    (hS0def : S0 = K.mul (castN K n) (K.mul h (K.mul (two' K)
            (K.add
              (K.mul (two' K) (K.add
                (K.mul (two' K) (K.mul (K.mul ι ι) (K.mul (K.mul Aa iR) (K.mul (C1' K inv R') Zb))))
                (K.mul (two' K) (K.mul (K.mul ι ι) (K.mul Aa (K.mul (C2' K inv R' t0) Zb))))))
              (K.mul (two' K) (K.mul (K.mul ι ι) (K.mul Aa (K.mul (castN K 135) (K.mul Aa iR)))))))))
    (hP : O.nn P) (iν : R) (hνi : K.mul ν iν = K.one) (hiν : O.nn iν) :
    ∀ j : Nat, j ≤ K' → Le K O.toCone
      (Q K ν h (fun t => Zl K kz (l.filter (lowB Rc kz)) (dF K (restr K (lowB Rc kz) (A t)) (B t)))
          (fun t => Al K kz (l.filter (lowB Rc kz)) (dF K (restr K (lowB Rc kz) (A t)) (B t))) (n * j))
      (K.add (K.mul (pwr K (K.mul P (pwr K iν n)) j)
          (Q K ν h (fun t => Zl K kz (l.filter (lowB Rc kz)) (dF K (restr K (lowB Rc kz) (A t)) (B t)))
            (fun t => Al K kz (l.filter (lowB Rc kz)) (dF K (restr K (lowB Rc kz) (A t)) (B t))) (n * 0)))
        (K.mul (K.mul (K.mul P (pwr K iν n)) S0) (sumN K (pwr K (K.mul P (pwr K iν n))) j))) := by
  have hw : ∀ r, O.nn (wt K kz r) := fun r => dot3_nn K O.toCone _
  subst hMm
  subst hεAdef
  subst hDAdef
  subst hEAdef
  subst hDBdef
  subst hεBdef
  subst hEBdef
  have hX : O.nn (K.mul (castN K n) (K.mul h (K.mul (K.mul ι ι)
          (K.add (K.mul (AgmonCollapse.k1 K (castN K 3) (castN K 9) (castN K 108))
              (K.add D1 (K.mul (AgmonAbsorb.c3 K (castN K 2)) (K.mul Zb Zb))))
            (K.mul (AgmonCollapse.k2 K (castN K 9) (castN K 108)) (K.add D2 (K.mul (castN K 2) D3))))))) := O.nn_mul _ _ (RatModel.nn_cast K O.toCone n) (O.nn_mul _ _ hh hDA)
  have hE := fun j (hj : j < K') => le_trans' K O.toCone _ _ _
    (WindowEnergy.energy_upto K O inv mul_inv h10 l kz hd h1 Mm hM Rl t1 hRl ι h ν Zb hh hν hν0 hZb A
      (fun t r => Pm r (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (A t) (A t) r))
      (fun t => ForceBound.lsum_le K O.toCone _ _ (fun r => hne r _) _)
      (fun t => ForceBound.lsum_le K O.toCone _ _ (fun r => le_mul_nn K O.toCone (wt K kz r) _ _ (hw r) (hne r _)) _) hA choice n Qmax hQ hbud
      e D1 D2 D3 he hD1 hD2 hD3 H1 H2 H3 hε K' j (Nat.le_of_lt hj))
    (le_add' K O.toCone _ _ _ _ (le_refl' K O.toCone _)
      (ForceSob.le_mul_right' K O.toCone (RatModel.cast_mono K O.toCone j K' (Nat.le_of_lt hj)) hX))
  have W := fun j (hj : j < K') t (ht : t ≤ n) => WindowHyps.window_hyps K O inv mul_inv h10 l kz hd h1 Mm hM Rl t1
    hRl ι h ν Zb hh hν hν0 hZb A (fun t r => Pm r (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (A t) (A t) r))
    (fun t => ForceBound.lsum_le K O.toCone _ _ (fun r => hne r _) _)
      (fun t => ForceBound.lsum_le K O.toCone _ _ (fun r => le_mul_nn K O.toCone (wt K kz r) _ _ (hw r) (hne r _)) _) hA choice n j Qmax _ (hQ j) hbud
    e D1 D2 D3 he hD1 hD2 hD3 H1 H2 H3 hε (hE j hj) t ht
  have hdL : List.Pairwise (fun a b => kz a ≠ kz b) (l.filter (lowB Rc kz)) := pairwise_filter _ (lowB Rc kz) l hd
  have hML : ∀ p, p ∈ (l.filter (lowB Rc kz)) → nrm (kz p) ≤ Mm + 1 + 1 := fun p hp => hM p (mem_filter_of (lowB Rc kz) l p hp)
  have hEb := fun j (hj : j < K') => le_trans' K O.toCone _ _ _
    (StepZeroExt.energy_upto_mem K O inv mul_inv h10 (l.filter (lowB Rc kz)) kz hdL h1 Mm hML Rl t1 hRl ι h ν Zb hh hν hν0 hZb B
      (fun t r => Pm r (Nl K (l.filter (lowB Rc kz)) (TriadSparse.delta K kz) ι (kv K kz) (B t) (B t) r))
      (fun t => ForceBound.lsum_le K O.toCone _ _ (fun r => hne r _) _)
      (fun t => ForceBound.lsum_le K O.toCone _ _ (fun r => le_mul_nn K O.toCone (wt K kz r) _ _ (hw r) (hne r _)) _) memb hm hm' hB choice n QmaxB hQB hbudB
      e D1 D2 D3 he hD1 hD2 hD3 H1 H2 H3 hε K' j (Nat.le_of_lt hj))
    (le_add' K O.toCone _ _ _ _ (le_refl' K O.toCone _)
      (ForceSob.le_mul_right' K O.toCone (RatModel.cast_mono K O.toCone j K' (Nat.le_of_lt hj)) hX))
  have WB := fun j (hj : j < K') t (ht : t ≤ n) => WindowHypsMem.window_hyps_mem K O inv mul_inv h10 (l.filter (lowB Rc kz)) kz hdL h1 Mm
    hML Rl t1 hRl ι h ν Zb hh hν hν0 hZb B (fun t r => Pm r (Nl K (l.filter (lowB Rc kz)) (TriadSparse.delta K kz) ι (kv K kz) (B t) (B t) r))
    (fun t => ForceBound.lsum_le K O.toCone _ _ (fun r => hne r _) _)
      (fun t => ForceBound.lsum_le K O.toCone _ _ (fun r => le_mul_nn K O.toCone (wt K kz r) _ _ (hw r) (hne r _)) _) memb hm hm' hB choice n j QmaxB _ (hQB j) hbudB
    e D1 D2 D3 he hD1 hD2 hD3 H1 H2 H3 hε (hEb j hj) t ht
  exact WindowShiftUptoP.large_chain_upto_P K O inv mul_inv h10 l kz hd h1 (Mm + 1) hM Rc R' t0 hRM ι h ν Zb Aa Ab iR
    hh hν hZb hAa hAb hiRn hiR A B Pm hadd hsub hne hA hB n K' (fun j hj t ht => (W j hj t (Nat.le_of_lt ht)).1) _ _ _ _ _ _
    hεA hεB hDA hDB hν0 (fun j hj t ht => (W j hj t ht).2) (fun j hj t ht => (WB j hj t ht).2) hAa_def hAb_def hβc P S0 hPdef hS0def hP iν hνi hiν

end Gen

end WindowCondMemP

#print axioms WindowCondMemP.large_cond_mem_P

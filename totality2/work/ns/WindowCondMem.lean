/-
  ns/WindowCondMem.lean — T37 (goal G795b-j): WindowCondUpto.large_cond_upto without the small-truncation energy
  hypothesis hEB. The system B on l.filter (lowB Rc) satisfies Step only on that list; extended by 0 off the list
  (StepZeroExt) it gets its window energy bound from a bound Q_B(n·j) ≤ Qmax_B at the window starts, as A does:
    large_cond_mem   d_j ≤ c^j d_0 + c s₀ Σ_{i<j} c^i for j ≤ K′, from Qmax_A and Qmax_B
  (and a Boolean membership test for l.filter (lowB Rc)).
    mem_filter_of, pairwise_filter   the filtered list inherits membership in l and pairwise distinct modes.

  Lean 4 core plus ns/WindowCondUpto, ns/StepZeroExt, ns/WindowHypsMem.
-/
import ns.WindowCondUpto
import ns.StepZeroExt
import ns.WindowHypsMem

namespace WindowCondMem
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge FourierGalerkin GalerkinForce ForceBound ForceSob
  ModeCount CubeCount ForceUniform NormCompare EnstStep EnstGlobal EnstGalerkin ForceTwoScale ForceBilin EnstDiff
  ForceDiff TruncError TruncBound RestrStep GronwallSource EnstGronwall WeightSplit LatticeSum TruncCauchy TruncRate

theorem mem_filter_of {I : Type} (f : I → Bool) : ∀ (l : List I) (r : I), r ∈ l.filter f → r ∈ l
  | [], _, h => nomatch h
  | x :: l, r, h => by
    cases e : f x with
    | true =>
      have h' : r ∈ x :: l.filter f := by rw [List.filter, e] at h; exact h
      cases h' with
      | head => exact List.Mem.head _
      | tail _ h2 => exact List.Mem.tail _ (mem_filter_of f l r h2)
    | false =>
      have h' : r ∈ l.filter f := by rw [List.filter, e] at h; exact h
      exact List.Mem.tail _ (mem_filter_of f l r h')

theorem pairwise_filter {I : Type} (P : I → I → Prop) (f : I → Bool) :
    ∀ l : List I, List.Pairwise P l → List.Pairwise P (l.filter f)
  | [], _ => List.Pairwise.nil
  | x :: l, hp => by
    cases hp with
    | cons hx hl =>
      cases e : f x with
      | true =>
        rw [List.filter, e]
        exact List.Pairwise.cons (fun y hy => hx y (mem_filter_of f l y hy)) (pairwise_filter P f l hl)
      | false =>
        rw [List.filter, e]
        exact pairwise_filter P f l hl

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}
variable (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one) (h10 : K.one ≠ K.zero)

include mul_inv h10 in
/-- **Truncation Cauchy chain over K′ windows from Qmax_A and Qmax_B alone.** -/
theorem large_cond_mem (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (M Mm : Nat) (hMm : M = Mm + 1) (hM : ∀ p, p ∈ l → nrm (kz p) ≤ M + 1) (Rc R' t0 : Nat) (hRM : R' ≤ M)
    (ι h ν Zb Aa Ab iR : R) (hh : O.nn h) (hν : O.nn ν) (hZb : O.nn Zb) (hAa : O.nn Aa) (hAb : O.nn Ab) (hiRn : O.nn iR)
    (hiR : K.mul (K.mul (castN K (Rc + 1)) (castN K (Rc + 1))) iR = K.one)
    (A B : Nat → I → V3 R)
    (hA : ∀ t r, Step K h ν (wt K kz r) (A (t + 1) r) (A t r) (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (A t) (A t) r))
    (hB : ∀ t r, r ∈ l.filter (lowB Rc kz) → Step K h ν (wt K kz r) (B (t + 1) r) (B t r)
      (Nl K (l.filter (lowB Rc kz)) (TriadSparse.delta K kz) ι (kv K kz) (B t) (B t) r))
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
      (fun t r => Nl K l (TriadSparse.delta K kz) ι (kv K kz) (A t) (A t) r)
      (fun t => le_refl' K O.toCone _) (fun t => le_refl' K O.toCone _) hA choice n Qmax hQ hbud
      e D1 D2 D3 he hD1 hD2 hD3 H1 H2 H3 hε K' j (Nat.le_of_lt hj))
    (le_add' K O.toCone _ _ _ _ (le_refl' K O.toCone _)
      (ForceSob.le_mul_right' K O.toCone (RatModel.cast_mono K O.toCone j K' (Nat.le_of_lt hj)) hX))
  have W := fun j (hj : j < K') t (ht : t ≤ n) => WindowHyps.window_hyps K O inv mul_inv h10 l kz hd h1 Mm hM Rl t1
    hRl ι h ν Zb hh hν hν0 hZb A (fun t r => Nl K l (TriadSparse.delta K kz) ι (kv K kz) (A t) (A t) r)
    (fun t => le_refl' K O.toCone _) (fun t => le_refl' K O.toCone _) hA choice n j Qmax _ (hQ j) hbud
    e D1 D2 D3 he hD1 hD2 hD3 H1 H2 H3 hε (hE j hj) t ht
  have hdL : List.Pairwise (fun a b => kz a ≠ kz b) (l.filter (lowB Rc kz)) := pairwise_filter _ (lowB Rc kz) l hd
  have hML : ∀ p, p ∈ (l.filter (lowB Rc kz)) → nrm (kz p) ≤ Mm + 1 + 1 := fun p hp => hM p (mem_filter_of (lowB Rc kz) l p hp)
  have hEb := fun j (hj : j < K') => le_trans' K O.toCone _ _ _
    (StepZeroExt.energy_upto_mem K O inv mul_inv h10 (l.filter (lowB Rc kz)) kz hdL h1 Mm hML Rl t1 hRl ι h ν Zb hh hν hν0 hZb B
      (fun t r => Nl K (l.filter (lowB Rc kz)) (TriadSparse.delta K kz) ι (kv K kz) (B t) (B t) r)
      (fun t => le_refl' K O.toCone _) (fun t => le_refl' K O.toCone _) memb hm hm' hB choice n QmaxB hQB hbudB
      e D1 D2 D3 he hD1 hD2 hD3 H1 H2 H3 hε K' j (Nat.le_of_lt hj))
    (le_add' K O.toCone _ _ _ _ (le_refl' K O.toCone _)
      (ForceSob.le_mul_right' K O.toCone (RatModel.cast_mono K O.toCone j K' (Nat.le_of_lt hj)) hX))
  have WB := fun j (hj : j < K') t (ht : t ≤ n) => WindowHypsMem.window_hyps_mem K O inv mul_inv h10 (l.filter (lowB Rc kz)) kz hdL h1 Mm
    hML Rl t1 hRl ι h ν Zb hh hν hν0 hZb B (fun t r => Nl K (l.filter (lowB Rc kz)) (TriadSparse.delta K kz) ι (kv K kz) (B t) (B t) r)
    (fun t => le_refl' K O.toCone _) (fun t => le_refl' K O.toCone _) memb hm hm' hB choice n j QmaxB _ (hQB j) hbudB
    e D1 D2 D3 he hD1 hD2 hD3 H1 H2 H3 hε (hEb j hj) t ht
  exact WindowShiftUpto.large_chain_upto K O inv mul_inv h10 l kz hd h1 (Mm + 1) hM Rc R' t0 hRM ι h ν Zb Aa Ab iR
    hh hν hZb hAa hAb hiRn hiR A B hA hB n K' (fun j hj t ht => (W j hj t (Nat.le_of_lt ht)).1) _ _ _ _ _ _
    hεA hεB hDA hDB hν0 (fun j hj t ht => (W j hj t ht).2) (fun j hj t ht => (WB j hj t ht).2) hAa_def hAb_def hβc P S0 hPdef hS0def hP iν hνi hiν

end Gen

end WindowCondMem

#print axioms WindowCondMem.mem_filter_of
#print axioms WindowCondMem.pairwise_filter
#print axioms WindowCondMem.large_cond_mem

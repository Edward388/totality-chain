/-
  ns/WindowClosed.lean — T37 (goal G795b, piece g): the large-data truncation Cauchy bound over K′ windows in closed
  form. Under the hypotheses of WindowLarge.large_explicit with k ≥ 1 (windows of n = m·k steps):
    large_closed   Q_d(n·K′) ≤ (2^k)^K′ (Q_d(0) + 2^k S₀),
  with S₀ = n·h·S → 0 as the cutoff grows (TruncRate): the truncation difference stays small on any fixed number of
  windows, provided the local-time hypotheses hold at every window start.

  Lean 4 core plus ns/WindowLarge, ns/WindowGeom.
-/
import ns.WindowLarge
import ns.WindowGeom

namespace WindowClosed
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge FourierGalerkin GalerkinForce ForceBound ForceSob
  ModeCount CubeCount ForceUniform NormCompare EnstStep EnstGlobal EnstGalerkin ForceTwoScale ForceBilin EnstDiff
  ForceDiff TruncError TruncBound RestrStep GronwallSource EnstGronwall WeightSplit LatticeSum TruncCauchy TruncRate

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}
variable (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one) (h10 : K.one ≠ K.zero)

include mul_inv h10 in
/-- **Closed-form large-data truncation Cauchy bound over K′ windows.** -/
theorem large_closed (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (M : Nat) (hM : ∀ p, p ∈ l → nrm (kz p) ≤ M + 1) (Rc R' t0 : Nat) (hRM : R' ≤ M)
    (ι h ν Zb Aa Ab iR : R) (hh : O.nn h) (hν : O.nn ν) (hZb : O.nn Zb) (hAa : O.nn Aa) (hAb : O.nn Ab) (hiRn : O.nn iR)
    (hiR : K.mul (K.mul (castN K (Rc + 1)) (castN K (Rc + 1))) iR = K.one)
    (A B : Nat → I → V3 R)
    (hA : ∀ t r, Step K h ν (wt K kz r) (A (t + 1) r) (A t r) (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (A t) (A t) r))
    (hB : ∀ t r, r ∈ l.filter (lowB Rc kz) → Step K h ν (wt K kz r) (B (t + 1) r) (B t r)
      (Nl K (l.filter (lowB Rc kz)) (TriadSparse.delta K kz) ι (kv K kz) (B t) (B t) r))
    (n : Nat) (hZA : ∀ k t, t < n → Le K O.toCone (Zl K kz l (A (n * k + t))) Zb)
    (εA εB DA DB EA EB : R) (hεA : O.nn εA) (hεB : O.nn εB) (hDA : O.nn DA) (hDB : O.nn DB) (hν0 : ν ≠ K.zero)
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
    (iν : R) (hνi : K.mul ν iν = K.one) (hiν : O.nn iν) (m k : Nat) (hn : n = m * k)
    (ha : O.nn (K.mul (K.mul h (K.add (K.mul (K.mul (two' K) (K.mul (two' K) (two' K))) (K.mul (K.mul ι ι) (K.mul (C1' K inv R') Zb)))
            (K.mul (K.mul (two' K) (two' K)) (K.mul (K.mul ι ι) (K.mul (castN K 135) Ab))))) iν))
    (hm : Le K O.toCone (K.mul (K.add K.one K.one) (K.mul (castN K m) (K.mul (K.mul h (K.add (K.mul (K.mul (two' K) (K.mul (two' K) (two' K))) (K.mul (K.mul ι ι) (K.mul (C1' K inv R') Zb)))
            (K.mul (K.mul (two' K) (two' K)) (K.mul (K.mul ι ι) (K.mul (castN K 135) Ab))))) iν))) K.one)
    (hS0 : O.nn S0)
    (hk : 1 ≤ k) (K' : Nat) :
    Le K O.toCone ((Q K ν h (fun t => Zl K kz (l.filter (lowB Rc kz)) (dF K (restr K (lowB Rc kz) (A t)) (B t)))
          (fun t => Al K kz (l.filter (lowB Rc kz)) (dF K (restr K (lowB Rc kz) (A t)) (B t)))) (n * K'))
      (K.mul (pwr K (pwr K (K.add K.one K.one) k) K') (K.add ((Q K ν h (fun t => Zl K kz (l.filter (lowB Rc kz)) (dF K (restr K (lowB Rc kz) (A t)) (B t)))
          (fun t => Al K kz (l.filter (lowB Rc kz)) (dF K (restr K (lowB Rc kz) (A t)) (B t)))) (n * 0)) (K.mul (pwr K (K.add K.one K.one) k) S0))) := by
  have e := WindowLarge.large_explicit K O inv mul_inv h10 l kz hd h1 M hM Rc R' t0 hRM ι h ν Zb Aa Ab iR hh hν hZb
    hAa hAb hiRn hiR A B hA hB n hZA εA εB DA DB EA EB hεA hεB hDA hDB hν0 hEA hEB hAa_def hAb_def hβc S0 hS0def
    iν hνi hiν m k hn ha hm hS0 K'
  have h2 : Le K O.toCone (K.add K.one K.one) (pwr K (K.add K.one K.one) k) := by
    cases k with
    | zero => exact absurd hk (Nat.not_succ_le_zero 0)
    | succ k' => exact WindowGeom.two_pow_ge K O k'
  have hc : O.nn (pwr K (K.add K.one K.one) k) := pwr_nn K O _ (O.nn_add _ _ (RatModel.nn_one' K O.toCone) (RatModel.nn_one' K O.toCone)) k
  exact le_trans' K O.toCone _ _ _ e (WindowGeom.chain_closed K O _ _ S0 hc h2 hS0 K')

end Gen

end WindowClosed

#print axioms WindowClosed.large_closed

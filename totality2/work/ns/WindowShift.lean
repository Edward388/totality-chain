/-
  ns/WindowShift.lean — T37 (goal G795b, piece b): the large-data truncation Cauchy estimate carried across
  consecutive windows of n steps, over an ordered field with inverses.
    pwr_inv        ν^n·(ν⁻¹)^n = 1,
    scale_chain    ν^n d_{k+1} ≤ P (d_k + s₀) for all k  ⇒  d_K ≤ c^K d_0 + c s₀ Σ_{j<K} c^j,  c = P (ν⁻¹)^n,
    large_window   LargeCauchy.large_cauchy restarted at time n·k (the Galerkin step hypotheses hold at every time,
                   so the shifted sequences A(n·k + ·), B(n·k + ·) satisfy them unchanged): with d_k = Q_d(n·k),
                   ν^n d_{k+1} ≤ P (d_k + n·h·S),
    large_chain    the two combined: if every window start satisfies the local-time hypotheses (Z ≤ Zb and the
                   window H² energy bounds with the same E, D), then d_K ≤ c^K d_0 + c·n·h·S·Σ_{j<K} c^j.
  The remaining hypothesis — the same Zb, E at each window start — is the discrete form of "Q bounded on [0, t₄]".

  Lean 4 core plus ns/LargeCauchy, ns/WindowChain.
-/
import ns.LargeCauchy
import ns.WindowChain

namespace WindowShift
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge FourierGalerkin GalerkinForce ForceBound ForceSob
  ModeCount CubeCount ForceUniform NormCompare EnstStep EnstGlobal EnstGalerkin ForceTwoScale ForceBilin EnstDiff
  ForceDiff TruncError TruncBound RestrStep GronwallSource EnstGronwall WeightSplit LatticeSum TruncCauchy TruncRate

section Ring
variable {R : Type} (K : CRing R) (O : OrdR K)

/-- ν^n·(ν⁻¹)^n = 1 -/
theorem pwr_inv (ν iν : R) (hνi : K.mul ν iν = K.one) : ∀ n : Nat, K.mul (pwr K ν n) (pwr K iν n) = K.one
  | 0 => by show K.mul K.one K.one = K.one; lib_ring
  | n + 1 => by
    show K.mul (K.mul ν (pwr K ν n)) (K.mul iν (pwr K iν n)) = K.one
    calc K.mul (K.mul ν (pwr K ν n)) (K.mul iν (pwr K iν n))
        = K.mul (K.mul ν iν) (K.mul (pwr K ν n) (pwr K iν n)) := by lib_ring
      _ = K.mul K.one K.one := by rw [hνi, pwr_inv ν iν hνi n]
      _ = K.one := by lib_ring

/-- one window, rescaled: ν^n x ≤ P (y + s₀) ⇒ x ≤ c y + c s₀ with c = P (ν⁻¹)^n -/
theorem scale_step (ν iν P s0 x y : R) (n : Nat) (hνi : K.mul ν iν = K.one) (hiν : O.nn iν)
    (h : Le K O.toCone (K.mul (pwr K ν n) x) (K.mul P (K.add y s0))) :
    Le K O.toCone x (K.add (K.mul (K.mul P (pwr K iν n)) y) (K.mul (K.mul P (pwr K iν n)) s0)) := by
  have m := le_mul_nn K O.toCone (pwr K iν n) _ _ (pwr_nn K O iν hiν n) h
  have e1 : K.mul (pwr K iν n) (K.mul (pwr K ν n) x) = x := by
    calc K.mul (pwr K iν n) (K.mul (pwr K ν n) x) = K.mul (K.mul (pwr K ν n) (pwr K iν n)) x := by lib_ring
      _ = K.mul K.one x := by rw [pwr_inv K ν iν hνi n]
      _ = x := by lib_ring
  have e2 : K.mul (pwr K iν n) (K.mul P (K.add y s0))
      = K.add (K.mul (K.mul P (pwr K iν n)) y) (K.mul (K.mul P (pwr K iν n)) s0) := by lib_ring
  rw [e1, e2] at m
  exact m

/-- **window chain from the unscaled window bound** -/
theorem scale_chain (ν iν P s0 : R) (n : Nat) (d : Nat → R) (hνi : K.mul ν iν = K.one) (hiν : O.nn iν)
    (hP : O.nn P) (hwin : ∀ k, Le K O.toCone (K.mul (pwr K ν n) (d (k + 1))) (K.mul P (K.add (d k) s0))) :
    ∀ K' : Nat, Le K O.toCone (d K')
      (K.add (K.mul (pwr K (K.mul P (pwr K iν n)) K') (d 0))
        (K.mul (K.mul (K.mul P (pwr K iν n)) s0) (sumN K (pwr K (K.mul P (pwr K iν n))) K'))) :=
  WindowChain.window_chain K O (K.mul P (pwr K iν n)) (K.mul (K.mul P (pwr K iν n)) s0) d
    (O.nn_mul _ _ hP (pwr_nn K O iν hiν n))
    (fun k => scale_step K O ν iν P s0 (d (k + 1)) (d k) n hνi hiν (hwin k))

end Ring

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}
variable (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one) (h10 : K.one ≠ K.zero)

include mul_inv h10 in
/-- **LargeCauchy on the window [n·k, n·(k+1)]** -/
theorem large_window (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (M : Nat) (hM : ∀ p, p ∈ l → nrm (kz p) ≤ M + 1) (Rc R' t0 : Nat) (hRM : R' ≤ M)
    (ι h ν Zb Aa Ab iR : R) (hh : O.nn h) (hν : O.nn ν) (hZb : O.nn Zb) (hAa : O.nn Aa) (hAb : O.nn Ab) (hiRn : O.nn iR)
    (hiR : K.mul (K.mul (castN K (Rc + 1)) (castN K (Rc + 1))) iR = K.one)
    (A B : Nat → I → V3 R)
    (hA : ∀ t r, Step K h ν (wt K kz r) (A (t + 1) r) (A t r) (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (A t) (A t) r))
    (hB : ∀ t r, r ∈ l.filter (lowB Rc kz) → Step K h ν (wt K kz r) (B (t + 1) r) (B t r)
      (Nl K (l.filter (lowB Rc kz)) (TriadSparse.delta K kz) ι (kv K kz) (B t) (B t) r))
    (n k : Nat) (hZA : ∀ t, t < n → Le K O.toCone (Zl K kz l (A (n * k + t))) Zb)
    (εA εB DA DB EA EB : R) (hεA : O.nn εA) (hεB : O.nn εB) (hDA : O.nn DA) (hDB : O.nn DB) (hν0 : ν ≠ K.zero)
    (hEA : ∀ t, t ≤ n → Le K O.toCone (K.add (K.mul ν (Al K kz l (A (n * k + t))))
      (K.mul (K.mul h εA) (lsum K (fun p => K.mul (K.mul (K.mul (wt K kz p) (wt K kz p)) (wt K kz p))
        (dot3 K (A (n * k + t) p) (A (n * k + t) p))) l)))
      (K.add EA (K.mul (castN K t) (K.mul h DA))))
    (hEB : ∀ t, t ≤ n → Le K O.toCone (K.add (K.mul ν (Al K kz (l.filter (lowB Rc kz)) (B (n * k + t))))
      (K.mul (K.mul h εB) (lsum K (fun p => K.mul (K.mul (K.mul (wt K kz p) (wt K kz p)) (wt K kz p))
        (dot3 K (B (n * k + t) p) (B (n * k + t) p))) (l.filter (lowB Rc kz)))))
      (K.add EB (K.mul (castN K t) (K.mul h DB))))
    (hAa_def : Aa = K.mul (K.add EA (K.mul (castN K n) (K.mul h DA))) (inv ν))
    (hAb_def : Ab = K.mul (K.add EB (K.mul (castN K n) (K.mul h DB))) (inv ν))
    (hβc : Le K O.toCone (K.mul (K.mul (two' K) (K.mul (two' K) (two' K))) (K.mul (K.mul ι ι) (K.mul (C2' K inv R' t0) Zb)))
      (K.mul ν ν)) :
    Le K O.toCone (K.mul (pwr K ν n)
        (Q K ν h (fun t => Zl K kz (l.filter (lowB Rc kz)) (dF K (restr K (lowB Rc kz) (A t)) (B t)))
          (fun t => Al K kz (l.filter (lowB Rc kz)) (dF K (restr K (lowB Rc kz) (A t)) (B t))) (n * (k + 1))))
      (K.mul (pwr K (K.add ν (K.mul h
          (K.add (K.mul (K.mul (two' K) (K.mul (two' K) (two' K))) (K.mul (K.mul ι ι) (K.mul (C1' K inv R') Zb)))
            (K.mul (K.mul (two' K) (two' K)) (K.mul (K.mul ι ι) (K.mul (castN K 135) Ab)))))) n)
        (K.add (Q K ν h (fun t => Zl K kz (l.filter (lowB Rc kz)) (dF K (restr K (lowB Rc kz) (A t)) (B t)))
          (fun t => Al K kz (l.filter (lowB Rc kz)) (dF K (restr K (lowB Rc kz) (A t)) (B t))) (n * k))
          (K.mul (castN K n) (K.mul h (K.mul (two' K)
            (K.add
              (K.mul (two' K) (K.add
                (K.mul (two' K) (K.mul (K.mul ι ι) (K.mul (K.mul Aa iR) (K.mul (C1' K inv R') Zb))))
                (K.mul (two' K) (K.mul (K.mul ι ι) (K.mul Aa (K.mul (C2' K inv R' t0) Zb))))))
              (K.mul (two' K) (K.mul (K.mul ι ι) (K.mul Aa (K.mul (castN K 135) (K.mul Aa iR))))))))))) :=
  LargeCauchy.large_cauchy K O inv mul_inv h10 l kz hd h1 M hM Rc R' t0 hRM ι h ν Zb Aa Ab iR hh hν hZb hAa hAb
    hiRn hiR (fun t => A (n * k + t)) (fun t => B (n * k + t)) (fun t r => hA (n * k + t) r)
    (fun t r hr => hB (n * k + t) r hr) n hZA εA εB DA DB EA EB hεA hεB hDA hDB hν0 hEA hEB hAa_def hAb_def hβc
    n (Nat.le.refl)

include mul_inv h10 in
/-- **Truncation Cauchy bound across K' windows of the large-data problem.** -/
theorem large_chain (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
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
    ∀ K' : Nat, Le K O.toCone
      (Q K ν h (fun t => Zl K kz (l.filter (lowB Rc kz)) (dF K (restr K (lowB Rc kz) (A t)) (B t)))
          (fun t => Al K kz (l.filter (lowB Rc kz)) (dF K (restr K (lowB Rc kz) (A t)) (B t))) (n * K'))
      (K.add (K.mul (pwr K (K.mul P (pwr K iν n)) K')
          (Q K ν h (fun t => Zl K kz (l.filter (lowB Rc kz)) (dF K (restr K (lowB Rc kz) (A t)) (B t)))
            (fun t => Al K kz (l.filter (lowB Rc kz)) (dF K (restr K (lowB Rc kz) (A t)) (B t))) (n * 0)))
        (K.mul (K.mul (K.mul P (pwr K iν n)) S0) (sumN K (pwr K (K.mul P (pwr K iν n))) K'))) := by
  subst hPdef
  subst hS0def
  exact scale_chain K O ν iν _ _ n
    (fun k => Q K ν h (fun t => Zl K kz (l.filter (lowB Rc kz)) (dF K (restr K (lowB Rc kz) (A t)) (B t)))
      (fun t => Al K kz (l.filter (lowB Rc kz)) (dF K (restr K (lowB Rc kz) (A t)) (B t))) (n * k))
    hνi hiν hP
    (fun k => large_window K O inv mul_inv h10 l kz hd h1 M hM Rc R' t0 hRM ι h ν Zb Aa Ab iR hh hν hZb hAa hAb
      hiRn hiR A B hA hB n k (hZA k) εA εB DA DB EA EB hεA hεB hDA hDB hν0 (hEA k) (hEB k) hAa_def hAb_def hβc)

end Gen

end WindowShift

#print axioms WindowShift.pwr_inv
#print axioms WindowShift.scale_step
#print axioms WindowShift.scale_chain
#print axioms WindowShift.large_window
#print axioms WindowShift.large_chain

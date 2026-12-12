/-
  ns/CloseWindowA.lean — T37 goal G795-C3L-3d-5: the window closeness with every level input supplied. LocalFilter
  applied to the full run (the trivial filter, filter_true) gives Z_t(a) ≤ Zb on the window, since equal data give
  equal Q₀; then β_t ≤ 4·cc(C₂)·Zb ≤ ν², and the H² level of the truncated run is abLevel (H2Filter, abLevel_same).
  So Q_n(a − b) ≤ 4Y under hypotheses on the data, the constants and the window length only (close_window).
    filter_true, close_window
  Lean 4 core plus ns/CloseFourN.
-/
import ns.CloseFourN

namespace CloseWindowA
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge FourierGalerkin GalerkinForce ForceBound ForceSob
  ModeCount CubeCount ForceUniform NormCompare EnstGalerkin ForceTwoScale ForceSobW CastZAdd WeightH2 LatticeSum
  RootYoung AgmonAbsorb AgmonCollapse EnstStep EnstStepV H2LocalUniform TruncError
  EnstGlobal ForceBilin EnstDiff ForceDiff EnstGronwall EnstLipschitz TruncDefect WeightSplit TruncCloseErr ErrEps
  EnstLocal EnstLocalGalerkin WindowClose AlphaBar CloseAssemble CloseFour H2Filter LocalFilter

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}
variable (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one) (h10 : K.one ≠ K.zero)

theorem filter_true : ∀ (l : List I), l.filter (fun _ => true) = l
  | [] => rfl
  | x :: xs => congrArg (List.cons x) (filter_true xs)

include mul_inv h10 in
/-- **Window closeness Q_n(a − b) ≤ 4Y with the level inputs supplied (LocalFilter on both runs).** -/
theorem close_window (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (M Mm : Nat) (hM : ∀ p, p ∈ l → nrm (kz p) ≤ M + 1)
    (hM2 : ∀ p, p ∈ l → nrm (kz p) ≤ Mm + 2) (Rc t0 : Nat) (hRM : Rc ≤ M)
    (Rb R' t1 : Nat) (hR' : R' ≤ M)
    (ι h ν νi : R) (hh : O.nn h) (hν : O.nn ν) (hν0 : ν ≠ K.zero) (hνi : O.nn νi) (hm : K.mul νi ν = K.one)
    (a b : Nat → I → V3 R) (n : Nat)
    (ha : ∀ t r, Step K h ν (wt K kz r) (a (t + 1) r) (a t r) (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (a t) (a t) r))
    (hb : ∀ t r, Step K h ν (wt K kz r) (b (t + 1) r) (b t r)
      (Nl K (l.filter (lowB Rb kz)) (TriadSparse.delta K kz) ι (kv K kz) (b t) (b t) r))
    -- the window (LocalFilter)
    (Zb : R) (hZb : O.nn Zb)
    (hβ4 : Le K O.toCone (K.mul (EnstLipschitz.two K) (K.mul (EnstLipschitz.two K) (K.mul (cc K ι (EnstLocalGalerkin.C2 K inv Rc t0)) Zb)))
      (K.mul ν ν))
    (choice : Le K O.toCone (K.mul (cc K ι (EnstLocalGalerkin.C2 K inv Rc t0)) Zb) (K.mul ν ν))
    (hZ0 : K.mul ν Zb = K.add (Q K ν h (Zs K l kz b) (As K l kz b) 0) (Q K ν h (Zs K l kz b) (As K l kz b) 0))
    (hn : Le K O.toCone (K.mul (castN K n) (K.mul h (K.mul (cc K ι (EnstLocalGalerkin.C1 K inv Rc)) (K.mul Zb Zb))))
      (Q K ν h (Zs K l kz b) (As K l kz b) 0))
    -- the H² step (H2Filter)
    (e D1 D2 D3 : R) (he : O.nn e) (hD1 : O.nn D1) (hD2 : O.nn D2) (hD3 : O.nn D3)
    (H1 : Le K O.toCone (K.mul (c3 K (castN K 16)) (q5 K Zb)) (K.mul (c3 K (castN K 9)) (K.mul (four K) (K.mul (c3 K e) D1))))
    (H2 : Le K O.toCone (K.mul (castN K 16) (q5 K Zb)) (K.mul (castN K 9) (K.mul (four K) (K.mul (c3 K e) D2))))
    (H3 : Le K O.toCone (c3 K Zb) (K.mul (four K) (K.mul e D3)))
    (hε : Le K O.toCone (cE K ι e) (K.mul ν ν))
    (hcE : O.nn (cE K ι e)) (hdD : O.nn (dD K ι Zb D1 D2 D3))
    -- the closeness constants (TailA)
    (hk1 : O.nn (kap1 K inv ι Rb R' t1)) (hk3 : O.nn (kap3 K ι))
    (hc : O.nn (K.add (K.mul (kap1 K inv ι Rb R' t1) Zb)
      (K.mul (kap3 K ι) (K.mul (K.mul (iv K inv (Rb + 1)) (iv K inv (Rb + 1)))
        (abLevel K l kz b ν νi h ι e Zb D1 D2 D3 n)))))
    -- the cutoff-free inputs
    (h0 : ∀ p, b 0 p = a 0 p)
    (hgα : O.nn (K.mul νi (K.mul h (alphaBar K inv ι Rc Zb (abLevel K l kz a ν νi h ι e Zb D1 D2 D3 n)))))
    (Y : R) (hX3 : Le K O.toCone (K.mul (kap1 K inv ι Rb R' t1)
          (K.mul (GoodGron.gprod K (fun _ => K.add K.one (K.mul νi (K.mul h (alphaBar K inv ι Rc Zb (abLevel K l kz a ν νi h ι e Zb D1 D2 D3 n))))) n)
            (K.mul (EnstLipschitz.two K) (K.mul Zb (K.mul (castN K n) (K.mul h (abLevel K l kz a ν νi h ι e Zb D1 D2 D3 n))))))) (K.add Y (K.add Y Y)))
    (hW1 : Le K O.toCone (K.mul (K.mul (iv K inv (Rb + 1)) (iv K inv (Rb + 1)))
          (K.mul (GoodGron.gprod K (fun _ => K.add K.one (K.mul νi (K.mul h (alphaBar K inv ι Rc Zb (abLevel K l kz a ν νi h ι e Zb D1 D2 D3 n))))) n)
            (K.mul (EnstLipschitz.two K) (K.mul (kap3 K ι)
              (K.mul (abLevel K l kz a ν νi h ι e Zb D1 D2 D3 n) (K.mul (castN K n) (K.mul h (abLevel K l kz a ν νi h ι e Zb D1 D2 D3 n)))))))) Y) :
    Le K O.toCone (Q K ν h (Zs K l kz (dS K a b)) (As K l kz (dS K a b)) n) (K.add (K.add Y (K.add Y Y)) Y) := by
  have nw : ∀ r, O.nn (wt K kz r) := fun r => dot3_nn K O.toCone _
  -- the full run is the run with the trivial filter
  have ha' : ∀ t r, Step K h ν (wt K kz r) (a (t + 1) r) (a t r)
      (Nl K (l.filter (fun _ => true)) (TriadSparse.delta K kz) ι (kv K kz) (a t) (a t) r) := fun t r => by
    rw [filter_true l]; exact ha t r
  -- equal data: equal Q₀
  have hZ00 : Zs K l kz b 0 = Zs K l kz a 0 := by
    show lsum K (fun r => K.mul (wt K kz r) (dot3 K (b 0 r) (b 0 r))) l
      = lsum K (fun r => K.mul (wt K kz r) (dot3 K (a 0 r) (a 0 r))) l
    exact lsum_ext K _ _ (fun r => by rw [h0 r]) l
  have hA00 : As K l kz b 0 = As K l kz a 0 := by
    show lsum K (fun r => K.mul (K.mul (wt K kz r) (wt K kz r)) (dot3 K (b 0 r) (b 0 r))) l
      = lsum K (fun r => K.mul (K.mul (wt K kz r) (wt K kz r)) (dot3 K (a 0 r) (a 0 r))) l
    exact lsum_ext K _ _ (fun r => by rw [h0 r]) l
  have hQ : Q K ν h (Zs K l kz b) (As K l kz b) 0 = Q K ν h (Zs K l kz a) (As K l kz a) 0 := by
    show K.add (K.mul ν (Zs K l kz b 0)) (K.mul (K.mul h (K.mul ν ν)) (As K l kz b 0))
      = K.add (K.mul ν (Zs K l kz a 0)) (K.mul (K.mul h (K.mul ν ν)) (As K l kz a 0))
    rw [hZ00, hA00]
  have hZ0a : K.mul ν Zb = K.add (Q K ν h (Zs K l kz a) (As K l kz a) 0) (Q K ν h (Zs K l kz a) (As K l kz a) 0) := by
    rw [← hQ]; exact hZ0
  have hna : Le K O.toCone (K.mul (castN K n) (K.mul h (K.mul (cc K ι (EnstLocalGalerkin.C1 K inv Rc)) (K.mul Zb Zb))))
      (Q K ν h (Zs K l kz a) (As K l kz a) 0) := by
    rw [← hQ]; exact hn
  -- the enstrophy level of both runs on the window (LocalFilter)
  have hZa : ∀ t, t < n → Le K O.toCone (Zs K l kz a t) Zb := fun t ht =>
    LocalFilter.local_filter K O inv mul_inv h10 l kz hd h1 M hM Rc t0 hRM ι h ν Zb hh hν hν0 hZb (fun _ => true) a
      ha' choice hZ0a n hna t (Nat.le_of_lt ht)
  have hloc : ∀ t, t ≤ n → Le K O.toCone (Zs K l kz b t) Zb := fun t ht =>
    LocalFilter.local_filter K O inv mul_inv h10 l kz hd h1 M hM Rc t0 hRM ι h ν Zb hh hν hν0 hZb (lowB Rb kz) b
      hb choice hZ0 n hn t ht
  -- the H² level of the truncated run (H2Filter), cutoff-free by abLevel_same
  have nB : ∀ s, O.nn (ForceAbsorb.Bs K kz l (b s)) := fun s =>
    lsum_nn K O.toCone _ (fun q => O.nn_mul _ _ (O.nn_mul _ _ (O.nn_sq _) (dot3_nn K O.toCone _)) (dot3_nn K O.toCone _)) l
  have hAb : ∀ t, t < n → Le K O.toCone (As K l kz b t) (abLevel K l kz a ν νi h ι e Zb D1 D2 D3 n) := fun t ht => by
    rw [← abLevel_same K l kz a b h0 ν νi h ι e Zb D1 D2 D3 n]
    exact level_of_en K O ν νi h (cE K ι e) (dD K ι Zb D1 D2 D3) (fun s => ForceAbsorb.As K kz l (b s))
      (fun s => ForceAbsorb.Bs K kz l (b s)) hνi hm hh hcE nB hdD n t (Nat.le_of_lt ht)
      (H2Filter.h2_filter K O inv mul_inv h10 l kz hd h1 Mm hM2 ι h ν hh hν (lowB Rb kz) b hb Zb e D1 D2 D3
        hZb he hD1 hD2 hD3 H1 H2 H3 hε t (fun s hs => hloc s (Nat.le_of_lt (Nat.lt_trans hs ht))))
  -- β_t ≤ ν² on the window
  have hit : O.nn (inv (castN K (t0 + 1))) := iv_nn K O inv mul_inv h10 t0
  have hiv : O.nn (iv K inv (Rc + 1)) := iv_nn K O inv mul_inv h10 Rc
  have nC2 : O.nn (EnstLocalGalerkin.C2 K inv Rc t0) :=
    O.nn_add _ _ (O.nn_mul _ _ (RatModel.nn_cast K O.toCone _) (O.nn_mul _ _ hit hit))
      (O.nn_mul _ _ (RatModel.nn_cast K O.toCone 135) hiv)
  have n2 : O.nn (EnstLipschitz.two K) := O.nn_add _ _ (RatModel.nn_one' K O.toCone) (RatModel.nn_one' K O.toCone)
  have ncc : O.nn (cc K ι (EnstLocalGalerkin.C2 K inv Rc t0)) := O.nn_mul _ _ (O.nn_mul _ _ n2 (O.nn_sq ι)) nC2
  have hβ : ∀ t, t < n → Le K O.toCone (betaT K inv ι Rc t0 l kz a t) (K.mul ν ν) := fun t ht => by
    have m := le_mul_nn K O.toCone (EnstLipschitz.two K) _ _ n2 (le_mul_nn K O.toCone (EnstLipschitz.two K) _ _ n2
      (le_mul_nn K O.toCone _ _ _ ncc (hZa t ht)))
    have e : betaT K inv ι Rc t0 l kz a t
        = K.mul (EnstLipschitz.two K) (K.mul (EnstLipschitz.two K) (K.mul (cc K ι (EnstLocalGalerkin.C2 K inv Rc t0)) (Zs K l kz a t))) := by
      show K.mul (EnstLipschitz.two K) (K.mul (EnstLipschitz.two K) (K.mul (K.mul (EnstLipschitz.two K) (K.mul ι ι))
          (K.mul (EnstLocalGalerkin.C2 K inv Rc t0) (Zs K l kz a t))))
        = K.mul (EnstLipschitz.two K) (K.mul (EnstLipschitz.two K) (K.mul (K.mul (K.mul (K.add K.one K.one) (K.mul ι ι))
          (EnstLocalGalerkin.C2 K inv Rc t0)) (Zs K l kz a t)))
      generalize EnstLocalGalerkin.C2 K inv Rc t0 = c
      generalize Zs K l kz a t = z
      show K.mul (K.add K.one K.one) (K.mul (K.add K.one K.one) (K.mul (K.mul (K.add K.one K.one) (K.mul ι ι)) (K.mul c z)))
        = K.mul (K.add K.one K.one) (K.mul (K.add K.one K.one) (K.mul (K.mul (K.mul (K.add K.one K.one) (K.mul ι ι)) c) z))
      lib_ring
    rw [e]
    exact le_trans' K O.toCone _ _ _ m hβ4
  exact CloseFourN.close_fourN K O inv mul_inv h10 l kz hd h1 M Mm hM hM2 Rc t0 hRM Rb R' t1 hR' ι h ν νi hh hν hν0 hνi
    hm a b n ha hb hβ Zb hZb choice hZ0 hn e D1 D2 D3 he hD1 hD2 hD3 H1 H2 H3 hε hcE hdD hk1 hk3 hc h0 Zb
    (abLevel K l kz a ν νi h ι e Zb D1 D2 D3 n) hZa hAb hgα Y hX3 hW1

end Gen
end CloseWindowA

#print axioms CloseWindowA.filter_true
#print axioms CloseWindowA.close_window

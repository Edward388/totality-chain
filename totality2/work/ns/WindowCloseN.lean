/-
  ns/WindowCloseN.lean — G795-C3L-3d-5: ns/WindowClose with hβ, hαg asked only for t < n (ns/TailAN).
    window_closeN
  Lean 4 core plus ns/WindowClose, ns/TailAN.
-/
import ns.WindowClose
import ns.TailAN

namespace WindowCloseN
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge FourierGalerkin GalerkinForce ForceBound ForceSob
  ModeCount CubeCount ForceUniform NormCompare EnstGalerkin ForceTwoScale ForceSobW CastZAdd WeightH2 LatticeSum
  RootYoung AgmonAbsorb AgmonCollapse EnstStep EnstStepV H2LocalUniform TruncError
  EnstGlobal ForceBilin EnstDiff ForceDiff EnstGronwall EnstLipschitz TruncDefect WeightSplit TruncCloseErr ErrEps
  EnstLocal EnstLocalGalerkin WindowClose

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}
variable (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one) (h10 : K.one ≠ K.zero)

include mul_inv h10 in
/-- **Window closeness of the full and the truncated runs, with cutoff-independent constants.** -/
theorem window_closeN (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (M Mm : Nat) (hM : ∀ p, p ∈ l → nrm (kz p) ≤ M + 1)
    (hM2 : ∀ p, p ∈ l → nrm (kz p) ≤ Mm + 2) (Rc t0 : Nat) (hRM : Rc ≤ M)
    (Rb R' t1 : Nat) (hR' : R' ≤ M)
    (ι h ν νi g : R) (hh : O.nn h) (hν : O.nn ν) (hν0 : ν ≠ K.zero) (hνi : O.nn νi) (hm : K.mul νi ν = K.one)
    (a b : Nat → I → V3 R) (n : Nat)
    (ha : ∀ t r, Step K h ν (wt K kz r) (a (t + 1) r) (a t r) (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (a t) (a t) r))
    (hb : ∀ t r, Step K h ν (wt K kz r) (b (t + 1) r) (b t r)
      (Nl K (l.filter (lowB Rb kz)) (TriadSparse.delta K kz) ι (kv K kz) (b t) (b t) r))
    (hβ : ∀ t, t < n → Le K O.toCone (betaT K inv ι Rc t0 l kz a t) (K.mul ν ν))
    (hg : Le K O.toCone K.one g) (hαg : ∀ t, t < n → Le K O.toCone (K.add ν (K.mul h (alphaT K inv ι Rc l kz a b t))) (K.mul ν g))
    -- the window (LocalFilter)
    (Zb : R) (hZb : O.nn Zb)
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
    (SA : R) (hk1 : O.nn (kap1 K inv ι Rb R' t1)) (hk3 : O.nn (kap3 K ι))
    (hSA : Le K O.toCone (sumN K (fun t => K.mul h (As K l kz b t)) n) SA)
    (hc : O.nn (K.add (K.mul (kap1 K inv ι Rb R' t1) Zb)
      (K.mul (kap3 K ι) (K.mul (K.mul (iv K inv (Rb + 1)) (iv K inv (Rb + 1)))
        (abLevel K l kz b ν νi h ι e Zb D1 D2 D3 n))))) :
    Le K O.toCone (Q K ν h (Zs K l kz (dS K a b)) (As K l kz (dS K a b)) n)
      (K.mul (GoodGron.gprod K (fun _ => g) n) (K.add (Q K ν h (Zs K l kz (dS K a b)) (As K l kz (dS K a b)) 0)
        (K.mul (EnstLipschitz.two K) (K.mul (K.add (K.mul (kap1 K inv ι Rb R' t1) Zb)
          (K.mul (kap3 K ι) (K.mul (K.mul (iv K inv (Rb + 1)) (iv K inv (Rb + 1)))
            (abLevel K l kz b ν νi h ι e Zb D1 D2 D3 n)))) SA)))) := by
  have hloc : ∀ t, t ≤ n → Le K O.toCone (Zs K l kz b t) Zb := fun t ht =>
    LocalFilter.local_filter K O inv mul_inv h10 l kz hd h1 M hM Rc t0 hRM ι h ν Zb hh hν hν0 hZb (lowB Rb kz) b
      hb choice hZ0 n hn t ht
  have nB : ∀ s, O.nn (ForceAbsorb.Bs K kz l (b s)) := fun s =>
    lsum_nn K O.toCone _ (fun q => O.nn_mul _ _ (O.nn_mul _ _ (O.nn_sq _) (dot3_nn K O.toCone _)) (dot3_nn K O.toCone _)) l
  have hlev : ∀ t, t < n → Le K O.toCone (As K l kz b t) (abLevel K l kz b ν νi h ι e Zb D1 D2 D3 n) := fun t ht =>
    level_of_en K O ν νi h (cE K ι e) (dD K ι Zb D1 D2 D3) (fun s => ForceAbsorb.As K kz l (b s))
      (fun s => ForceAbsorb.Bs K kz l (b s)) hνi hm hh hcE nB hdD n t (Nat.le_of_lt ht)
      (H2Filter.h2_filter K O inv mul_inv h10 l kz hd h1 Mm hM2 ι h ν hh hν (lowB Rb kz) b hb Zb e D1 D2 D3
        hZb he hD1 hD2 hD3 H1 H2 H3 hε t (fun s hs => hloc s (Nat.le_of_lt (Nat.lt_trans hs ht))))
  exact TailAN.close_tailN K O inv mul_inv h10 l kz hd h1 M hM Rc t0 hRM Rb R' t1 hR' ι h ν g hh hν hν0 a b n ha hb hβ
    hg hαg Zb _ SA hk1 hk3 (fun t ht => hloc t (Nat.le_of_lt ht)) hlev hSA hc

end Gen
end WindowCloseN

#print axioms WindowCloseN.window_closeN

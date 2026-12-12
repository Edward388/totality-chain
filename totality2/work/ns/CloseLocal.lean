/-
  ns/CloseLocal.lean — G795-C3L-2b: the unconditional short-window closeness. For the truncated run b (filtered
  nonlinearity) the local enstrophy step holds with a = cc(C1), b = cc(C2) (step_b); on the window of
  LocalFilter.local_filter it gives Z_t(b) ≤ Zb, and DissChoice.diss_choice gives the H² time sum
      Σ_{t<n} h·A_t(b) ≤ h·A_0 + c⁻¹·(νZ_0 + h·c·A_0 + n·h·cc(C1)·Zb²)   (sa_local);
  with CloseLevel.close_level: Q_n(a − b) ≤ gⁿ·(Q_0(a − b) + 2κ·Zb·SA) with no assumption on run b beyond its
  initial data (close_local).
    step_b, sa_local, close_local
  Lean 4 core plus ns/LocalFilter, ns/DissChoice, ns/CloseSupZ.
-/
import ns.LocalFilter
import ns.DissChoice
import ns.CloseSupZ

namespace CloseLocal
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge FourierGalerkin GalerkinForce ForceBound ForceSob
  ModeCount CubeCount ForceUniform NormCompare EnstStep EnstGlobal EnstGalerkin ForceTwoScale ForceBilin EnstDiff
  ForceDiff EnstGronwall LatticeSum TruncDefect TruncError WeightSplit TruncCloseErr EnstLocal
  EnstLocalGalerkin LocalFilter

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}
variable (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one) (h10 : K.one ≠ K.zero)

include mul_inv h10 in
/-- The local enstrophy step of the truncated run. -/
theorem step_b (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (M : Nat) (hM : ∀ p, p ∈ l → nrm (kz p) ≤ M + 1) (Rc t0 : Nat) (hRM : Rc ≤ M)
    (ι h ν : R) (hh : O.nn h) (hν : O.nn ν) (inN : I → Bool) (b : Nat → I → V3 R)
    (hs : ∀ t r, Step K h ν (wt K kz r) (b (t + 1) r) (b t r)
      (Nl K (l.filter inN) (TriadSparse.delta K kz) ι (kv K kz) (b t) (b t) r)) (s : Nat) :
    Le K O.toCone (Q K ν h (Zs K l kz b) (As K l kz b) (s + 1))
      (K.add (K.mul ν (Zs K l kz b s)) (K.mul h (K.add (K.mul (cc K ι (C1 K inv Rc)) (K.mul (Zs K l kz b s) (Zs K l kz b s)))
        (K.mul (cc K ι (C2 K inv Rc t0)) (K.mul (As K l kz b s) (Zs K l kz b s)))))) := by
  have hw : ∀ r, O.nn (wt K kz r) := fun r => dot3_nn K O.toCone _
  have st := enst_step K O.toCone l h ν hh hν (wt K kz) hw (b (s + 1)) (b s) _ (hs s)
  have hb := le_mul_nn K O.toCone h _ _ hh (ts_filter K O inv mul_inv h10 l kz hd h1 M hM Rc t0 hRM ι inN (b s))
  have st2 := le_trans' K O.toCone _ _ _ st (le_add' K O.toCone _ _ _ _ (le_refl' K O.toCone _) hb)
  refine le_trans' K O.toCone _ _ _ st2 ⟨K.zero, O.nn_zero, ?_⟩
  show K.add (K.add (K.mul ν (Zs K l kz b s)) (K.mul h (K.add
      (K.mul (K.add K.one K.one) (K.mul (K.mul ι ι) (K.mul (Zs K l kz b s) (K.mul (C1 K inv Rc) (Zs K l kz b s)))))
      (K.mul (K.add K.one K.one) (K.mul (K.mul ι ι) (K.mul (As K l kz b s) (K.mul (C2 K inv Rc t0) (Zs K l kz b s)))))))) K.zero
    = K.add (K.mul ν (Zs K l kz b s)) (K.mul h (K.add (K.mul (K.mul (K.mul (K.add K.one K.one) (K.mul ι ι)) (C1 K inv Rc))
        (K.mul (Zs K l kz b s) (Zs K l kz b s)))
      (K.mul (K.mul (K.mul (K.add K.one K.one) (K.mul ι ι)) (C2 K inv Rc t0)) (K.mul (As K l kz b s) (Zs K l kz b s)))))
  lib_ring

include mul_inv h10 in
/-- The H² time sum of the truncated run on a level window. -/
theorem sa_local (Rc t0 : Nat) (l : List I) (kz : I → Mode) (ι h ν c cinv Zb : R) (hh : O.nn h) (hc : O.nn c)
    (hci : O.nn cinv) (hcc1 : K.mul c cinv = K.one) (b : Nat → I → V3 R)
    (step : ∀ s, Le K O.toCone (Q K ν h (Zs K l kz b) (As K l kz b) (s + 1))
      (K.add (K.mul ν (Zs K l kz b s)) (K.mul h (K.add (K.mul (cc K ι (C1 K inv Rc)) (K.mul (Zs K l kz b s) (Zs K l kz b s)))
        (K.mul (cc K ι (C2 K inv Rc t0)) (K.mul (As K l kz b s) (Zs K l kz b s)))))))
    (hbZ : Le K O.toCone (K.mul (cc K ι (C2 K inv Rc t0)) Zb) c) (hcc : Le K O.toCone (K.add c c) (K.mul ν ν))
    (hν : O.nn ν) (n : Nat) (hz : ∀ t, t < n → Le K O.toCone (Zs K l kz b t) Zb) :
    Le K O.toCone (sumN K (fun t => K.mul h (As K l kz b t)) n)
      (K.add (K.mul h (As K l kz b 0)) (K.mul cinv (K.add (K.add (K.mul ν (Zs K l kz b 0)) (K.mul (K.mul h c) (As K l kz b 0)))
        (K.mul (castN K n) (K.mul h (K.mul (cc K ι (C1 K inv Rc)) (K.mul Zb Zb))))))) := by
  have hw : ∀ r, O.nn (wt K kz r) := fun r => dot3_nn K O.toCone _
  have hiv : O.nn (iv K inv (Rc + 1)) := iv_nn K O inv mul_inv h10 Rc
  have two : O.nn (K.add K.one K.one) := O.nn_add _ _ (RatModel.nn_one' K O.toCone) (RatModel.nn_one' K O.toCone)
  have hc1 : O.nn (cc K ι (C1 K inv Rc)) := O.nn_mul _ _ (O.nn_mul _ _ two (O.nn_sq ι))
    (O.nn_add _ _ (O.nn_mul _ _ (RatModel.nn_cast K O.toCone _) (RatModel.nn_one' K O.toCone))
      (O.nn_mul _ _ (RatModel.nn_cast K O.toCone _) hiv))
  have hc2 : O.nn (cc K ι (C2 K inv Rc t0)) := O.nn_mul _ _ (O.nn_mul _ _ two (O.nn_sq ι))
    (O.nn_add _ _ (O.nn_mul _ _ (RatModel.nn_cast K O.toCone _) (O.nn_sq _))
      (O.nn_mul _ _ (RatModel.nn_cast K O.toCone _) hiv))
  have hZ : ∀ t, O.nn (Zs K l kz b t) := fun t =>
    lsum_nn K O.toCone _ (fun r => O.nn_mul _ _ (hw r) (dot3_nn K O.toCone _)) l
  have hA : ∀ t, O.nn (As K l kz b t) := fun t =>
    lsum_nn K O.toCone _ (fun r => O.nn_mul _ _ (O.nn_sq _) (dot3_nn K O.toCone _)) l
  have D := DissChoice.diss_choice K O ν h (cc K ι (C1 K inv Rc)) (cc K ι (C2 K inv Rc t0)) c Zb (Zs K l kz b) (As K l kz b)
    hh hc1 hc2 hZ hA step hbZ hcc n hz
  have D2 := CloseSupZ.drop_left K O _ _ _
    (O.nn_add _ _ (O.nn_mul _ _ hν (hZ n)) (O.nn_mul _ _ (O.nn_mul _ _ hh hc) (hA n))) D
  have e : K.mul (K.mul h c) (sumN K (fun t => As K l kz b (t + 1)) n)
      = K.mul h (K.mul c (sumN K (fun t => As K l kz b (t + 1)) n)) := by
    generalize sumN K (fun t => As K l kz b (t + 1)) n = S; lib_ring
  rw [e] at D2
  have D3 := CloseSupZ.div_le K O cinv c h _ _ hci hcc1 D2
  exact le_trans' K O.toCone _ _ _ (CloseSupZ.shift_le K O h (As K l kz b) hh hA n)
    (le_add' K O.toCone _ _ _ _ (le_refl' K O.toCone _) D3)

include mul_inv h10 in
/-- **Unconditional short-window closeness of the truncation.** -/
theorem close_local (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (M : Nat) (hM : ∀ p, p ∈ l → nrm (kz p) ≤ M + 1) (Rc t0 : Nat) (hRM : Rc ≤ M)
    (Rb R' t1 : Nat) (hR' : R' ≤ M) (Rl tl : Nat) (hRl : Rl ≤ M)
    (ι h ν g : R) (hh : O.nn h) (hν : O.nn ν) (hν0 : ν ≠ K.zero) (a b : Nat → I → V3 R)
    (ha : ∀ t r, Step K h ν (wt K kz r) (a (t + 1) r) (a t r) (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (a t) (a t) r))
    (hb : ∀ t r, Step K h ν (wt K kz r) (b (t + 1) r) (b t r)
      (Nl K (l.filter (lowB Rb kz)) (TriadSparse.delta K kz) ι (kv K kz) (b t) (b t) r))
    (hβ : ∀ t, Le K O.toCone (betaT K inv ι Rc t0 l kz a t) (K.mul ν ν))
    (hg : Le K O.toCone K.one g) (hαg : ∀ t, Le K O.toCone (K.add ν (K.mul h (alphaT K inv ι Rc l kz a b t))) (K.mul ν g))
    (Zb c cinv : R) (hZb : O.nn Zb) (hc : O.nn c) (hci : O.nn cinv) (hcc1 : K.mul c cinv = K.one)
    (choice : Le K O.toCone (K.mul (cc K ι (C2 K inv Rl tl)) Zb) (K.mul ν ν))
    (hbZ : Le K O.toCone (K.mul (cc K ι (C2 K inv Rl tl)) Zb) c) (hcc : Le K O.toCone (K.add c c) (K.mul ν ν))
    (hZ0 : K.mul ν Zb = K.add (Q K ν h (Zs K l kz b) (As K l kz b) 0) (Q K ν h (Zs K l kz b) (As K l kz b) 0))
    (n : Nat) (hn : Le K O.toCone (K.mul (castN K n) (K.mul h (K.mul (cc K ι (C1 K inv Rl)) (K.mul Zb Zb))))
      (Q K ν h (Zs K l kz b) (As K l kz b) 0)) :
    Le K O.toCone (Q K ν h (Zs K l kz (EnstLipschitz.dS K a b)) (As K l kz (EnstLipschitz.dS K a b)) n)
      (K.mul (GoodGron.gprod K (fun _ => g) n) (K.add (Q K ν h (Zs K l kz (EnstLipschitz.dS K a b)) (As K l kz (EnstLipschitz.dS K a b)) 0)
        (K.mul (K.mul (EnstLipschitz.two K) (ErrAZ.kap K inv ι R' t1)) (K.mul Zb
          (K.add (K.mul h (As K l kz b 0)) (K.mul cinv (K.add (K.add (K.mul ν (Zs K l kz b 0)) (K.mul (K.mul h c) (As K l kz b 0)))
            (K.mul (castN K n) (K.mul h (K.mul (cc K ι (C1 K inv Rl)) (K.mul Zb Zb))))))))))) := by
  have hsup : ∀ t, t < n → Le K O.toCone (Zs K l kz b t) Zb := fun t ht =>
    local_filter K O inv mul_inv h10 l kz hd h1 M hM Rl tl hRl ι h ν Zb hh hν hν0 hZb (lowB Rb kz) b hb choice hZ0 n hn t
      (Nat.le_of_lt ht)
  have SA := sa_local K O inv mul_inv h10 Rl tl l kz ι h ν c cinv Zb hh hc hci hcc1 b
    (step_b K O inv mul_inv h10 l kz hd h1 M hM Rl tl hRl ι h ν hh hν (lowB Rb kz) b hb) hbZ hcc hν n hsup
  exact CloseLevel.close_level K O inv mul_inv h10 l kz hd h1 M hM Rc t0 hRM Rb R' t1 hR' ι h ν g hh hν hν0 a b
    ha hb hβ hg hαg Zb _ n hsup SA hZb

end Gen
end CloseLocal

#print axioms CloseLocal.step_b
#print axioms CloseLocal.sa_local
#print axioms CloseLocal.close_local

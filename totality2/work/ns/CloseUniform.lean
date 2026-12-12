/-
  ns/CloseUniform.lean — G795-C3L-3a: the window made independent of the cutoff. The local bound only needs
  Q_0 ≤ Q0 with νZb = 2Q0 and n·h·cc(C1)·Zb² ≤ Q0 (local_time3); the truncated initial data b_0 = restr(a_0) has
  Q_0(b) ≤ Q_0(a) (q0_restr). So with Q0 = Q_0(a) the window n and the level Zb depend on the full data only, and
  close_uniform gives Q_n(a − b) ≤ gⁿ(Q_0(a − b) + 2κ·Zb·SA) on it for every cutoff Rb.
    q0_restr, local_time3, close_uniform
  Lean 4 core plus ns/CloseLocal.
-/
import ns.CloseLocal

namespace CloseUniform
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge FourierGalerkin GalerkinForce ForceBound ForceSob
  ModeCount CubeCount ForceUniform NormCompare EnstStep EnstGlobal EnstGalerkin ForceTwoScale ForceBilin EnstDiff
  ForceDiff EnstGronwall LatticeSum TruncDefect TruncError WeightSplit TruncCloseErr EnstLocal
  EnstLocalGalerkin LocalFilter

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}
variable (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one) (h10 : K.one ≠ K.zero)

theorem q0_restr (l : List I) (kz : I → Mode) (ν h : R) (hν : O.nn ν) (hh : O.nn h) (inN : I → Bool)
    (a b : Nat → I → V3 R) (hb0 : ∀ r, b 0 r = restr K inN (a 0) r) :
    Le K O.toCone (Q K ν h (Zs K l kz b) (As K l kz b) 0) (Q K ν h (Zs K l kz a) (As K l kz a) 0) := by
  have hw : ∀ r, O.nn (wt K kz r) := fun r => dot3_nn K O.toCone _
  have hZ : Le K O.toCone (Zs K l kz b 0) (Zs K l kz a 0) := by
    show Le K O.toCone (lsum K (fun r => K.mul (wt K kz r) (dot3 K (b 0 r) (b 0 r))) l)
      (lsum K (fun r => K.mul (wt K kz r) (dot3 K (a 0 r) (a 0 r))) l)
    rw [lsum_ext K _ _ (fun r => by rw [hb0 r]) l]
    exact lsum_le K O.toCone _ _ (fun p => TruncBound.part_leW K O (wt K kz p) (hw p) (a 0) p (inN p)) l
  have hA : Le K O.toCone (As K l kz b 0) (As K l kz a 0) := by
    show Le K O.toCone (lsum K (fun r => K.mul (K.mul (wt K kz r) (wt K kz r)) (dot3 K (b 0 r) (b 0 r))) l)
      (lsum K (fun r => K.mul (K.mul (wt K kz r) (wt K kz r)) (dot3 K (a 0 r) (a 0 r))) l)
    rw [lsum_ext K _ _ (fun r => by rw [hb0 r]) l]
    exact lsum_le K O.toCone _ _ (fun p => TruncBound.part_leW K O _ (O.nn_mul _ _ (hw p) (hw p)) (a 0) p (inN p)) l
  exact le_add' K O.toCone _ _ _ _ (le_mul_nn K O.toCone _ _ _ hν hZ)
    (le_mul_nn K O.toCone _ _ _ (O.nn_mul _ _ hh (O.nn_sq ν)) hA)

include mul_inv h10 in
theorem local_time3 (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (M : Nat) (hM : ∀ p, p ∈ l → nrm (kz p) ≤ M + 1) (Rc t0 : Nat) (hRM : Rc ≤ M)
    (ι h ν Zb : R) (hh : O.nn h) (hν : O.nn ν) (hν0 : ν ≠ K.zero) (hZb : O.nn Zb)
    (a N : Nat → I → V3 R)
    (hN2 : ∀ t, Le K O.toCone (lsum K (fun r => dot3 K (N t r) (N t r)) l) (TSR K inv ι Rc t0 l kz (a t)))
    (hs : ∀ t r, Step K h ν (wt K kz r) (a (t + 1) r) (a t r) (N t r))
    (choice : Le K O.toCone (K.mul (cc K ι (C2 K inv Rc t0)) Zb) (K.mul ν ν))
    (Q0 : R) (hQ : Le K O.toCone (Q K ν h (Zs K l kz a) (As K l kz a) 0) Q0) (hZ0 : K.mul ν Zb = K.add Q0 Q0)
    (n : Nat) (hn : Le K O.toCone (K.mul (castN K n) (K.mul h (K.mul (cc K ι (C1 K inv Rc)) (K.mul Zb Zb)))) Q0)
    (t : Nat) (ht : t ≤ n) :
    Le K O.toCone (Q K ν h (Zs K l kz a) (As K l kz a) t) (K.add Q0 Q0) ∧ Le K O.toCone (Zs K l kz a t) Zb := by
  have budget : Le K O.toCone (K.add (Q K ν h (Zs K l kz a) (As K l kz a) 0)
      (K.mul (castN K n) (K.mul h (K.mul (cc K ι (C1 K inv Rc)) (K.mul Zb Zb))))) (K.mul ν Zb) := by
    rw [hZ0]; exact le_add' K O.toCone _ _ _ _ hQ hn
  have q := local_galerkin2 K O inv mul_inv h10 l kz hd h1 M hM Rc t0 hRM ι h ν Zb hh hν hν0 hZb a N hN2 hs choice n
    budget t ht
  have hD : O.nn (K.mul h (K.mul (cc K ι (C1 K inv Rc)) (K.mul Zb Zb))) := by
    have hiv : O.nn (iv K inv (Rc + 1)) := iv_nn K O inv mul_inv h10 Rc
    have two : O.nn (K.add K.one K.one) := O.nn_add _ _ (RatModel.nn_one' K O.toCone) (RatModel.nn_one' K O.toCone)
    exact O.nn_mul _ _ hh (O.nn_mul _ _ (O.nn_mul _ _ (O.nn_mul _ _ two (O.nn_sq ι))
      (O.nn_add _ _ (O.nn_mul _ _ (RatModel.nn_cast K O.toCone _) (RatModel.nn_one' K O.toCone))
        (O.nn_mul _ _ (RatModel.nn_cast K O.toCone _) hiv))) (O.nn_sq Zb))
  have tn := ForceSob.le_mul_right' K O.toCone (RatModel.cast_mono K O.toCone t n ht) hD
  have q2 := le_trans' K O.toCone _ _ _ q (le_add' K O.toCone _ _ _ _ hQ (le_trans' K O.toCone _ _ _ tn hn))
  refine ⟨q2, ?_⟩
  have hA : O.nn (As K l kz a t) :=
    lsum_nn K O.toCone _ (fun r => O.nn_mul _ _ (O.nn_sq _) (dot3_nn K O.toCone _)) l
  have hz : Le K O.toCone (K.mul ν (Zs K l kz a t)) (Q K ν h (Zs K l kz a) (As K l kz a) t) :=
    ⟨K.mul (K.mul h (K.mul ν ν)) (As K l kz a t), O.nn_mul _ _ (O.nn_mul _ _ hh (O.nn_sq ν)) hA, rfl⟩
  rw [← hZ0] at q2
  exact le_of_mul_le K O ν _ _ hν hν0 (le_trans' K O.toCone _ _ _ hz q2)

include mul_inv h10 in
/-- **Short-window closeness on a cutoff-independent window of the truncation.** -/
theorem close_uniform (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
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
    (Q0 : R) (hQ : Le K O.toCone (Q K ν h (Zs K l kz b) (As K l kz b) 0) Q0) (hZ0 : K.mul ν Zb = K.add Q0 Q0)
    (n : Nat) (hn : Le K O.toCone (K.mul (castN K n) (K.mul h (K.mul (cc K ι (C1 K inv Rl)) (K.mul Zb Zb)))) Q0) :
    Le K O.toCone (Q K ν h (Zs K l kz (EnstLipschitz.dS K a b)) (As K l kz (EnstLipschitz.dS K a b)) n)
      (K.mul (GoodGron.gprod K (fun _ => g) n) (K.add (Q K ν h (Zs K l kz (EnstLipschitz.dS K a b)) (As K l kz (EnstLipschitz.dS K a b)) 0)
        (K.mul (K.mul (EnstLipschitz.two K) (ErrAZ.kap K inv ι R' t1)) (K.mul Zb
          (K.add (K.mul h (As K l kz b 0)) (K.mul cinv (K.add (K.add (K.mul ν (Zs K l kz b 0)) (K.mul (K.mul h c) (As K l kz b 0)))
            (K.mul (castN K n) (K.mul h (K.mul (cc K ι (C1 K inv Rl)) (K.mul Zb Zb))))))))))) := by
  have hsup : ∀ t, t < n → Le K O.toCone (Zs K l kz b t) Zb := fun t ht =>
    (local_time3 K O inv mul_inv h10 l kz hd h1 M hM Rl tl hRl ι h ν Zb hh hν hν0 hZb b
      (fun t r => Nl K (l.filter (lowB Rb kz)) (TriadSparse.delta K kz) ι (kv K kz) (b t) (b t) r)
      (fun t => ts_filter K O inv mul_inv h10 l kz hd h1 M hM Rl tl hRl ι (lowB Rb kz) (b t)) hb choice Q0 hQ hZ0 n hn t
      (Nat.le_of_lt ht)).2
  have SA := CloseLocal.sa_local K O inv mul_inv h10 Rl tl l kz ι h ν c cinv Zb hh hc hci hcc1 b
    (CloseLocal.step_b K O inv mul_inv h10 l kz hd h1 M hM Rl tl hRl ι h ν hh hν (lowB Rb kz) b hb) hbZ hcc hν n hsup
  exact CloseLevel.close_level K O inv mul_inv h10 l kz hd h1 M hM Rc t0 hRM Rb R' t1 hR' ι h ν g hh hν hν0 a b
    ha hb hβ hg hαg Zb _ n hsup SA hZb

end Gen
end CloseUniform

#print axioms CloseUniform.q0_restr
#print axioms CloseUniform.local_time3
#print axioms CloseUniform.close_uniform

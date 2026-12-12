/-
  ns/LocalFilter.lean — G795-C3L: the large-data local enstrophy bound for the truncated run. The nonlinearity on
  the filtered list equals the full one on restricted fields (TruncError.restr_eq), so the two-scale bound
  (ForceTwoScale.two_scale) holds for it with the norms of the unrestricted field (ts_filter). EnstLocalGalerkin /
  EnstLocalTime are restated with that bound as hypothesis (local_galerkin2, local_time2), giving for the truncated
  run b: Z_t(b) ≤ Zb = 2Q_0/ν on n·h·c₁Zb² ≤ Q_0 (local_filter) — the cutoff-uniform level CloseSupZ needs, on a
  window depending only on Q_0, ν and the cutoff constants.
    TSR, ts_mono, ts_filter, local_galerkin2, local_time2, local_filter
  Lean 4 core plus ns/EnstLocalTime, ns/TruncBound.
-/
import ns.EnstLocalTime
import ns.TruncBound
import ns.WeightedCS

namespace LocalFilter
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge FourierGalerkin GalerkinForce ForceBound ForceSob
  ModeCount CubeCount ForceUniform NormCompare EnstStep EnstGlobal EnstGalerkin ForceTwoScale EnstLocal
  EnstLocalGalerkin LatticeSum TruncError WeightSplit

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}
variable (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one) (h10 : K.one ≠ K.zero)

/-- The right side of the two-scale bound for u = v. -/
def TSR (ι : R) (Rc t0 : Nat) (l : List I) (kz : I → Mode) (u : I → V3 R) : R :=
  K.add
    (K.mul (K.add K.one K.one) (K.mul (K.mul ι ι) (K.mul (lsum K (fun p => K.mul (wt K kz p) (dot3 K (u p) (u p))) l)
      (K.mul (C1 K inv Rc) (lsum K (fun q => K.mul (wt K kz q) (dot3 K (u q) (u q))) l)))))
    (K.mul (K.add K.one K.one) (K.mul (K.mul ι ι) (K.mul (lsum K (fun p => K.mul (K.mul (wt K kz p) (wt K kz p)) (dot3 K (u p) (u p))) l)
      (K.mul (C2 K inv Rc t0) (lsum K (fun q => K.mul (wt K kz q) (dot3 K (u q) (u q))) l)))))

include mul_inv h10 in
theorem ts_mono (ι : R) (Rc t0 : Nat) (l : List I) (kz : I → Mode) (inN : I → Bool) (u : I → V3 R) :
    Le K O.toCone (TSR K inv ι Rc t0 l kz (restr K inN u)) (TSR K inv ι Rc t0 l kz u) := by
  have hw : ∀ r, O.nn (wt K kz r) := fun r => dot3_nn K O.toCone _
  have n2 : O.nn (K.add K.one K.one) := O.nn_add _ _ (RatModel.nn_one' K O.toCone) (RatModel.nn_one' K O.toCone)
  have nι : O.nn (K.mul ι ι) := O.nn_sq ι
  have hiv : O.nn (iv K inv (Rc + 1)) := iv_nn K O inv mul_inv h10 Rc
  have hit : O.nn (inv (castN K (t0 + 1))) := iv_nn K O inv mul_inv h10 t0
  have n135 : O.nn (castN K 135) := RatModel.nn_cast K O.toCone 135
  have nC1 : O.nn (C1 K inv Rc) :=
    O.nn_add _ _ (O.nn_mul _ _ (RatModel.nn_cast K O.toCone _) (RatModel.nn_one' K O.toCone)) (O.nn_mul _ _ n135 hiv)
  have nC2 : O.nn (C2 K inv Rc t0) :=
    O.nn_add _ _ (O.nn_mul _ _ (RatModel.nn_cast K O.toCone _) (O.nn_mul _ _ hit hit)) (O.nn_mul _ _ n135 hiv)
  have nZr : O.nn (lsum K (fun p => K.mul (wt K kz p) (dot3 K (restr K inN u p) (restr K inN u p))) l) :=
    lsum_nn K O.toCone _ (fun r => O.nn_mul _ _ (hw r) (dot3_nn K O.toCone _)) l
  have nZ : O.nn (lsum K (fun p => K.mul (wt K kz p) (dot3 K (u p) (u p))) l) :=
    lsum_nn K O.toCone _ (fun r => O.nn_mul _ _ (hw r) (dot3_nn K O.toCone _)) l
  have nAr : O.nn (lsum K (fun p => K.mul (K.mul (wt K kz p) (wt K kz p)) (dot3 K (restr K inN u p) (restr K inN u p))) l) :=
    lsum_nn K O.toCone _ (fun r => O.nn_mul _ _ (O.nn_mul _ _ (hw r) (hw r)) (dot3_nn K O.toCone _)) l
  have hZ : Le K O.toCone (lsum K (fun p => K.mul (wt K kz p) (dot3 K (restr K inN u p) (restr K inN u p))) l)
      (lsum K (fun p => K.mul (wt K kz p) (dot3 K (u p) (u p))) l) :=
    lsum_le K O.toCone _ _ (fun p => TruncBound.part_leW K O (wt K kz p) (hw p) u p (inN p)) l
  have hA : Le K O.toCone (lsum K (fun p => K.mul (K.mul (wt K kz p) (wt K kz p)) (dot3 K (restr K inN u p) (restr K inN u p))) l)
      (lsum K (fun p => K.mul (K.mul (wt K kz p) (wt K kz p)) (dot3 K (u p) (u p))) l) :=
    lsum_le K O.toCone _ _ (fun p => TruncBound.part_leW K O _ (O.nn_mul _ _ (hw p) (hw p)) u p (inN p)) l
  exact le_add' K O.toCone _ _ _ _
    (le_mul_nn K O.toCone _ _ _ n2 (le_mul_nn K O.toCone _ _ _ nι
      (WeightedCS.le_mul_both' K O.toCone _ _ _ _ nZr (O.nn_mul _ _ nC1 nZ) hZ (le_mul_nn K O.toCone _ _ _ nC1 hZ))))
    (le_mul_nn K O.toCone _ _ _ n2 (le_mul_nn K O.toCone _ _ _ nι
      (WeightedCS.le_mul_both' K O.toCone _ _ _ _ nAr (O.nn_mul _ _ nC2 nZ) hA (le_mul_nn K O.toCone _ _ _ nC2 hZ))))

include mul_inv h10 in
/-- **Two-scale bound for the filtered nonlinearity.** -/
theorem ts_filter (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (M : Nat) (hM : ∀ p, p ∈ l → nrm (kz p) ≤ M + 1) (Rc t0 : Nat) (hRM : Rc ≤ M)
    (ι : R) (inN : I → Bool) (u : I → V3 R) :
    Le K O.toCone (lsum K (fun r => dot3 K (Nl K (l.filter inN) (TriadSparse.delta K kz) ι (kv K kz) u u r)
        (Nl K (l.filter inN) (TriadSparse.delta K kz) ι (kv K kz) u u r)) l)
      (TSR K inv ι Rc t0 l kz u) := by
  rw [lsum_ext K _ _ (fun r => by rw [restr_eq K l inN _ ι _ u u r]) l]
  exact le_trans' K O.toCone _ _ _
    (two_scale K O inv mul_inv h10 l kz hd h1 M hM Rc t0 hRM ι (restr K inN u) (restr K inN u))
    (ts_mono K O inv mul_inv h10 ι Rc t0 l kz inN u)

include mul_inv h10 in
theorem local_galerkin2 (l : List I) (kz : I → Mode) (_hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (_h1 : ∀ p, 1 ≤ nrm (kz p)) (M : Nat) (_hM : ∀ p, p ∈ l → nrm (kz p) ≤ M + 1) (Rc t0 : Nat) (_hRM : Rc ≤ M)
    (ι h ν Zb : R) (hh : O.nn h) (hν : O.nn ν) (hν0 : ν ≠ K.zero) (hZb : O.nn Zb)
    (a N : Nat → I → V3 R)
    (hN2 : ∀ t, Le K O.toCone (lsum K (fun r => dot3 K (N t r) (N t r)) l) (TSR K inv ι Rc t0 l kz (a t)))
    (hs : ∀ t r, Step K h ν (wt K kz r) (a (t + 1) r) (a t r) (N t r))
    (choice : Le K O.toCone (K.mul (cc K ι (C2 K inv Rc t0)) Zb) (K.mul ν ν)) (n : Nat)
    (budget : Le K O.toCone (K.add (Q K ν h (Zs K l kz a) (As K l kz a) 0)
      (K.mul (castN K n) (K.mul h (K.mul (cc K ι (C1 K inv Rc)) (K.mul Zb Zb))))) (K.mul ν Zb))
    (t : Nat) (ht : t ≤ n) :
    Le K O.toCone (Q K ν h (Zs K l kz a) (As K l kz a) t)
      (K.add (Q K ν h (Zs K l kz a) (As K l kz a) 0) (K.mul (castN K t) (K.mul h (K.mul (cc K ι (C1 K inv Rc)) (K.mul Zb Zb))))) := by
  have hw : ∀ r, O.nn (wt K kz r) := fun r => dot3_nn K O.toCone _
  have hZ : ∀ t, O.nn (Zs K l kz a t) := fun t =>
    lsum_nn K O.toCone _ (fun r => O.nn_mul _ _ (hw r) (dot3_nn K O.toCone _)) l
  have hA : ∀ t, O.nn (As K l kz a t) := fun t =>
    lsum_nn K O.toCone _ (fun r => O.nn_mul _ _ (O.nn_sq _) (dot3_nn K O.toCone _)) l
  have hiv : O.nn (iv K inv (Rc + 1)) := iv_nn K O inv mul_inv h10 Rc
  have two : O.nn (K.add K.one K.one) := O.nn_add _ _ (RatModel.nn_one' K O.toCone) (RatModel.nn_one' K O.toCone)
  have hc1 : O.nn (cc K ι (C1 K inv Rc)) := O.nn_mul _ _ (O.nn_mul _ _ two (O.nn_sq ι))
    (O.nn_add _ _ (O.nn_mul _ _ (RatModel.nn_cast K O.toCone _) (RatModel.nn_one' K O.toCone))
      (O.nn_mul _ _ (RatModel.nn_cast K O.toCone _) hiv))
  have hc2 : O.nn (cc K ι (C2 K inv Rc t0)) := O.nn_mul _ _ (O.nn_mul _ _ two (O.nn_sq ι))
    (O.nn_add _ _ (O.nn_mul _ _ (RatModel.nn_cast K O.toCone _) (O.nn_sq _))
      (O.nn_mul _ _ (RatModel.nn_cast K O.toCone _) hiv))
  refine local_bound K O ν h _ _ Zb (Zs K l kz a) (As K l kz a) hν hν0 hh hc1 hc2 hZb hZ hA ?_ choice n budget t ht
  intro s
  have st := enst_step K O.toCone l h ν hh hν (wt K kz) hw (a (s + 1)) (a s) (N s) (hs s)
  have hb := le_mul_nn K O.toCone h _ _ hh (hN2 s)
  have st2 := le_trans' K O.toCone _ _ _ st (le_add' K O.toCone _ _ _ _ (le_refl' K O.toCone _) hb)
  refine le_trans' K O.toCone _ _ _ st2 ⟨K.zero, O.nn_zero, ?_⟩
  show K.add (K.add (K.mul ν (Zs K l kz a s)) (K.mul h (K.add
      (K.mul (K.add K.one K.one) (K.mul (K.mul ι ι) (K.mul (Zs K l kz a s) (K.mul (C1 K inv Rc) (Zs K l kz a s)))))
      (K.mul (K.add K.one K.one) (K.mul (K.mul ι ι) (K.mul (As K l kz a s) (K.mul (C2 K inv Rc t0) (Zs K l kz a s)))))))) K.zero
    = K.add (K.mul ν (Zs K l kz a s)) (K.mul h (K.add (K.mul (K.mul (K.mul (K.add K.one K.one) (K.mul ι ι)) (C1 K inv Rc))
        (K.mul (Zs K l kz a s) (Zs K l kz a s)))
      (K.mul (K.mul (K.mul (K.add K.one K.one) (K.mul ι ι)) (C2 K inv Rc t0)) (K.mul (As K l kz a s) (Zs K l kz a s)))))
  lib_ring

include mul_inv h10 in
theorem local_time2 (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (M : Nat) (hM : ∀ p, p ∈ l → nrm (kz p) ≤ M + 1) (Rc t0 : Nat) (hRM : Rc ≤ M)
    (ι h ν Zb : R) (hh : O.nn h) (hν : O.nn ν) (hν0 : ν ≠ K.zero) (hZb : O.nn Zb)
    (a N : Nat → I → V3 R)
    (hN2 : ∀ t, Le K O.toCone (lsum K (fun r => dot3 K (N t r) (N t r)) l) (TSR K inv ι Rc t0 l kz (a t)))
    (hs : ∀ t r, Step K h ν (wt K kz r) (a (t + 1) r) (a t r) (N t r))
    (choice : Le K O.toCone (K.mul (cc K ι (C2 K inv Rc t0)) Zb) (K.mul ν ν))
    (hZ0 : K.mul ν Zb = K.add (Q K ν h (Zs K l kz a) (As K l kz a) 0) (Q K ν h (Zs K l kz a) (As K l kz a) 0))
    (n : Nat) (hn : Le K O.toCone (K.mul (castN K n) (K.mul h (K.mul (cc K ι (C1 K inv Rc)) (K.mul Zb Zb))))
      (Q K ν h (Zs K l kz a) (As K l kz a) 0))
    (t : Nat) (ht : t ≤ n) :
    Le K O.toCone (Q K ν h (Zs K l kz a) (As K l kz a) t)
        (K.add (Q K ν h (Zs K l kz a) (As K l kz a) 0) (Q K ν h (Zs K l kz a) (As K l kz a) 0))
      ∧ Le K O.toCone (Zs K l kz a t) Zb := by
  have budget : Le K O.toCone (K.add (Q K ν h (Zs K l kz a) (As K l kz a) 0)
      (K.mul (castN K n) (K.mul h (K.mul (cc K ι (C1 K inv Rc)) (K.mul Zb Zb))))) (K.mul ν Zb) := by
    rw [hZ0]; exact le_add' K O.toCone _ _ _ _ (le_refl' K O.toCone _) hn
  have q := local_galerkin2 K O inv mul_inv h10 l kz hd h1 M hM Rc t0 hRM ι h ν Zb hh hν hν0 hZb a N hN2 hs choice n
    budget t ht
  have hD : O.nn (K.mul h (K.mul (cc K ι (C1 K inv Rc)) (K.mul Zb Zb))) := by
    have hiv : O.nn (iv K inv (Rc + 1)) := iv_nn K O inv mul_inv h10 Rc
    have two : O.nn (K.add K.one K.one) := O.nn_add _ _ (RatModel.nn_one' K O.toCone) (RatModel.nn_one' K O.toCone)
    exact O.nn_mul _ _ hh (O.nn_mul _ _ (O.nn_mul _ _ (O.nn_mul _ _ two (O.nn_sq ι))
      (O.nn_add _ _ (O.nn_mul _ _ (RatModel.nn_cast K O.toCone _) (RatModel.nn_one' K O.toCone))
        (O.nn_mul _ _ (RatModel.nn_cast K O.toCone _) hiv))) (O.nn_sq Zb))
  have tn := ForceSob.le_mul_right' K O.toCone (RatModel.cast_mono K O.toCone t n ht) hD
  have q2 := le_trans' K O.toCone _ _ _ q (le_add' K O.toCone _ _ _ _ (le_refl' K O.toCone _) (le_trans' K O.toCone _ _ _ tn hn))
  refine ⟨q2, ?_⟩
  have hA : O.nn (As K l kz a t) :=
    lsum_nn K O.toCone _ (fun r => O.nn_mul _ _ (O.nn_sq _) (dot3_nn K O.toCone _)) l
  have hz : Le K O.toCone (K.mul ν (Zs K l kz a t)) (Q K ν h (Zs K l kz a) (As K l kz a) t) :=
    ⟨K.mul (K.mul h (K.mul ν ν)) (As K l kz a t), O.nn_mul _ _ (O.nn_mul _ _ hh (O.nn_sq ν)) hA, rfl⟩
  rw [← hZ0] at q2
  exact le_of_mul_le K O ν _ _ hν hν0 (le_trans' K O.toCone _ _ _ hz q2)


include mul_inv h10 in
/-- **Local enstrophy level of the truncated run.** -/
theorem local_filter (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (M : Nat) (hM : ∀ p, p ∈ l → nrm (kz p) ≤ M + 1) (Rc t0 : Nat) (hRM : Rc ≤ M)
    (ι h ν Zb : R) (hh : O.nn h) (hν : O.nn ν) (hν0 : ν ≠ K.zero) (hZb : O.nn Zb) (inN : I → Bool)
    (b : Nat → I → V3 R)
    (hs : ∀ t r, Step K h ν (wt K kz r) (b (t + 1) r) (b t r)
      (Nl K (l.filter inN) (TriadSparse.delta K kz) ι (kv K kz) (b t) (b t) r))
    (choice : Le K O.toCone (K.mul (cc K ι (C2 K inv Rc t0)) Zb) (K.mul ν ν))
    (hZ0 : K.mul ν Zb = K.add (Q K ν h (Zs K l kz b) (As K l kz b) 0) (Q K ν h (Zs K l kz b) (As K l kz b) 0))
    (n : Nat) (hn : Le K O.toCone (K.mul (castN K n) (K.mul h (K.mul (cc K ι (C1 K inv Rc)) (K.mul Zb Zb))))
      (Q K ν h (Zs K l kz b) (As K l kz b) 0))
    (t : Nat) (ht : t ≤ n) : Le K O.toCone (Zs K l kz b t) Zb :=
  (local_time2 K O inv mul_inv h10 l kz hd h1 M hM Rc t0 hRM ι h ν Zb hh hν hν0 hZb b
    (fun t r => Nl K (l.filter inN) (TriadSparse.delta K kz) ι (kv K kz) (b t) (b t) r)
    (fun t => ts_filter K O inv mul_inv h10 l kz hd h1 M hM Rc t0 hRM ι inN (b t)) hs choice hZ0 n hn t ht).2

end Gen
end LocalFilter

#print axioms LocalFilter.ts_mono
#print axioms LocalFilter.ts_filter
#print axioms LocalFilter.local_galerkin2
#print axioms LocalFilter.local_time2
#print axioms LocalFilter.local_filter

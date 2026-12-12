/-
  ns/LocalHolder.lean — T37 cycle 1359 (goal G805b): Hölder-1/2 equicontinuity on the large-data local window, over
  an ordered field. Hypotheses of EnstLocalGalerkin.local_galerkin with the cutoff choice tightened to
  2c₂Zb ≤ ν² (c₁ = cc(ι, C1), c₂ = cc(ι, C2)) and the budget Q_0 + n·h·c₁Zb² ≤ νZb; c = 135ι². For t + k ≤ n:
    local_step     the local enstrophy step νZ' + hν²A' ≤ νZ + h(c₁Z² + c₂AZ) as a lemma
    sum_le_upto    termwise bounds below k give the bound on the partial sum
    sumN_split     Σ_{j<t+k} A_j = Σ_{j<t} A_j + Σ_{j<k} A_{t+j}
    local_holder   ν²·Σ_r |a_{t+k,r} − a_{t,r}|² ≤ k·(4hν(cZb + ν²)Zb)
  no smallness of the data, constants independent of the truncation.

  Lean 4 core plus ns/LocalDiss, ns/EnstLocalGalerkin, ns/TimeLip, ns/TimeLipN.
-/
import ns.LocalDiss
import ns.EnstLocalGalerkin
import ns.TimeLip
import ns.TimeLipN

namespace LocalHolder
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge FourierGalerkin GalerkinForce ForceBound ForceSob
  ModeCount CubeCount ForceUniform NormCompare EnstStep EnstGlobal EnstGalerkin ForceTwoScale EnstLocal
  EnstLocalGalerkin LatticeSum

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}
variable (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one) (h10 : K.one ≠ K.zero)

include mul_inv h10 in
theorem local_step (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (M : Nat) (hM : ∀ p, p ∈ l → nrm (kz p) ≤ M + 1) (Rc t0 : Nat) (hRM : Rc ≤ M)
    (ι h ν : R) (hh : O.nn h) (hν : O.nn ν) (a N : Nat → I → V3 R)
    (hN : ∀ t, Le K O.toCone (lsum K (fun r => dot3 K (N t r) (N t r)) l)
      (lsum K (fun r => dot3 K (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (a t) (a t) r)
        (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (a t) (a t) r)) l))
    (hs : ∀ t r, Step K h ν (wt K kz r) (a (t + 1) r) (a t r) (N t r)) (s : Nat) :
    Le K O.toCone (Q K ν h (Zs K l kz a) (As K l kz a) (s + 1))
      (K.add (K.mul ν (Zs K l kz a s)) (K.mul h (K.add (K.mul (cc K ι (C1 K inv Rc)) (K.mul (Zs K l kz a s) (Zs K l kz a s)))
        (K.mul (cc K ι (C2 K inv Rc t0)) (K.mul (As K l kz a s) (Zs K l kz a s)))))) := by
  have hw : ∀ r, O.nn (wt K kz r) := fun r => dot3_nn K O.toCone _
  have st := enst_step K O.toCone l h ν hh hν (wt K kz) hw (a (s + 1)) (a s) (N s) (hs s)
  have ts := two_scale K O inv mul_inv h10 l kz hd h1 M hM Rc t0 hRM ι (a s) (a s)
  have hb := le_mul_nn K O.toCone h _ _ hh (le_trans' K O.toCone _ _ _ (hN s) ts)
  have st2 := le_trans' K O.toCone _ _ _ st (le_add' K O.toCone _ _ _ _ (le_refl' K O.toCone _) hb)
  refine le_trans' K O.toCone _ _ _ st2 ⟨K.zero, O.nn_zero, ?_⟩
  show K.add (K.add (K.mul ν (Zs K l kz a s)) (K.mul h (K.add
      (K.mul (K.add K.one K.one) (K.mul (K.mul ι ι) (K.mul (Zs K l kz a s) (K.mul (C1 K inv Rc) (Zs K l kz a s)))))
      (K.mul (K.add K.one K.one) (K.mul (K.mul ι ι) (K.mul (As K l kz a s) (K.mul (C2 K inv Rc t0) (Zs K l kz a s)))))))) K.zero
    = K.add (K.mul ν (Zs K l kz a s)) (K.mul h (K.add (K.mul (K.mul (K.mul (K.add K.one K.one) (K.mul ι ι)) (C1 K inv Rc))
        (K.mul (Zs K l kz a s) (Zs K l kz a s)))
      (K.mul (K.mul (K.mul (K.add K.one K.one) (K.mul ι ι)) (C2 K inv Rc t0)) (K.mul (As K l kz a s) (Zs K l kz a s)))))
  lib_ring

theorem sum_le_upto (f g : Nat → R) : ∀ k, (∀ j, j < k → Le K O.toCone (f j) (g j)) →
    Le K O.toCone (sumN K f k) (sumN K g k)
  | 0, _ => le_refl' K O.toCone _
  | k + 1, h => le_add' K O.toCone _ _ _ _ (sum_le_upto f g k (fun j hj => h j (Nat.lt_succ_of_lt hj))) (h k (Nat.lt_succ_self k))

theorem sumN_split (A : Nat → R) (t : Nat) : ∀ k, sumN K A (t + k) = K.add (sumN K A t) (sumN K (fun j => A (t + j)) k)
  | 0 => by show sumN K A t = K.add (sumN K A t) K.zero; lib_ring
  | k + 1 => by
    show K.add (sumN K A (t + k)) (A (t + k)) = K.add (sumN K A t) (K.add (sumN K (fun j => A (t + j)) k) (A (t + k)))
    rw [sumN_split A t k]; lib_ring

include mul_inv h10 in
theorem local_holder (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (M : Nat) (hM : ∀ p, p ∈ l → nrm (kz p) ≤ M + 1) (Rc t0 : Nat) (hRM : Rc ≤ M)
    (ι h ν Zb : R) (hh : O.nn h) (hν : O.nn ν) (hν0 : ν ≠ K.zero) (hZb : O.nn Zb)
    (a N : Nat → I → V3 R)
    (hN : ∀ t, Le K O.toCone (lsum K (fun r => dot3 K (N t r) (N t r)) l)
      (lsum K (fun r => dot3 K (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (a t) (a t) r)
        (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (a t) (a t) r)) l))
    (hs : ∀ t r, Step K h ν (wt K kz r) (a (t + 1) r) (a t r) (N t r))
    (choice2 : Le K O.toCone (K.mul (K.add (cc K ι (C2 K inv Rc t0)) (cc K ι (C2 K inv Rc t0))) Zb) (K.mul ν ν)) (n : Nat)
    (budget : Le K O.toCone (K.add (Q K ν h (Zs K l kz a) (As K l kz a) 0)
      (K.mul (castN K n) (K.mul h (K.mul (cc K ι (C1 K inv Rc)) (K.mul Zb Zb))))) (K.mul ν Zb))
    (t k : Nat) (htk : t + k ≤ n) :
    Le K O.toCone
      (K.mul (K.mul ν ν) (lsum K (fun r => dot3 K (EnstDiff.sub3 K (a (t + k) r) (a t r)) (EnstDiff.sub3 K (a (t + k) r) (a t r))) l))
      (K.mul (castN K k) (K.mul (K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.mul h ν))
        (K.mul (K.add (K.mul (K.mul (castN K 135) (K.mul ι ι)) Zb) (K.mul ν ν)) Zb))) := by
  have hw : ∀ r, O.nn (wt K kz r) := fun r => dot3_nn K O.toCone _
  have hZ : ∀ t, O.nn (Zs K l kz a t) := fun t => lsum_nn K O.toCone _ (fun r => O.nn_mul _ _ (hw r) (dot3_nn K O.toCone _)) l
  have hA : ∀ t, O.nn (As K l kz a t) := fun t => lsum_nn K O.toCone _ (fun r => O.nn_mul _ _ (O.nn_sq _) (dot3_nn K O.toCone _)) l
  have hiv : O.nn (iv K inv (Rc + 1)) := iv_nn K O inv mul_inv h10 Rc
  have two : O.nn (K.add K.one K.one) := O.nn_add _ _ (RatModel.nn_one' K O.toCone) (RatModel.nn_one' K O.toCone)
  have hc1 : O.nn (cc K ι (C1 K inv Rc)) := O.nn_mul _ _ (O.nn_mul _ _ two (O.nn_sq ι))
    (O.nn_add _ _ (O.nn_mul _ _ (RatModel.nn_cast K O.toCone _) (RatModel.nn_one' K O.toCone))
      (O.nn_mul _ _ (RatModel.nn_cast K O.toCone _) hiv))
  have hc2 : O.nn (cc K ι (C2 K inv Rc t0)) := O.nn_mul _ _ (O.nn_mul _ _ two (O.nn_sq ι))
    (O.nn_add _ _ (O.nn_mul _ _ (RatModel.nn_cast K O.toCone _) (O.nn_sq _))
      (O.nn_mul _ _ (RatModel.nn_cast K O.toCone _) hiv))
  have hc : O.nn (K.mul (castN K 135) (K.mul ι ι)) := O.nn_mul _ _ (RatModel.nn_cast K O.toCone 135) (O.nn_sq ι)
  have choice : Le K O.toCone (K.mul (cc K ι (C2 K inv Rc t0)) Zb) (K.mul ν ν) :=
    le_trans' K O.toCone _ _ _ ⟨K.mul (cc K ι (C2 K inv Rc t0)) Zb, O.nn_mul _ _ hc2 hZb, by lib_ring⟩ choice2
  have stp := local_step K O inv mul_inv h10 l kz hd h1 M hM Rc t0 hRM ι h ν hh hν a N hN hs
  have hD : O.nn (K.mul h (K.mul (cc K ι (C1 K inv Rc)) (K.mul Zb Zb))) := O.nn_mul _ _ hh (O.nn_mul _ _ hc1 (O.nn_sq Zb))
  -- Z_s ≤ Zb for s ≤ n
  have zs : ∀ s, s ≤ n → Le K O.toCone (Zs K l kz a s) Zb := by
    intro s hsn
    have lb := local_bound K O ν h _ _ Zb (Zs K l kz a) (As K l kz a) hν hν0 hh hc1 hc2 hZb hZ hA stp choice n budget s hsn
    have tn := ForceSob.le_mul_right' K O.toCone (RatModel.cast_mono K O.toCone s n hsn) hD
    have q1 := le_trans' K O.toCone _ _ _ lb (le_trans' K O.toCone _ _ _ (le_add' K O.toCone _ _ _ _ (le_refl' K O.toCone _) tn) budget)
    have hz : Le K O.toCone (K.mul ν (Zs K l kz a s)) (Q K ν h (Zs K l kz a) (As K l kz a) s) :=
      ⟨K.mul (K.mul h (K.mul ν ν)) (As K l kz a s), O.nn_mul _ _ (O.nn_mul _ _ hh (O.nn_sq ν)) (hA s), rfl⟩
    exact le_of_mul_le K O ν _ _ hν hν0 (le_trans' K O.toCone _ _ _ hz q1)
  -- one step: D_s ≤ 2h²(cZb + ν²)A_s
  have stepD : ∀ s, s ≤ n → Le K O.toCone
      (lsum K (fun r => dot3 K (EnstDiff.sub3 K (a (s + 1) r) (a s r)) (EnstDiff.sub3 K (a (s + 1) r) (a s r))) l)
      (K.mul (K.mul (K.add K.one K.one) (K.mul h h)) (K.mul (K.add (K.mul (K.mul (castN K 135) (K.mul ι ι)) Zb) (K.mul ν ν)) (As K l kz a s))) := by
    intro s hsn
    have tl := TimeLip.time_lip K O.toCone l h ν hh hν (wt K kz) hw (a (s + 1)) (a s) (N s) (hs s)
    have fu := force_uniform K O inv mul_inv h10 l kz hd h1 M hM ι (kv K kz) (a s) (a s)
    have hH : Le K O.toCone (lsum K (fun p => K.mul (K.mul (mu K kz p) (mu K kz p)) (dot3 K (a s p) (a s p))) l) (As K l kz a s) :=
      lsum_le K O.toCone _ _ (fun p => le_mul_right' K O.toCone (nrm4_le K O.toCone (kz p)) (dot3_nn K O.toCone _)) l
    have m1 := le_mul_right' K O.toCone hH (O.nn_mul _ _ (RatModel.nn_cast K O.toCone 135) (hZ s))
    have m2 := le_mul_nn K O.toCone (K.mul ι ι) _ _ (O.nn_sq ι) m1
    have hb : Le K O.toCone (lsum K (fun r => dot3 K (N s r) (N s r)) l)
        (K.mul (K.mul (castN K 135) (K.mul ι ι)) (K.mul (As K l kz a s) Zb)) := by
      have z := le_mul_nn K O.toCone (K.mul (K.mul (castN K 135) (K.mul ι ι)) (As K l kz a s)) _ _ (O.nn_mul _ _ hc (hA s)) (zs s hsn)
      refine le_trans' K O.toCone _ _ _ (hN s) (le_trans' K O.toCone _ _ _ fu (le_trans' K O.toCone _ _ _ m2
        (le_trans' K O.toCone _ _ _ ⟨K.zero, O.nn_zero, ?_⟩ (le_trans' K O.toCone _ _ _ z ⟨K.zero, O.nn_zero, ?_⟩))))
      all_goals lib_ring
    have b2 := le_mul_nn K O.toCone (K.mul (K.add K.one K.one) (K.mul h h)) _ _ (O.nn_mul _ _ two (O.nn_sq h)) hb
    refine le_trans' K O.toCone _ _ _ tl (le_trans' K O.toCone _ _ _ (le_add' K O.toCone _ _ _ _ b2 (le_refl' K O.toCone _)) ⟨K.zero, O.nn_zero, ?_⟩)
    unfold As
    lib_ring
  -- sum over the k steps from t
  have ss := sum_le_upto K O _ _ k (fun j hj => stepD (t + j) (Nat.le_trans (Nat.le_of_lt (Nat.add_lt_add_left hj t)) htk))
  rw [NSChain.sumN_mul_left K _ _ k, NSChain.sumN_mul_left K _ _ k] at ss
  -- dissipation up to t + k
  have ld := LocalDiss.local_diss K O ν h _ _ Zb (Zs K l kz a) (As K l kz a) hν hν0 hh hc1 hc2 hZb hZ hA stp choice2 n budget (t + k) htk
  rw [sumN_split K (As K l kz a) t k] at ld
  have tn := ForceSob.le_mul_right' K O.toCone (RatModel.cast_mono K O.toCone (t + k) n htk) hD
  have nQ := O.nn_add _ _ (O.nn_mul _ _ hν (hZ (t + k))) (O.nn_mul _ _ (O.nn_mul _ _ hh (O.nn_sq ν)) (hA (t + k)))
  have nS0 := NSChain.sumN_nn K O.toCone (As K l kz a) hA t
  have ln := TimeLipN.lip_n K O.toCone l (fun j => a (t + j)) k
  generalize sumN K (fun j => lsum K (fun r => dot3 K (EnstDiff.sub3 K (a (t + j + 1) r) (a (t + j) r))
      (EnstDiff.sub3 K (a (t + j + 1) r) (a (t + j) r))) l) k = D at ss ln
  generalize sumN K (fun j => As K l kz a (t + j)) k = SA at ss ld
  -- hν²·SA ≤ 2νZb
  have sa : Le K O.toCone (K.mul (K.mul h (K.mul ν ν)) SA) (K.mul (K.add K.one K.one) (K.mul ν Zb)) := by
    have b2 := le_mul_nn K O.toCone (K.add K.one K.one) _ _ two
      (le_trans' K O.toCone _ _ _ (le_add' K O.toCone _ _ _ _ (le_refl' K O.toCone (Q K ν h (Zs K l kz a) (As K l kz a) 0)) tn) budget)
    refine le_trans' K O.toCone _ _ _ ⟨K.add (K.mul (K.add K.one K.one) (Q K ν h (Zs K l kz a) (As K l kz a) (t + k)))
        (K.mul (K.mul h (K.mul ν ν)) (sumN K (As K l kz a) t)),
      O.nn_add _ _ (O.nn_mul _ _ two nQ) (O.nn_mul _ _ (O.nn_mul _ _ hh (O.nn_sq ν)) nS0), by lib_ring⟩
      (le_trans' K O.toCone _ _ _ ld (le_trans' K O.toCone _ _ _ ⟨K.zero, O.nn_zero, by lib_ring⟩ b2))
  have hcz : O.nn (K.add (K.mul (K.mul (castN K 135) (K.mul ι ι)) Zb) (K.mul ν ν)) := O.nn_add _ _ (O.nn_mul _ _ hc hZb) (O.nn_sq ν)
  have f1 := le_mul_nn K O.toCone (K.mul ν ν) _ _ (O.nn_sq ν) ss
  have f2 := le_mul_nn K O.toCone (K.mul (K.mul (K.add K.one K.one) h) (K.add (K.mul (K.mul (castN K 135) (K.mul ι ι)) Zb) (K.mul ν ν))) _ _
    (O.nn_mul _ _ (O.nn_mul _ _ two hh) hcz) sa
  have fD : Le K O.toCone (K.mul (K.mul ν ν) D)
      (K.mul (K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.mul h ν))
        (K.mul (K.add (K.mul (K.mul (castN K 135) (K.mul ι ι)) Zb) (K.mul ν ν)) Zb)) := by
    refine le_trans' K O.toCone _ _ _ f1 (le_trans' K O.toCone _ _ _ ⟨K.zero, O.nn_zero, ?_⟩ (le_trans' K O.toCone _ _ _ f2 ⟨K.zero, O.nn_zero, ?_⟩))
    all_goals lib_ring
  have g := le_mul_nn K O.toCone (castN K k) _ _ (RatModel.nn_cast K O.toCone k) fD
  have l3 := le_mul_nn K O.toCone (K.mul ν ν) _ _ (O.nn_sq ν) ln
  refine le_trans' K O.toCone _ _ _ l3 (le_trans' K O.toCone _ _ _ ⟨K.zero, O.nn_zero, ?_⟩ g)
  show K.add (K.mul (K.mul ν ν) (K.mul (castN K k) D)) K.zero = K.mul (castN K k) (K.mul (K.mul ν ν) D)
  lib_ring

end Gen

end LocalHolder

#print axioms LocalHolder.local_step
#print axioms LocalHolder.sum_le_upto
#print axioms LocalHolder.sumN_split
#print axioms LocalHolder.local_holder

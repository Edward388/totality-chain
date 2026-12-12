/-
  ns/HolderSmall.lean — T37 cycle 1353 (goal G803 — done): Hölder-1/2 equicontinuity in time for small data with no
  H² hypothesis, over an ordered field. Implicit Fourier–Galerkin scheme, Leray-projected force (Σ|N|² ≤ Σ|Nl|²),
  c = 135ι², Q = νZ + hν²A. If 2c·Q_0 ≤ ν³ then for every t and n
    holder_small   ν³·Σ_r |a_{t+n,r} − a_{t,r}|² ≤ n·(4h·(c·Q_0 + ν³)·Q_0),
  i.e. |a(t + τ) − a(t)|²_{L²} ≤ 4τ(cQ_0 + ν³)Q_0/ν³ for τ = nh: a modulus √τ independent of the truncation, using
  only the time-integrated H² norm (EnstDiss) instead of a pointwise H² bound (compare EquiCont).
  Pieces: step_nu (ν·|a_{s+1} − a_s|² ≤ 2h²(cQ_0 + ν³)A_s), then TimeLipN.lip_n and EnstDiss.enst_diss from time t.

  Lean 4 core plus ns/TimeLip, ns/TimeLipN, ns/EnstDiss, ns/EventH2 (proj_step), ns/Dyadic (sumN_le).
-/
import ns.TimeLip
import ns.TimeLipN
import ns.EnstDiss
import ns.EventH2
import ns.Dyadic

namespace HolderSmall
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge FourierGalerkin GalerkinForce ForceBound ForceSob
  ModeCount CubeCount ForceUniform NormCompare EnstStep EnstGalerkin EnstGlobal

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}
variable (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one) (h10 : K.one ≠ K.zero)

include mul_inv h10 in
theorem holder_small (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (M : Nat) (hM : ∀ p, p ∈ l → nrm (kz p) ≤ M + 1)
    (ι h ν : R) (hh : O.nn h) (hν : O.nn ν) (hν0 : ν ≠ K.zero) (a N : Nat → I → V3 R)
    (hN : ∀ t, Le K O.toCone (lsum K (fun r => dot3 K (N t r) (N t r)) l)
      (lsum K (fun r => dot3 K (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (a t) (a t) r)
        (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (a t) (a t) r)) l))
    (hs : ∀ t r, Step K h ν (wt K kz r) (a (t + 1) r) (a t r) (N t r))
    (small : Le K O.toCone (K.mul (K.add (K.mul (castN K 135) (K.mul ι ι)) (K.mul (castN K 135) (K.mul ι ι)))
      (Q K ν h (Zs K l kz a) (As K l kz a) 0)) (K.mul ν (K.mul ν ν))) (t n : Nat) :
    Le K O.toCone
      (K.mul (K.mul ν (K.mul ν ν)) (lsum K (fun r => dot3 K (EnstDiff.sub3 K (a (t + n) r) (a t r)) (EnstDiff.sub3 K (a (t + n) r) (a t r))) l))
      (K.mul (castN K n) (K.mul (K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) h)
        (K.mul (K.add (K.mul (K.mul (castN K 135) (K.mul ι ι)) (Q K ν h (Zs K l kz a) (As K l kz a) 0)) (K.mul ν (K.mul ν ν)))
          (Q K ν h (Zs K l kz a) (As K l kz a) 0)))) := by
  have hw : ∀ r, O.nn (wt K kz r) := fun r => dot3_nn K O.toCone _
  have hZ : ∀ t, O.nn (Zs K l kz a t) := fun t => lsum_nn K O.toCone _ (fun r => O.nn_mul _ _ (hw r) (dot3_nn K O.toCone _)) l
  have hA : ∀ t, O.nn (As K l kz a t) := fun t => lsum_nn K O.toCone _ (fun r => O.nn_mul _ _ (O.nn_sq _) (dot3_nn K O.toCone _)) l
  have hc : O.nn (K.mul (castN K 135) (K.mul ι ι)) := O.nn_mul _ _ (RatModel.nn_cast K O.toCone 135) (O.nn_sq ι)
  have two : O.nn (K.add K.one K.one) := O.nn_add _ _ (RatModel.nn_one' K O.toCone) (RatModel.nn_one' K O.toCone)
  generalize hcd : K.mul (castN K 135) (K.mul ι ι) = c at hc small ⊢
  have nQ : ∀ s, O.nn (Q K ν h (Zs K l kz a) (As K l kz a) s) := fun s =>
    O.nn_add _ _ (O.nn_mul _ _ hν (hZ s)) (O.nn_mul _ _ (O.nn_mul _ _ hh (O.nn_sq ν)) (hA s))
  -- the projected step in the form of EnstDiss
  have pstep : ∀ s, Le K O.toCone (Q K ν h (Zs K l kz a) (As K l kz a) (s + 1))
      (K.add (K.mul ν (Zs K l kz a s)) (K.mul (K.mul h c) (K.mul (As K l kz a s) (Zs K l kz a s)))) := by
    intro s; rw [← hcd]
    exact EventH2.proj_step K O inv mul_inv h10 l kz hd h1 M hM ι h ν hh hν a N hN hs s
  -- Σ|N_s|² ≤ c·A_s·Z_s
  have hb : ∀ s, Le K O.toCone (lsum K (fun r => dot3 K (N s r) (N s r)) l) (K.mul c (K.mul (As K l kz a s) (Zs K l kz a s))) := by
    intro s
    have fu := force_uniform K O inv mul_inv h10 l kz hd h1 M hM ι (kv K kz) (a s) (a s)
    have hH : Le K O.toCone (lsum K (fun p => K.mul (K.mul (mu K kz p) (mu K kz p)) (dot3 K (a s p) (a s p))) l) (As K l kz a s) :=
      lsum_le K O.toCone _ _ (fun p => le_mul_right' K O.toCone (nrm4_le K O.toCone (kz p)) (dot3_nn K O.toCone _)) l
    have m1 := le_mul_right' K O.toCone hH (O.nn_mul _ _ (RatModel.nn_cast K O.toCone 135) (hZ s))
    have m2 := le_mul_nn K O.toCone (K.mul ι ι) _ _ (O.nn_sq ι) m1
    refine le_trans' K O.toCone _ _ _ (hN s) (le_trans' K O.toCone _ _ _ fu (le_trans' K O.toCone _ _ _ m2 ⟨K.zero, O.nn_zero, ?_⟩))
    rw [← hcd]; lib_ring
  -- Q_s ≤ Q_0, so ν·Z_s ≤ Q_0
  have small1 : Le K O.toCone (K.mul c (Q K ν h (Zs K l kz a) (As K l kz a) 0)) (K.mul ν (K.mul ν ν)) :=
    le_trans' K O.toCone _ _ _ ⟨K.mul c (Q K ν h (Zs K l kz a) (As K l kz a) 0), O.nn_mul _ _ hc (nQ 0), by lib_ring⟩ small
  have hq : ∀ s, Le K O.toCone (Q K ν h (Zs K l kz a) (As K l kz a) s) (Q K ν h (Zs K l kz a) (As K l kz a) 0) :=
    q_le K O ν h c (Zs K l kz a) (As K l kz a) hν hν0 hh hc hZ hA pstep small1
  have hz : ∀ s, Le K O.toCone (K.mul ν (Zs K l kz a s)) (Q K ν h (Zs K l kz a) (As K l kz a) 0) := fun s =>
    le_trans' K O.toCone _ _ _ ⟨K.mul (K.mul h (K.mul ν ν)) (As K l kz a s), O.nn_mul _ _ (O.nn_mul _ _ hh (O.nn_sq ν)) (hA s), rfl⟩ (hq s)
  generalize Q K ν h (Zs K l kz a) (As K l kz a) 0 = Q0 at hz hq small ⊢
  -- one step: ν·D_s ≤ 2h²(cQ_0 + ν³)·A_s
  have step_nu : ∀ s, Le K O.toCone
      (K.mul ν (lsum K (fun r => dot3 K (EnstDiff.sub3 K (a (s + 1) r) (a s r)) (EnstDiff.sub3 K (a (s + 1) r) (a s r))) l))
      (K.mul (K.mul (K.mul (K.add K.one K.one) (K.mul h h)) (K.add (K.mul c Q0) (K.mul ν (K.mul ν ν)))) (As K l kz a s)) := by
    intro s
    have tl := TimeLip.time_lip K O.toCone l h ν hh hν (wt K kz) hw (a (s + 1)) (a s) (N s) (hs s)
    have m := le_mul_nn K O.toCone ν _ _ hν tl
    have k1 := le_mul_nn K O.toCone (K.mul ν (K.mul (K.add K.one K.one) (K.mul h h))) _ _
      (O.nn_mul _ _ hν (O.nn_mul _ _ two (O.nn_sq h))) (hb s)
    have k2 := le_mul_nn K O.toCone (K.mul (K.mul (K.add K.one K.one) (K.mul h h)) (K.mul c (As K l kz a s))) _ _
      (O.nn_mul _ _ (O.nn_mul _ _ two (O.nn_sq h)) (O.nn_mul _ _ hc (hA s))) (hz s)
    refine le_trans' K O.toCone _ _ _ m (le_trans' K O.toCone _ _ _ ⟨K.zero, O.nn_zero, ?_⟩
      (le_trans' K O.toCone _ _ _ (le_add' K O.toCone _ _ _ _ k1 (le_refl' K O.toCone
        (K.mul (K.mul ν (K.mul (K.add K.one K.one) (K.mul (K.mul h h) (K.mul ν ν)))) (As K l kz a s)))) ?_))
    · show K.add (K.mul ν (K.add (K.mul (K.mul (K.add K.one K.one) (K.mul h h)) (lsum K (fun r => dot3 K (N s r) (N s r)) l))
          (K.mul (K.mul (K.add K.one K.one) (K.mul (K.mul h h) (K.mul ν ν)))
            (lsum K (fun r => K.mul (K.mul (wt K kz r) (wt K kz r)) (dot3 K (a s r) (a s r))) l)))) K.zero
        = K.add (K.mul (K.mul ν (K.mul (K.add K.one K.one) (K.mul h h))) (lsum K (fun r => dot3 K (N s r) (N s r)) l))
          (K.mul (K.mul ν (K.mul (K.add K.one K.one) (K.mul (K.mul h h) (K.mul ν ν)))) (As K l kz a s))
      show _ = K.add _ (K.mul _ (lsum K (fun r => K.mul (K.mul (wt K kz r) (wt K kz r)) (dot3 K (a s r) (a s r))) l))
      lib_ring
    · refine le_trans' K O.toCone _ _ _ (le_add' K O.toCone _ _ _ _ ⟨K.zero, O.nn_zero, ?_⟩ (le_refl' K O.toCone
        (K.mul (K.mul ν (K.mul (K.add K.one K.one) (K.mul (K.mul h h) (K.mul ν ν)))) (As K l kz a s))))
        (le_trans' K O.toCone _ _ _ (le_add' K O.toCone _ _ _ _ k2 (le_refl' K O.toCone _)) ⟨K.zero, O.nn_zero, ?_⟩)
      · show K.add (K.mul (K.mul ν (K.mul (K.add K.one K.one) (K.mul h h))) (K.mul c (K.mul (As K l kz a s) (Zs K l kz a s)))) K.zero
          = K.mul (K.mul (K.mul (K.add K.one K.one) (K.mul h h)) (K.mul c (As K l kz a s))) (K.mul ν (Zs K l kz a s))
        lib_ring
      · lib_ring
  -- dissipation from time t: hν²Σ_{j<n} A_{t+j} ≤ 2Q_t ≤ 2Q_0
  have dis := EnstDiss.enst_diss K O ν h c (fun j => Zs K l kz a (t + j)) (fun j => As K l kz a (t + j)) hν hν0 hh hc
    (fun j => hZ _) (fun j => hA _) (fun j => pstep (t + j))
    (le_trans' K O.toCone _ _ _ (le_mul_nn K O.toCone (K.add c c) _ _ (O.nn_add _ _ hc hc) (hq t)) small) n
  have nQt : O.nn (Q K ν h (fun j => Zs K l kz a (t + j)) (fun j => As K l kz a (t + j)) n) :=
    O.nn_add _ _ (O.nn_mul _ _ hν (hZ _)) (O.nn_mul _ _ (O.nn_mul _ _ hh (O.nn_sq ν)) (hA _))
  have dis2 : Le K O.toCone (K.mul (K.mul h (K.mul ν ν)) (sumN K (fun j => As K l kz a (t + j)) n)) (K.mul (K.add K.one K.one) Q0) :=
    le_trans' K O.toCone _ _ _ ⟨K.mul (K.add K.one K.one) (Q K ν h (fun j => Zs K l kz a (t + j)) (fun j => As K l kz a (t + j)) n),
      O.nn_mul _ _ two nQt, by lib_ring⟩ (le_trans' K O.toCone _ _ _ dis (le_mul_nn K O.toCone _ _ _ two (hq t)))
  -- summed steps
  have ss := Dyadic.sumN_le K O _ _ (fun j => step_nu (t + j)) n
  rw [NSChain.sumN_mul_left K _ _ n, NSChain.sumN_mul_left K _ _ n] at ss
  have ln := TimeLipN.lip_n K O.toCone l (fun j => a (t + j)) n
  have hDn : O.nn (sumN K (fun j => lsum K (fun r => dot3 K (EnstDiff.sub3 K (a (t + j + 1) r) (a (t + j) r))
      (EnstDiff.sub3 K (a (t + j + 1) r) (a (t + j) r))) l) n) :=
    NSChain.sumN_nn K O.toCone _ (fun j => lsum_nn K O.toCone _ (fun r => dot3_nn K O.toCone _) l) n
  generalize sumN K (fun j => lsum K (fun r => dot3 K (EnstDiff.sub3 K (a (t + j + 1) r) (a (t + j) r))
      (EnstDiff.sub3 K (a (t + j + 1) r) (a (t + j) r))) l) n = D at ss ln hDn
  generalize sumN K (fun j => As K l kz a (t + j)) n = SA at ss dis2
  -- ν³·D ≤ 4h(cQ_0 + ν³)Q_0
  have f1 := le_mul_nn K O.toCone (K.mul ν ν) _ _ (O.nn_sq ν) ss
  have f2 := le_mul_nn K O.toCone (K.mul (K.mul (K.add K.one K.one) h) (K.add (K.mul c Q0) (K.mul ν (K.mul ν ν)))) _ _
    (O.nn_mul _ _ (O.nn_mul _ _ two hh) (O.nn_add _ _ (O.nn_mul _ _ hc (TruncRate.nn_of_le K O _ _ (O.nn_mul _ _ hν (hZ 0)) (hz 0)))
      (O.nn_mul _ _ hν (O.nn_sq ν)))) dis2
  have fD : Le K O.toCone (K.mul (K.mul ν (K.mul ν ν)) D)
      (K.mul (K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) h) (K.mul (K.add (K.mul c Q0) (K.mul ν (K.mul ν ν))) Q0)) := by
    refine le_trans' K O.toCone _ _ _ ⟨K.zero, O.nn_zero, ?_⟩ (le_trans' K O.toCone _ _ _ f1
      (le_trans' K O.toCone _ _ _ ⟨K.zero, O.nn_zero, ?_⟩ (le_trans' K O.toCone _ _ _ f2 ⟨K.zero, O.nn_zero, ?_⟩)))
    all_goals lib_ring
  have g := le_mul_nn K O.toCone (castN K n) _ _ (RatModel.nn_cast K O.toCone n) fD
  have l3 := le_mul_nn K O.toCone (K.mul ν (K.mul ν ν)) _ _ (O.nn_mul _ _ hν (O.nn_sq ν)) ln
  refine le_trans' K O.toCone _ _ _ l3 (le_trans' K O.toCone _ _ _ ⟨K.zero, O.nn_zero, ?_⟩ g)
  show K.add (K.mul (K.mul ν (K.mul ν ν)) (K.mul (castN K n) D)) K.zero = K.mul (castN K n) (K.mul (K.mul ν (K.mul ν ν)) D)
  lib_ring

end Gen

end HolderSmall

#print axioms HolderSmall.holder_small

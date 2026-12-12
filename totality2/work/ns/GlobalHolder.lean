/-
  ns/GlobalHolder.lean — T37 cycle 1361 (goal G805c — done): Hölder-1/2 equicontinuity for all time for data with
  small energy × enstrophy, over an ordered field. Hypotheses: cfl_global's (projected, energy-neutral force, CFL),
  h, ν ≠ 0, hν·c_M ≤ 1, the local window w = n + 1 (2c₂Zb ≤ ν², Q_0 + w·h·c₁Zb² ≤ νZb) and the good-time condition
  4c·W ≤ ν²·w·hν (c = 135ι², W = E_0 + hνZ_0). With L = 4hν(cZb + ν²)Zb, S₀ = 4h(ν³ + ν³)(νZb), G = νL + S₀:
    tri_sq        |x − z|² ≤ 2|x − y|² + 2|y − z|²  (summed over modes)
    cancel_add    T + a = T + b ⇒ a = b              (hand proof; Nat.add_left_cancel carries propext)
    global_holder ν³·Σ_r |a_{T+k,r} − a_{T,r}|² ≤ k·(2G) for all T, k,
  i.e. |a(T + τ) − a(T)|² ≤ 2Gτ/(hν³) with a constant independent of the truncation and of T: LocalHolder before the
  end of the window, HolderSmall after the good time t + 1 ≤ w, the triangle inequality across it.

  Lean 4 core plus ns/LocalHolder, ns/HolderSmall, ns/EventH2 (good_time).
-/
import ns.LocalHolder
import ns.HolderSmall
import ns.EventH2

namespace GlobalHolder
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge FourierGalerkin GalerkinForce ForceBound ForceSob
  ModeCount CubeCount ForceUniform NormCompare EnstStep EnstGlobal EnstGalerkin ForceTwoScale EnstLocal
  EnstLocalGalerkin LatticeSum CFLStep CFLGlobal

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}
variable (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one) (h10 : K.one ≠ K.zero)

theorem tri3 (x y z : V3 R) : Le K O.toCone (dot3 K (EnstDiff.sub3 K x z) (EnstDiff.sub3 K x z))
    (K.add (K.mul (K.add K.one K.one) (dot3 K (EnstDiff.sub3 K x y) (EnstDiff.sub3 K x y)))
      (K.mul (K.add K.one K.one) (dot3 K (EnstDiff.sub3 K y z) (EnstDiff.sub3 K y z)))) := by
  refine ⟨dot3 K (EnstDiff.sub3 K (EnstDiff.sub3 K x y) (EnstDiff.sub3 K y z)) (EnstDiff.sub3 K (EnstDiff.sub3 K x y) (EnstDiff.sub3 K y z)),
    dot3_nn K O.toCone _, ?_⟩
  show K.add (K.add (K.add (K.mul (K.add x.x (K.neg z.x)) (K.add x.x (K.neg z.x))) (K.mul (K.add x.y (K.neg z.y)) (K.add x.y (K.neg z.y)))) (K.mul (K.add x.z (K.neg z.z)) (K.add x.z (K.neg z.z)))) (K.add (K.add (K.mul (K.add (K.add x.x (K.neg y.x)) (K.neg (K.add y.x (K.neg z.x)))) (K.add (K.add x.x (K.neg y.x)) (K.neg (K.add y.x (K.neg z.x))))) (K.mul (K.add (K.add x.y (K.neg y.y)) (K.neg (K.add y.y (K.neg z.y)))) (K.add (K.add x.y (K.neg y.y)) (K.neg (K.add y.y (K.neg z.y)))))) (K.mul (K.add (K.add x.z (K.neg y.z)) (K.neg (K.add y.z (K.neg z.z)))) (K.add (K.add x.z (K.neg y.z)) (K.neg (K.add y.z (K.neg z.z)))))) = K.add (K.mul (K.add K.one K.one) (K.add (K.add (K.mul (K.add x.x (K.neg y.x)) (K.add x.x (K.neg y.x))) (K.mul (K.add x.y (K.neg y.y)) (K.add x.y (K.neg y.y)))) (K.mul (K.add x.z (K.neg y.z)) (K.add x.z (K.neg y.z))))) (K.mul (K.add K.one K.one) (K.add (K.add (K.mul (K.add y.x (K.neg z.x)) (K.add y.x (K.neg z.x))) (K.mul (K.add y.y (K.neg z.y)) (K.add y.y (K.neg z.y)))) (K.mul (K.add y.z (K.neg z.z)) (K.add y.z (K.neg z.z)))))
  lib_ring

theorem tri_sq (l : List I) (x y z : I → V3 R) :
    Le K O.toCone (lsum K (fun r => dot3 K (EnstDiff.sub3 K (x r) (z r)) (EnstDiff.sub3 K (x r) (z r))) l)
      (K.add (K.mul (K.add K.one K.one) (lsum K (fun r => dot3 K (EnstDiff.sub3 K (x r) (y r)) (EnstDiff.sub3 K (x r) (y r))) l))
        (K.mul (K.add K.one K.one) (lsum K (fun r => dot3 K (EnstDiff.sub3 K (y r) (z r)) (EnstDiff.sub3 K (y r) (z r))) l))) := by
  have t := lsum_le K O.toCone _ _ (fun r => tri3 K O (x r) (y r) (z r)) l
  rw [lsum_add, lsum_mul_left, lsum_mul_left] at t
  exact t

theorem cancel_add : ∀ T a b : Nat, T + a = T + b → a = b
  | 0, a, b, h => by rw [Nat.zero_add, Nat.zero_add] at h; exact h
  | T + 1, a, b, h => by
    rw [Nat.succ_add, Nat.succ_add] at h
    exact cancel_add T a b (Nat.succ.inj h)

include mul_inv h10 in
theorem global_holder (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (M : Nat) (hM : ∀ p, p ∈ l → nrm (kz p) ≤ M + 1) (Rc t0 : Nat) (hRM : Rc ≤ M)
    (ι h ν Es Zb : R) (hh : O.nn h) (hν : O.nn ν) (hh0 : h ≠ K.zero) (hν0 : ν ≠ K.zero) (hEs : O.nn Es) (hZb : O.nn Zb)
    (hstepM : Le K O.toCone (K.mul (K.mul h ν) (cM K M)) K.one)
    (a N : Nat → I → V3 R)
    (hs : ∀ t r, Step K h ν (wt K kz r) (a (t + 1) r) (a t r) (N t r))
    (hneut : ∀ t, lsum K (fun r => dot3 K (N t r) (a t r)) l = K.zero)
    (hP : ∀ t, Le K O.toCone (lsum K (fun r => dot3 K (N t r) (N t r)) l)
      (lsum K (fun r => dot3 K (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (a t) (a t) r)
        (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (a t) (a t) r)) l))
    (hcfl : Le K O.toCone (beta K M ι h ν Es) (K.mul h ν))
    (h0 : Le K O.toCone (K.add (lsum K (fun r => dot3 K (a 0 r) (a 0 r)) l)
      (K.mul (beta K M ι h ν Es) (lsum K (fun r => K.mul (wt K kz r) (dot3 K (a 0 r) (a 0 r))) l))) Es)
    (choice2 : Le K O.toCone (K.mul (K.add (cc K ι (C2 K inv Rc t0)) (cc K ι (C2 K inv Rc t0))) Zb) (K.mul ν ν)) (n : Nat)
    (budget : Le K O.toCone (K.add (Q K ν h (Zs K l kz a) (As K l kz a) 0)
      (K.mul (castN K (n + 1)) (K.mul h (K.mul (cc K ι (C1 K inv Rc)) (K.mul Zb Zb))))) (K.mul ν Zb))
    (htime : Le K O.toCone
      (K.mul (K.add K.one K.one) (K.mul (K.add (K.mul (castN K 135) (K.mul ι ι)) (K.mul (castN K 135) (K.mul ι ι)))
        (K.add (lsum K (fun r => dot3 K (a 0 r) (a 0 r)) l)
          (K.mul (K.mul h ν) (lsum K (fun r => K.mul (wt K kz r) (dot3 K (a 0 r) (a 0 r))) l)))))
      (K.mul (K.mul ν ν) (K.mul (castN K (n + 1)) (K.mul h ν)))) (T k : Nat) :
    Le K O.toCone
      (K.mul (K.mul ν (K.mul ν ν)) (lsum K (fun r => dot3 K (EnstDiff.sub3 K (a (T + k) r) (a T r)) (EnstDiff.sub3 K (a (T + k) r) (a T r))) l))
      (K.mul (castN K k) (K.mul (K.add K.one K.one)
        (K.add (K.mul ν (K.mul (K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.mul h ν))
            (K.mul (K.add (K.mul (K.mul (castN K 135) (K.mul ι ι)) Zb) (K.mul ν ν)) Zb)))
          (K.mul (K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) h)
            (K.mul (K.add (K.mul ν (K.mul ν ν)) (K.mul ν (K.mul ν ν))) (K.mul ν Zb)))))) := by
  have hw : ∀ r, O.nn (wt K kz r) := fun r => dot3_nn K O.toCone _
  have hZ : ∀ t, O.nn (Zs K l kz a t) := fun t => lsum_nn K O.toCone _ (fun r => O.nn_mul _ _ (hw r) (dot3_nn K O.toCone _)) l
  have hA : ∀ t, O.nn (As K l kz a t) := fun t => lsum_nn K O.toCone _ (fun r => O.nn_mul _ _ (O.nn_sq _) (dot3_nn K O.toCone _)) l
  have two : O.nn (K.add K.one K.one) := O.nn_add _ _ (RatModel.nn_one' K O.toCone) (RatModel.nn_one' K O.toCone)
  have four : O.nn (K.add (K.add K.one K.one) (K.add K.one K.one)) := O.nn_add _ _ two two
  have hc : O.nn (K.mul (castN K 135) (K.mul ι ι)) := O.nn_mul _ _ (RatModel.nn_cast K O.toCone 135) (O.nn_sq ι)
  have hiv : O.nn (iv K inv (Rc + 1)) := iv_nn K O inv mul_inv h10 Rc
  have hc1 : O.nn (cc K ι (C1 K inv Rc)) := O.nn_mul _ _ (O.nn_mul _ _ two (O.nn_sq ι))
    (O.nn_add _ _ (O.nn_mul _ _ (RatModel.nn_cast K O.toCone _) (RatModel.nn_one' K O.toCone))
      (O.nn_mul _ _ (RatModel.nn_cast K O.toCone _) hiv))
  have hc2 : O.nn (cc K ι (C2 K inv Rc t0)) := O.nn_mul _ _ (O.nn_mul _ _ two (O.nn_sq ι))
    (O.nn_add _ _ (O.nn_mul _ _ (RatModel.nn_cast K O.toCone _) (O.nn_sq _))
      (O.nn_mul _ _ (RatModel.nn_cast K O.toCone _) hiv))
  have choice : Le K O.toCone (K.mul (cc K ι (C2 K inv Rc t0)) Zb) (K.mul ν ν) :=
    le_trans' K O.toCone _ _ _ ⟨K.mul (cc K ι (C2 K inv Rc t0)) Zb, O.nn_mul _ _ hc2 hZb, by lib_ring⟩ choice2
  have hD : O.nn (K.mul h (K.mul (cc K ι (C1 K inv Rc)) (K.mul Zb Zb))) := O.nn_mul _ _ hh (O.nn_mul _ _ hc1 (O.nn_sq Zb))
  have nν3 : O.nn (K.mul ν (K.mul ν ν)) := O.nn_mul _ _ hν (O.nn_sq ν)
  -- the good time τ = t + 1 ≤ n + 1 with 2c·Q_τ ≤ ν³
  have ⟨t, ht, hq⟩ := EventH2.good_time K O inv mul_inv h10 l kz hd h1 M hM ι h ν Es
    (K.add (K.mul (castN K 135) (K.mul ι ι)) (K.mul (castN K 135) (K.mul ι ι)))
    hh hν hh0 hν0 hEs (O.nn_add _ _ hc hc) hstepM a N hs hneut hP hcfl h0 n htime
  have hτw : t + 1 ≤ n + 1 := Nat.succ_le_of_lt ht
  -- Q_τ ≤ νZb (local bound on the window)
  have stp := LocalHolder.local_step K O inv mul_inv h10 l kz hd h1 M hM Rc t0 hRM ι h ν hh hν a N hP hs
  have qτ : Le K O.toCone (Q K ν h (Zs K l kz a) (As K l kz a) (t + 1)) (K.mul ν Zb) := by
    have lb := local_bound K O ν h _ _ Zb (Zs K l kz a) (As K l kz a) hν hν0 hh hc1 hc2 hZb hZ hA stp choice (n + 1) budget (t + 1) hτw
    have tn := ForceSob.le_mul_right' K O.toCone (RatModel.cast_mono K O.toCone (t + 1) (n + 1) hτw) hD
    exact le_trans' K O.toCone _ _ _ lb (le_trans' K O.toCone _ _ _ (le_add' K O.toCone _ _ _ _ (le_refl' K O.toCone _) tn) budget)
  have nQτ : O.nn (Q K ν h (Zs K l kz a) (As K l kz a) (t + 1)) :=
    O.nn_add _ _ (O.nn_mul _ _ hν (hZ _)) (O.nn_mul _ _ (O.nn_mul _ _ hh (O.nn_sq ν)) (hA _))
  have cqτ : Le K O.toCone (K.mul (K.mul (castN K 135) (K.mul ι ι)) (Q K ν h (Zs K l kz a) (As K l kz a) (t + 1))) (K.mul ν (K.mul ν ν)) :=
    le_trans' K O.toCone _ _ _ ⟨K.mul (K.mul (castN K 135) (K.mul ι ι)) (Q K ν h (Zs K l kz a) (As K l kz a) (t + 1)),
      O.nn_mul _ _ hc nQτ, by lib_ring⟩ hq
  -- the small-regime constant S ≤ S₀
  have hSS : Le K O.toCone
      (K.mul (K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) h)
        (K.mul (K.add (K.mul (K.mul (castN K 135) (K.mul ι ι)) (Q K ν h (Zs K l kz a) (As K l kz a) (t + 1))) (K.mul ν (K.mul ν ν)))
          (Q K ν h (Zs K l kz a) (As K l kz a) (t + 1))))
      (K.mul (K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) h)
        (K.mul (K.add (K.mul ν (K.mul ν ν)) (K.mul ν (K.mul ν ν))) (K.mul ν Zb))) :=
    le_mul_nn K O.toCone _ _ _ (O.nn_mul _ _ four hh)
      (TruncRate.mm K O _ _ _ _ (O.nn_add _ _ (O.nn_mul _ _ hc nQτ) nν3) (O.nn_mul _ _ hν hZb)
        (le_add' K O.toCone _ _ _ _ cqτ (le_refl' K O.toCone _)) qτ)
  generalize hLd : K.mul ν (K.mul (K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) (K.mul h ν))
      (K.mul (K.add (K.mul (K.mul (castN K 135) (K.mul ι ι)) Zb) (K.mul ν ν)) Zb)) = Lν
  generalize hS0d : K.mul (K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) h)
      (K.mul (K.add (K.mul ν (K.mul ν ν)) (K.mul ν (K.mul ν ν))) (K.mul ν Zb)) = S0 at hSS
  have nL : O.nn Lν := by
    rw [← hLd]
    exact O.nn_mul _ _ hν (O.nn_mul _ _ (O.nn_mul _ _ four (O.nn_mul _ _ hh hν)) (O.nn_mul _ _ (O.nn_add _ _ (O.nn_mul _ _ hc hZb) (O.nn_sq ν)) hZb))
  have nS0 : O.nn S0 := by
    rw [← hS0d]
    exact O.nn_mul _ _ (O.nn_mul _ _ four hh) (O.nn_mul _ _ (O.nn_add _ _ nν3 nν3) (O.nn_mul _ _ hν hZb))
  -- window bound and small-regime bound
  have hL : ∀ T k, T + k ≤ n + 1 → Le K O.toCone
      (K.mul (K.mul ν (K.mul ν ν)) (lsum K (fun r => dot3 K (EnstDiff.sub3 K (a (T + k) r) (a T r)) (EnstDiff.sub3 K (a (T + k) r) (a T r))) l))
      (K.mul (castN K k) Lν) := by
    intro T k htk
    have lh := LocalHolder.local_holder K O inv mul_inv h10 l kz hd h1 M hM Rc t0 hRM ι h ν Zb hh hν hν0 hZb a N hP hs choice2 (n + 1) budget T k htk
    have m := le_mul_nn K O.toCone ν _ _ hν lh
    rw [← hLd]
    exact le_trans' K O.toCone _ _ _ ⟨K.zero, O.nn_zero, by lib_ring⟩ (le_trans' K O.toCone _ _ _ m ⟨K.zero, O.nn_zero, by lib_ring⟩)
  have hS : ∀ s k, Le K O.toCone
      (K.mul (K.mul ν (K.mul ν ν)) (lsum K (fun r => dot3 K (EnstDiff.sub3 K (a (t + 1 + s + k) r) (a (t + 1 + s) r))
        (EnstDiff.sub3 K (a (t + 1 + s + k) r) (a (t + 1 + s) r))) l))
      (K.mul (castN K k) S0) := by
    intro s k
    have hb := HolderSmall.holder_small K O inv mul_inv h10 l kz hd h1 M hM ι h ν hh hν hν0
      (fun j => a (t + 1 + j)) (fun j => N (t + 1 + j)) (fun j => hP (t + 1 + j)) (fun j r => hs (t + 1 + j) r) hq s k
    have hb' : Le K O.toCone
        (K.mul (K.mul ν (K.mul ν ν)) (lsum K (fun r => dot3 K (EnstDiff.sub3 K (a (t + 1 + (s + k)) r) (a (t + 1 + s) r))
          (EnstDiff.sub3 K (a (t + 1 + (s + k)) r) (a (t + 1 + s) r))) l))
        (K.mul (castN K k) (K.mul (K.mul (K.add (K.add K.one K.one) (K.add K.one K.one)) h)
          (K.mul (K.add (K.mul (K.mul (castN K 135) (K.mul ι ι)) (Q K ν h (Zs K l kz a) (As K l kz a) (t + 1))) (K.mul ν (K.mul ν ν)))
            (Q K ν h (Zs K l kz a) (As K l kz a) (t + 1))))) := hb
    rw [← Nat.add_assoc] at hb'
    exact le_trans' K O.toCone _ _ _ hb' (le_mul_nn K O.toCone _ _ _ (RatModel.nn_cast K O.toCone k) hSS)
  have kG : ∀ X, Le K O.toCone X Lν → Le K O.toCone X (K.mul (K.add K.one K.one) (K.add Lν S0)) := fun X hX =>
    le_trans' K O.toCone _ _ _ hX ⟨K.add Lν (K.add S0 S0), O.nn_add _ _ nL (O.nn_add _ _ nS0 nS0), by lib_ring⟩
  have kG' : ∀ X, Le K O.toCone X S0 → Le K O.toCone X (K.mul (K.add K.one K.one) (K.add Lν S0)) := fun X hX =>
    le_trans' K O.toCone _ _ _ hX ⟨K.add (K.add Lν Lν) S0, O.nn_add _ _ (O.nn_add _ _ nL nL) nS0, by lib_ring⟩
  have nk := RatModel.nn_cast K O.toCone k
  cases Nat.lt_or_ge (n + 1) (T + k) with
  | inr hwin =>
    exact le_trans' K O.toCone _ _ _ (hL T k hwin) (le_mul_nn K O.toCone _ _ _ nk (kG Lν (le_refl' K O.toCone _)))
  | inl hout =>
    cases Nat.lt_or_ge T (t + 1) with
    | inr hge =>
      have ⟨s, hs'⟩ := DyadicModelZ.le_dest hge
      rw [← hs']
      exact le_trans' K O.toCone _ _ _ (hS s k) (le_mul_nn K O.toCone _ _ _ nk (kG' S0 (le_refl' K O.toCone _)))
    | inl hlt =>
      have ⟨k1, hk1⟩ := DyadicModelZ.le_dest (Nat.le_of_lt hlt)
      have ⟨k2, hk2⟩ := DyadicModelZ.le_dest (Nat.le_of_lt (Nat.lt_of_le_of_lt hτw hout))
      have e : k1 + k2 = k := by
        apply cancel_add T
        rw [← Nat.add_assoc, hk1, hk2]
      have tr := tri_sq K O l (a (T + k)) (a (t + 1)) (a T)
      have b1 := hS 0 k2
      have b1' : Le K O.toCone
          (K.mul (K.mul ν (K.mul ν ν)) (lsum K (fun r => dot3 K (EnstDiff.sub3 K (a (T + k) r) (a (t + 1) r))
            (EnstDiff.sub3 K (a (T + k) r) (a (t + 1) r))) l)) (K.mul (castN K k2) S0) := by
        rw [← hk2]; exact b1
      have b2 := hL T k1 (by rw [hk1]; exact hτw)
      rw [hk1] at b2
      have nk1 := RatModel.nn_cast K O.toCone k1
      have nk2 := RatModel.nn_cast K O.toCone k2
      have m := le_mul_nn K O.toCone (K.mul ν (K.mul ν ν)) _ _ nν3 tr
      have comb := le_add' K O.toCone _ _ _ _ (le_mul_nn K O.toCone (K.add K.one K.one) _ _ two b1')
        (le_mul_nn K O.toCone (K.add K.one K.one) _ _ two b2)
      have ce : castN K k = K.add (castN K k1) (castN K k2) := by rw [← e, RatModel.cast_add]
      rw [ce]
      refine le_trans' K O.toCone _ _ _ m (le_trans' K O.toCone _ _ _ ⟨K.zero, O.nn_zero, ?_⟩
        (le_trans' K O.toCone _ _ _ comb ⟨K.add (K.mul (K.add K.one K.one) (K.mul (castN K k1) S0))
          (K.mul (K.add K.one K.one) (K.mul (castN K k2) Lν)),
          O.nn_add _ _ (O.nn_mul _ _ two (O.nn_mul _ _ nk1 nS0)) (O.nn_mul _ _ two (O.nn_mul _ _ nk2 nL)), ?_⟩))
      · lib_ring
      · lib_ring

end Gen

end GlobalHolder

#print axioms GlobalHolder.tri3
#print axioms GlobalHolder.tri_sq
#print axioms GlobalHolder.cancel_add
#print axioms GlobalHolder.global_holder

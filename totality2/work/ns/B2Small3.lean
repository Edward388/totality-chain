/-
  ns/B2Small3.lean — T37 goal G795cnB2-S2 (the small-data reduction with the growth one step actually gives): one
  good approximate CN step with the residual absorbed by dissipation gives h nu E(b) <= h nu E(a) + h^4
  (ns/EnstStep3.step3), a growth h^3 / nu per step, not the h^4 of ns/B2Small.EnstGrow. This module redoes the
  reduction for that growth: over t <= T N steps the total is at most T h^2 / nu, small for N large.
    EnstGrow3 c      one good step from enstrophy at most c nu^2 has h nu E(b) <= h nu E(a) + h^4 (N large)
    time3            t h^3 <= h T for t <= T N, h = 1/N
    unscale          h nu x <= h nu y gives x <= y (h nu /= 0)
    margin           the arithmetic of the margin c nu^2 - S0 - t h^3 / nu
    small_of_grow3   EnstGrow3 c gives ns/B2Small.G795cnB2small c (c > 0), with bound c nu^2
  Lean 4 core plus ns/B2Small. Proofs by hand.
-/
import ns.B2Small

namespace B2Small3
open LibRat LibRing GalerkinQ FlatV GalerkinCN Open.NS

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

/-- One good approximate CN step from enstrophy at most c nu^2: h nu E(b) <= h nu E(a) + h^4. -/
def EnstGrow3 (c : Q) : Prop :=
  ∀ ν : Q, 0 < ν.num → ∃ N1 : Nat, ∀ (Nn R : Nat), N1 ≤ Nn → 0 < Nn → ∀ a b : K3 → V,
    GoodState R a → GoodState R b →
    CNStepE R ν (invQ (qI (Int.ofNat Nn))) (pow4 (invQ (qI (Int.ofNat Nn)))) a b →
    leQ (enstrophy R a) (mulQ c (mulQ ν ν)) →
    leQ (mulQ (mulQ (invQ (qI (Int.ofNat Nn))) ν) (enstrophy R b))
      (addQ (mulQ (mulQ (invQ (qI (Int.ofNat Nn))) ν) (enstrophy R a)) (pow4 (invQ (qI (Int.ofNat Nn)))))

/-- **t h^3 <= h T for t <= T N, h = 1/N.** -/
theorem time3 (T Nn t : Nat) (hN : 0 < Nn) (ht : t ≤ T * Nn) :
    ratPos.nn (A (M (invQ (qI (Int.ofNat Nn))) (qI (Int.ofNat T)))
      (N (M (castN ratR t) (M (M (invQ (qI (Int.ofNat Nn))) (invQ (qI (Int.ofNat Nn)))) (invQ (qI (Int.ofNat Nn))))))) := by
  have hle : t ≤ T * Nn * Nn := Nat.le_trans ht (Enst2DBound.le_mul_N (T * Nn) Nn hN)
  obtain ⟨s, hs⟩ := NegKernel.le_ex hle
  have hsum : M (M (qI (Int.ofNat T)) (qI (Int.ofNat Nn))) (qI (Int.ofNat Nn))
      = A (qI (Int.ofNat t)) (qI (Int.ofNat s)) := by
    show mulQ (mulQ (qI (Int.ofNat T)) (qI (Int.ofNat Nn))) (qI (Int.ofNat Nn))
      = addQ (qI (Int.ofNat t)) (qI (Int.ofNat s))
    rw [CrossBasis.qI_mul, CrossBasis.qI_mul, CrossBasis.qI_add]
    exact congrArg qI (congrArg Int.ofNat hs)
  have h1 := Enst2DBound.hq Nn hN
  have hs0 : ratPos.nn (qI (Int.ofNat s)) := nn_normQ (Nat.succ_le_succ (Nat.zero_le 0)) ⟨s, rfl⟩
  have hh := Enst2DUnif.nn_h Nn
  rw [Enst2DBound.castN_qI t]
  revert hsum h1 hs0 hh
  generalize invQ (qI (Int.ofNat Nn)) = h
  generalize qI (Int.ofNat Nn) = q
  generalize qI (Int.ofNat T) = qT
  generalize qI (Int.ofNat t) = qt
  generalize qI (Int.ofNat s) = qs
  intro hsum h1 hs0 hh
  have e : A (M h qT) (N (M qt (M (M h h) h)))
      = A (M (M (M h h) h) qs) (A (M (M (M h h) h) (A (M (M qT q) q) (N (A qt qs))))
          (M (M h qT) (A ratR.one (N (M (M q h) (M q h)))))) := by
    lib_ring
  rw [e, hsum, h1]
  exact PpLip.nn_eq (by lib_ring) (ratPos.nn_mul _ _ (ratPos.nn_mul _ _ (ratPos.nn_mul _ _ hh hh) hh) hs0)

/-- **h nu x <= h nu y gives x <= y.** -/
theorem unscale (c x y : Q) (hc : ratPos.nn c) (hc0 : c ≠ zeroQ) (h : ratPos.nn (A (M c y) (N (M c x)))) :
    ratPos.nn (A y (N x)) := by
  have s := ScaleBack.scale_back (M c y) c x hc hc0 h
  have e : M (M c y) (invQ c) = y := by
    have hi : M c (invQ c) = ratR.one := mul_invQ c hc0
    calc M (M c y) (invQ c) = M y (M c (invQ c)) := by lib_ring
      _ = y := by rw [hi]; lib_ring
  rw [e] at s
  exact s

/-- **The arithmetic of the margin.** -/
theorem margin (ν K X ct qT h : Q) (hνn : ratPos.nn ν) (hh : ratPos.nn h)
    (sm : ratPos.nn (A K (N (A X X)))) (p : ratPos.nn (A (M ν K) (N (A (M h qT) (M h qT)))))
    (tb : ratPos.nn (A (M h qT) (N (M ct (M (M h h) h))))) :
    ratPos.nn (A (M (M h ν) K) (N (A (M (M h ν) X) (M ct (M (M h h) (M h h)))))) := by
  have inner : ratPos.nn (A (A (M ν K) (N (M ν X))) (N (M ct (M (M h h) h)))) := by
    apply B2Small.half_nn
    have e : A (A (A (M ν K) (N (M ν X))) (N (M ct (M (M h h) h)))) (A (A (M ν K) (N (M ν X))) (N (M ct (M (M h h) h))))
        = A (A (M ν (A K (N (A X X)))) (A (M ν K) (N (A (M h qT) (M h qT)))))
          (A (A (M h qT) (N (M ct (M (M h h) h)))) (A (M h qT) (N (M ct (M (M h h) h))))) := by
      lib_ring
    rw [e]
    exact ratPos.nn_add _ _ (ratPos.nn_add _ _ (ratPos.nn_mul _ _ hνn sm) p) (ratPos.nn_add _ _ tb tb)
  have e2 : A (M (M h ν) K) (N (A (M (M h ν) X) (M ct (M (M h h) (M h h)))))
      = M h (A (A (M ν K) (N (M ν X))) (N (M ct (M (M h h) h)))) := by
    lib_ring
  rw [e2]
  exact ratPos.nn_mul _ _ hh inner

/-- **EnstGrow3 c gives the small-data bound G795cnB2small c, with bound c nu^2.** -/
theorem small_of_grow3 (c : Q) (hc : 0 < c.num) (hg : EnstGrow3 c) : B2Small.G795cnB2small c := by
  intro L ν T _ _ hν hsm
  have hνn := CNRunE.nn_of_pos ν hν
  have hcn := CNRunE.nn_of_pos c hc
  have hK : ratPos.nn (M c (M ν ν)) := ratPos.nn_mul _ _ hcn (ratPos.nn_mul _ _ hνn hνn)
  have hK0 : M c (M ν ν) ≠ zeroQ := Enst2DBound.mul_ne _ _ (Enst2DBound.nu_ne c hc)
    (Enst2DBound.mul_ne _ _ (Enst2DBound.nu_ne ν hν) (Enst2DBound.nu_ne ν hν))
  have hνK : ratPos.nn (M ν (M c (M ν ν))) := ratPos.nn_mul _ _ hνn hK
  have hνK0 : M ν (M c (M ν ν)) ≠ zeroQ := Enst2DBound.mul_ne _ _ (Enst2DBound.nu_ne ν hν) hK0
  obtain ⟨N1, hN1⟩ := hg ν hν
  obtain ⟨N2, hN2⟩ := B2Small.pick_N (M ν (M c (M ν ν))) hνK hνK0 T
  refine ⟨M c (M ν ν), N1 + N2, fun Nn R hle hN a hrun t ht => ?_⟩
  have h1 : N1 ≤ Nn := Nat.le_trans (Nat.le_add_right N1 N2) hle
  have h2 : N2 ≤ Nn := Nat.le_trans (Nat.le_add_left N2 N1) hle
  have p := hN2 Nn h2 hN
  have sm : ratPos.nn (A (M c (M ν ν)) (N (A (B2Small.S0 L) (B2Small.S0 L)))) := QLe.nn_sub_of_le hsm
  have hh := Enst2DUnif.nn_h Nn
  have hv : ratPos.nn (M (invQ (qI (Int.ofNat Nn))) ν) := ratPos.nn_mul _ _ hh hνn
  have hv0 : M (invQ (qI (Int.ofNat Nn))) ν ≠ zeroQ :=
    Enst2DBound.mul_ne _ _ (Enst2DBound.h_ne Nn hN) (Enst2DBound.nu_ne ν hν)
  have h0 : ratPos.nn (A (B2Small.S0 L) (N (enstrophy R (a 0)))) := by
    unfold enstrophy
    rw [FlatV.qsum_lsum (fun k => mulQ (k2 k) (vnorm2 (a 0 k))) (box R), hrun.1.1]
    have e := Enst2DUnif.e0_trunc R L
    have b := E0Bound.e0_bound R L
    rw [← e] at b
    exact b
  have h0' : ratPos.nn (A (M (M (invQ (qI (Int.ofNat Nn))) ν) (B2Small.S0 L))
      (N (M (M (invQ (qI (Int.ofNat Nn))) ν) (enstrophy R (a 0))))) := by
    revert h0
    generalize B2Small.S0 L = X
    generalize enstrophy R (a 0) = E0
    generalize M (invQ (qI (Int.ofNat Nn))) ν = hvq at hv
    intro h0
    exact PpLip.nn_eq (by lib_ring) (ratPos.nn_mul _ _ hv h0)
  have hKt : ∀ t, t ≤ T * Nn → ratPos.nn (A (M (M (invQ (qI (Int.ofNat Nn))) ν) (M c (M ν ν)))
      (N (A (M (M (invQ (qI (Int.ofNat Nn))) ν) (B2Small.S0 L)) (M (castN ratR t) (pow4 (invQ (qI (Int.ofNat Nn)))))))) :=
    fun t ht => by
      have tb := time3 T Nn t hN ht
      rw [Enst2DBound.pow4_eq]
      exact margin ν (M c (M ν ν)) (B2Small.S0 L) (castN ratR t) (qI (Int.ofNat T)) (invQ (qI (Int.ofNat Nn)))
        hνn hh sm p tb
  have hs : ∀ t, ratPos.nn (A (M (M (invQ (qI (Int.ofNat Nn))) ν) (M c (M ν ν)))
        (N (M (M (invQ (qI (Int.ofNat Nn))) ν) (enstrophy R (a t))))) →
      ratPos.nn (A (A (M (M (invQ (qI (Int.ofNat Nn))) ν) (enstrophy R (a t))) (pow4 (invQ (qI (Int.ofNat Nn)))))
        (N (M (M (invQ (qI (Int.ofNat Nn))) ν) (enstrophy R (a (t + 1)))))) :=
    fun t kt => QLe.nn_sub_of_le (hN1 Nn R h1 hN (a t) (a (t + 1)) (hrun.2 t) (hrun.2 (t + 1)) (hrun.1.2 t)
      (QLe.le_of_nn_sub (unscale _ _ _ hv hv0 kt)))
  have inv : ratPos.nn (A (A (M (M (invQ (qI (Int.ofNat Nn))) ν) (B2Small.S0 L))
        (M (castN ratR t) (pow4 (invQ (qI (Int.ofNat Nn))))))
      (N (M (M (invQ (qI (Int.ofNat Nn))) ν) (enstrophy R (a t))))) :=
    B2Small.cond_iter (fun t => M (M (invQ (qI (Int.ofNat Nn))) ν) (enstrophy R (a t)))
      (M (M (invQ (qI (Int.ofNat Nn))) ν) (B2Small.S0 L)) (pow4 (invQ (qI (Int.ofNat Nn))))
      (M (M (invQ (qI (Int.ofNat Nn))) ν) (M c (M ν ν))) (T * Nn) h0' hKt hs t ht
  have kt := hKt t ht
  have fin : ratPos.nn (A (M (M (invQ (qI (Int.ofNat Nn))) ν) (M c (M ν ν)))
      (N (M (M (invQ (qI (Int.ofNat Nn))) ν) (enstrophy R (a t))))) := by
    revert inv kt
    generalize M (M (invQ (qI (Int.ofNat Nn))) ν) (enstrophy R (a t)) = Et
    generalize M (M (invQ (qI (Int.ofNat Nn))) ν) (B2Small.S0 L) = X
    generalize M (castN ratR t) (pow4 (invQ (qI (Int.ofNat Nn)))) = W
    generalize M (M (invQ (qI (Int.ofNat Nn))) ν) (M c (M ν ν)) = K
    intro inv kt
    exact PpLip.nn_eq (by lib_ring) (ratPos.nn_add _ _ kt inv)
  exact QLe.le_of_nn_sub (unscale _ _ _ hv hv0 fin)

end B2Small3

#print axioms B2Small3.EnstGrow3
#print axioms B2Small3.time3
#print axioms B2Small3.unscale
#print axioms B2Small3.margin
#print axioms B2Small3.small_of_grow3

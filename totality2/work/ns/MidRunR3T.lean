/-
  ns/MidRunR3T.lean — T37 goal G795cnR3-S3 (the small-data existence cell up to time T): the cell
  ns/MidRunR3.MidRunExists asks for good approximate runs whose midpoints stay small for all times, but
  G795cnR3small only looks at times t <= T N. This module states the cell up to time T (MidRunExistsT: the midpoints
  of steps t < T N are small; the run is still a good approximate run for all t), shows it is implied by the old cell
  (texists_of), and proves G795cnR3small from it and StretchHalf (r3small_ofT), with the induction
  B2Small.cond_iter restricted to the steps used (cond_iterT). The midpoint run of ns/MidRun is bounded only up to a
  fixed time (ns/MidRunW.run_small_w), which is why this form is the one to close.
    cond_iterT      the induction of B2Small.cond_iter with the step hypothesis for t < Tm only
    MidSmallRunT    a good approximate run whose midpoints of steps t < T N have enstrophy at most c' nu^2
    MidRunExistsT   the open existence cell up to time T
    texists_of      MidRunExists c c' gives MidRunExistsT c c'
    r3small_ofT     StretchHalf c' and MidRunExistsT c c' give G795cnR3small c
  Lean 4 core plus ns/MidRunR3. Proofs by hand.
-/
import ns.MidRunR3

namespace MidRunR3T
open LibRat LibRing GalerkinQ FlatV GalerkinCN Open.NS B2Small3 MidRunR3

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

/-- **The induction of cond_iter with the step hypothesis only for t < Tm.** -/
theorem cond_iterT (E : Nat → Q) (X g K : Q) (Tm : Nat) (h0 : ratPos.nn (A X (N (E 0))))
    (hK : ∀ t, t ≤ Tm → ratPos.nn (A K (N (A X (M (castN ratR t) g)))))
    (hs : ∀ t, t < Tm → ratPos.nn (A K (N (E t))) → ratPos.nn (A (A (E t) g) (N (E (t + 1))))) :
    ∀ t, t ≤ Tm → ratPos.nn (A (A X (M (castN ratR t) g)) (N (E t)))
  | 0, _ => PpLip.nn_eq (show A (A X (M (castN ratR 0) g)) (N (E 0)) = A X (N (E 0)) by
      show A (A X (M ratR.zero g)) (N (E 0)) = A X (N (E 0))
      lib_ring) h0
  | t + 1, ht => by
    have ih := cond_iterT E X g K Tm h0 hK hs t (Nat.le_of_succ_le ht)
    have k := hK t (Nat.le_of_succ_le ht)
    have kt : ratPos.nn (A K (N (E t))) := PpLip.nn_eq (by lib_ring) (ratPos.nn_add _ _ k ih)
    have st := hs t ht kt
    refine PpLip.nn_eq ?_ (ratPos.nn_add _ _ ih st)
    show A (A X (M (A ratR.one (castN ratR t)) g)) (N (E (t + 1)))
      = A (A (A X (M (castN ratR t) g)) (N (E t))) (A (A (E t) g) (N (E (t + 1))))
    lib_ring

/-- A good approximate run whose midpoints of the steps t < T N have enstrophy at most c' nu^2. -/
def MidSmallRunT (c' : Q) (T R Nn : Nat) (ν : Q) (L : List (K3 × V)) (a : Nat → K3 → V) : Prop :=
  CNRunG R Nn ν L a ∧ ∀ t, t < T * Nn → leQ (enstrophy R (mid (a t) (a (t + 1)))) (mulQ c' (mulQ ν ν))

/-- The open existence cell up to time T: for small data, runs with small midpoints up to time T exist for all
N >= N0 and every R. -/
def MidRunExistsT (c c' : Q) : Prop :=
  ∀ (L : List (K3 × V)) (ν : Q) (T : Nat), RealField L → DivFree L → 0 < ν.num →
    leQ (addQ (B2Small.S0 L) (B2Small.S0 L)) (mulQ c (mulQ ν ν)) →
    ∃ N0 : Nat, ∀ (Nn R : Nat), N0 ≤ Nn → 0 < Nn → ∃ a : Nat → K3 → V, MidSmallRunT c' T R Nn ν L a

/-- **The old cell gives the cell up to time T.** -/
theorem texists_of (c c' : Q) (h : MidRunExists c c') : MidRunExistsT c c' := fun L ν _ hR hD hν hsm => by
  obtain ⟨N0, hN0⟩ := h L ν hR hD hν hsm
  exact ⟨N0, fun Nn R hle hN => by
    obtain ⟨a, hrun, hmid⟩ := hN0 Nn R hle hN
    exact ⟨a, hrun, fun t _ => hmid t⟩⟩

/-- **StretchHalf c' and MidRunExistsT c c' give G795cnR3small c.** -/
theorem r3small_ofT (c c' : Q) (hc : 0 < c.num) (hs : EnstStep3.StretchHalf c') (he : MidRunExistsT c c') :
    G795cnR3small c := by
  intro L ν T hR hD hν hsm
  have hνn := CNRunE.nn_of_pos ν hν
  have hcn := CNRunE.nn_of_pos c hc
  have hK : ratPos.nn (M c (M ν ν)) := ratPos.nn_mul _ _ hcn (ratPos.nn_mul _ _ hνn hνn)
  have hK0 : M c (M ν ν) ≠ zeroQ := Enst2DBound.mul_ne _ _ (Enst2DBound.nu_ne c hc)
    (Enst2DBound.mul_ne _ _ (Enst2DBound.nu_ne ν hν) (Enst2DBound.nu_ne ν hν))
  have hνK : ratPos.nn (M ν (M c (M ν ν))) := ratPos.nn_mul _ _ hνn hK
  have hνK0 : M ν (M c (M ν ν)) ≠ zeroQ := Enst2DBound.mul_ne _ _ (Enst2DBound.nu_ne ν hν) hK0
  obtain ⟨N1, hN1⟩ := he L ν T hR hD hν hsm
  obtain ⟨N2, hN2⟩ := B2Small.pick_N (M ν (M c (M ν ν))) hνK hνK0 T
  refine ⟨M c (M ν ν), N1 + N2, fun Nn R hle hN => ?_⟩
  have h1 : N1 ≤ Nn := Nat.le_trans (Nat.le_add_right N1 N2) hle
  have h2 : N2 ≤ Nn := Nat.le_trans (Nat.le_add_left N2 N1) hle
  obtain ⟨a, hrun, hmid⟩ := hN1 Nn R h1 hN
  refine ⟨a, hrun, fun t ht => ?_⟩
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
  have hs' : ∀ t, t < T * Nn → ratPos.nn (A (M (M (invQ (qI (Int.ofNat Nn))) ν) (M c (M ν ν)))
        (N (M (M (invQ (qI (Int.ofNat Nn))) ν) (enstrophy R (a t))))) →
      ratPos.nn (A (A (M (M (invQ (qI (Int.ofNat Nn))) ν) (enstrophy R (a t))) (pow4 (invQ (qI (Int.ofNat Nn)))))
        (N (M (M (invQ (qI (Int.ofNat Nn))) ν) (enstrophy R (a (t + 1)))))) :=
    fun t htl _ => QLe.nn_sub_of_le (MidRunR3.grow_mid c' hs ν hν Nn R (a t) (a (t + 1)) (hrun.2 t) (hrun.2 (t + 1))
      (hrun.1.2 t) (hmid t htl))
  have inv : ratPos.nn (A (A (M (M (invQ (qI (Int.ofNat Nn))) ν) (B2Small.S0 L))
        (M (castN ratR t) (pow4 (invQ (qI (Int.ofNat Nn))))))
      (N (M (M (invQ (qI (Int.ofNat Nn))) ν) (enstrophy R (a t))))) :=
    cond_iterT (fun t => M (M (invQ (qI (Int.ofNat Nn))) ν) (enstrophy R (a t)))
      (M (M (invQ (qI (Int.ofNat Nn))) ν) (B2Small.S0 L)) (pow4 (invQ (qI (Int.ofNat Nn))))
      (M (M (invQ (qI (Int.ofNat Nn))) ν) (M c (M ν ν))) (T * Nn) h0' hKt hs' t ht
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

end MidRunR3T

#print axioms MidRunR3T.cond_iterT
#print axioms MidRunR3T.MidSmallRunT
#print axioms MidRunR3T.MidRunExistsT
#print axioms MidRunR3T.texists_of
#print axioms MidRunR3T.r3small_ofT

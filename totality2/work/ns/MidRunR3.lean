/-
  ns/MidRunR3.lean — T37 goal G795cnR3-S (small data, existence form): the statement G795cnR3 (stmt/NSCNR3) asks for
  one bounded good run per truncation, so the far-branch exclusion MidSmall (ns/Grow3Of) is not needed. If a good
  run keeps every midpoint at enstrophy at most c' nu^2 and StretchHalf c' holds (ns/EnstStep3, proved for
  540 c' <= 1 in ns/TriadSqP), every step grows h nu E by at most h^4 (ns/EnstStep3.step3 at the midpoint, with no
  condition on the start state), and the iteration of ns/B2Small3 gives the uniform bound c nu^2 up to time T
  for data with 2 S0 <= c nu^2.
    MidSmallRun     a good run whose midpoints have enstrophy at most c' nu^2
    grow_mid        one step: h nu E(b) <= h nu E(a) + h^4
    MidRunExists    the open existence cell: for small data such runs exist for all N >= N0 and every R
    G795cnR3small   G795cnR3 for data with 2 S0 <= c nu^2
    r3small_of      StretchHalf c' and MidRunExists c c' give G795cnR3small c
  Lean 4 core plus ns/B2Small3, ns/Grow3Of, stmt/NSCNR3. Proofs by hand.
-/
import ns.B2Small3
import ns.Grow3Of
import stmt.NSCNR3

namespace MidRunR3
open LibRat LibRing GalerkinQ FlatV GalerkinCN Open.NS B2Small3

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

/-- A good approximate run whose midpoints have enstrophy at most c' nu^2. -/
def MidSmallRun (c' : Q) (R Nn : Nat) (ν : Q) (L : List (K3 × V)) (a : Nat → K3 → V) : Prop :=
  CNRunG R Nn ν L a ∧ ∀ t, leQ (enstrophy R (mid (a t) (a (t + 1)))) (mulQ c' (mulQ ν ν))

/-- **One step with a small midpoint.** -/
theorem grow_mid (c' : Q) (hs : EnstStep3.StretchHalf c') (ν : Q) (hν : 0 < ν.num) (Nn R : Nat) (a b : K3 → V)
    (ga : GoodState R a) (gb : GoodState R b)
    (hst : CNStepE R ν (invQ (qI (Int.ofNat Nn))) (pow4 (invQ (qI (Int.ofNat Nn)))) a b)
    (hmid : leQ (enstrophy R (mid a b)) (mulQ c' (mulQ ν ν))) :
    leQ (mulQ (mulQ (invQ (qI (Int.ofNat Nn))) ν) (enstrophy R b))
      (addQ (mulQ (mulQ (invQ (qI (Int.ofNat Nn))) ν) (enstrophy R a)) (pow4 (invQ (qI (Int.ofNat Nn))))) := by
  have hT := hs R ν (mid a b) hν (Grow3Of.good_mid R a b ga gb) hmid
  have hr0 := QLe.nn_sub_of_le hst.2
  rw [FlatV.qsum_lsum] at hr0
  have st := EnstStep3.step3 R ν (invQ (qI (Int.ofNat Nn))) (pow4 (invQ (qI (Int.ofNat Nn))))
    (CNRunE.nn_of_pos ν hν) (Enst2DUnif.nn_h Nn) a b hT hr0
  apply QLe.le_of_nn_sub
  unfold enstrophy
  rw [FlatV.qsum_lsum, FlatV.qsum_lsum]
  show ratPos.nn (A (A (M (M (invQ (qI (Int.ofNat Nn))) ν) (lsumK (fun k => M (k2 k) (vnorm2 (a k))) (box R)))
      (pow4 (invQ (qI (Int.ofNat Nn)))))
    (N (M (M (invQ (qI (Int.ofNat Nn))) ν) (lsumK (fun k => M (k2 k) (vnorm2 (b k))) (box R)))))
  exact st

/-- The open existence cell: for small data, runs with small midpoints exist for all N >= N0 and every R. -/
def MidRunExists (c c' : Q) : Prop :=
  ∀ (L : List (K3 × V)) (ν : Q), RealField L → DivFree L → 0 < ν.num →
    leQ (addQ (B2Small.S0 L) (B2Small.S0 L)) (mulQ c (mulQ ν ν)) →
    ∃ N0 : Nat, ∀ (Nn R : Nat), N0 ≤ Nn → 0 < Nn → ∃ a : Nat → K3 → V, MidSmallRun c' R Nn ν L a

/-- G795cnR3 for data with 2 S0 <= c nu^2. -/
def G795cnR3small (c : Q) : Prop :=
  ∀ (L : List (K3 × V)) (ν : Q) (T : Nat), RealField L → DivFree L → 0 < ν.num →
    leQ (addQ (B2Small.S0 L) (B2Small.S0 L)) (mulQ c (mulQ ν ν)) →
    ∃ B : Q, ∃ N0 : Nat, ∀ (Nn R : Nat), N0 ≤ Nn → 0 < Nn →
      ∃ a : Nat → K3 → V, CNRunG R Nn ν L a ∧ ∀ t, t ≤ T * Nn → leQ (enstrophy R (a t)) B

/-- **StretchHalf c' and MidRunExists c c' give G795cnR3small c.** -/
theorem r3small_of (c c' : Q) (hc : 0 < c.num) (hs : EnstStep3.StretchHalf c') (he : MidRunExists c c') :
    G795cnR3small c := by
  intro L ν T hR hD hν hsm
  have hνn := CNRunE.nn_of_pos ν hν
  have hcn := CNRunE.nn_of_pos c hc
  have hK : ratPos.nn (M c (M ν ν)) := ratPos.nn_mul _ _ hcn (ratPos.nn_mul _ _ hνn hνn)
  have hK0 : M c (M ν ν) ≠ zeroQ := Enst2DBound.mul_ne _ _ (Enst2DBound.nu_ne c hc)
    (Enst2DBound.mul_ne _ _ (Enst2DBound.nu_ne ν hν) (Enst2DBound.nu_ne ν hν))
  have hνK : ratPos.nn (M ν (M c (M ν ν))) := ratPos.nn_mul _ _ hνn hK
  have hνK0 : M ν (M c (M ν ν)) ≠ zeroQ := Enst2DBound.mul_ne _ _ (Enst2DBound.nu_ne ν hν) hK0
  obtain ⟨N1, hN1⟩ := he L ν hR hD hν hsm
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
  have hs' : ∀ t, ratPos.nn (A (M (M (invQ (qI (Int.ofNat Nn))) ν) (M c (M ν ν)))
        (N (M (M (invQ (qI (Int.ofNat Nn))) ν) (enstrophy R (a t))))) →
      ratPos.nn (A (A (M (M (invQ (qI (Int.ofNat Nn))) ν) (enstrophy R (a t))) (pow4 (invQ (qI (Int.ofNat Nn)))))
        (N (M (M (invQ (qI (Int.ofNat Nn))) ν) (enstrophy R (a (t + 1)))))) :=
    fun t _ => QLe.nn_sub_of_le (grow_mid c' hs ν hν Nn R (a t) (a (t + 1)) (hrun.2 t) (hrun.2 (t + 1))
      (hrun.1.2 t) (hmid t))
  have inv : ratPos.nn (A (A (M (M (invQ (qI (Int.ofNat Nn))) ν) (B2Small.S0 L))
        (M (castN ratR t) (pow4 (invQ (qI (Int.ofNat Nn))))))
      (N (M (M (invQ (qI (Int.ofNat Nn))) ν) (enstrophy R (a t))))) :=
    B2Small.cond_iter (fun t => M (M (invQ (qI (Int.ofNat Nn))) ν) (enstrophy R (a t)))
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

end MidRunR3

#print axioms MidRunR3.MidSmallRun
#print axioms MidRunR3.grow_mid
#print axioms MidRunR3.MidRunExists
#print axioms MidRunR3.G795cnR3small
#print axioms MidRunR3.r3small_of

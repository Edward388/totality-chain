/-
  ns/B2Small.lean — T37 goal G795cnB2-S (the three-dimensional bound part for small data, reduced to one step):
  the open cell G795cnB2 (ns/CNRunG) asks for a truncation- and step-uniform enstrophy bound along every good
  approximate Crank-Nicolson run in three dimensions. This module names the small-data form and the one-step
  inequality that closes it.
    EnstGrow c      one good approximate CN step from a state with enstrophy at most c nu^2 raises the enstrophy by
                    at most h^4 (h = 1/N, N large in terms of nu): the a priori step bound of the small-data regime
    G795cnB2small c the bound part of G795cnR2 for data whose R-uniform enstrophy bound S0 = 2^{|L|} sum |k|^2 |v|^2
                    (ns/E0Bound) satisfies 2 S0 <= c nu^2
    cond_iter       a sequence that grows by at most g per step while below K stays below X + t g
    pick_N          some N2 has 2 h T <= K for all N >= N2 (h = 1/N), by the Archimedean witness ns/CNParam.arch_w
    small_of_grow   EnstGrow c gives G795cnB2small c (c > 0), with bound c nu^2
  Lean 4 core plus ns/Enst2DBound, ns/CNParam, hodge/QLe. Proofs by hand.
-/
import ns.Enst2DBound
import ns.CNParam
import hodge.QLe
import hodge.PpLip

namespace B2Small
open LibRat LibRing GalerkinQ FlatV GalerkinCN Open.NS

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

/-- One good approximate CN step from enstrophy at most c nu^2 raises the enstrophy by at most h^4. -/
def EnstGrow (c : Q) : Prop :=
  ∀ ν : Q, 0 < ν.num → ∃ N1 : Nat, ∀ (Nn R : Nat), N1 ≤ Nn → 0 < Nn → ∀ a b : K3 → V,
    GoodState R a → GoodState R b →
    CNStepE R ν (invQ (qI (Int.ofNat Nn))) (pow4 (invQ (qI (Int.ofNat Nn)))) a b →
    leQ (enstrophy R a) (mulQ c (mulQ ν ν)) →
    leQ (enstrophy R b) (addQ (enstrophy R a) (pow4 (invQ (qI (Int.ofNat Nn)))))

/-- The R-uniform enstrophy bound of a finite datum (ns/E0Bound.e0_bound). -/
def S0 (L : List (K3 × V)) : Q :=
  M (E0Bound.pw L.length) (BoxDelta.lsumG (fun e => M (k2 e.1) (vnorm2 e.2)) L)

/-- The bound part of G795cnR2 for small data: 2 S0 <= c nu^2. -/
def G795cnB2small (c : Q) : Prop :=
  ∀ (L : List (K3 × V)) (ν : Q) (T : Nat), RealField L → DivFree L → 0 < ν.num →
    leQ (addQ (S0 L) (S0 L)) (mulQ c (mulQ ν ν)) →
    ∃ B : Q, ∃ N0 : Nat, ∀ (Nn R : Nat), N0 ≤ Nn → 0 < Nn →
      ∀ a : Nat → K3 → V, CNRunG R Nn ν L a → ∀ t, t ≤ T * Nn → leQ (enstrophy R (a t)) B

/-- **Growth by at most g per step while below K keeps the sequence below X + t g.** -/
theorem cond_iter (E : Nat → Q) (X g K : Q) (Tm : Nat) (h0 : ratPos.nn (A X (N (E 0))))
    (hK : ∀ t, t ≤ Tm → ratPos.nn (A K (N (A X (M (castN ratR t) g)))))
    (hs : ∀ t, ratPos.nn (A K (N (E t))) → ratPos.nn (A (A (E t) g) (N (E (t + 1))))) :
    ∀ t, t ≤ Tm → ratPos.nn (A (A X (M (castN ratR t) g)) (N (E t)))
  | 0, _ => PpLip.nn_eq (show A (A X (M (castN ratR 0) g)) (N (E 0)) = A X (N (E 0)) by
      show A (A X (M ratR.zero g)) (N (E 0)) = A X (N (E 0))
      lib_ring) h0
  | t + 1, ht => by
    have ih := cond_iter E X g K Tm h0 hK hs t (Nat.le_of_succ_le ht)
    have k := hK t (Nat.le_of_succ_le ht)
    have kt : ratPos.nn (A K (N (E t))) := PpLip.nn_eq (by lib_ring) (ratPos.nn_add _ _ k ih)
    have st := hs t kt
    refine PpLip.nn_eq ?_ (ratPos.nn_add _ _ ih st)
    show A (A X (M (A ratR.one (castN ratR t)) g)) (N (E (t + 1)))
      = A (A (A X (M (castN ratR t) g)) (N (E t))) (A (A (E t) g) (N (E (t + 1))))
    lib_ring

/-- **Halving: 2 x >= 0 gives x >= 0.** -/
theorem half_nn (x : Q) (h : ratPos.nn (A x x)) : ratPos.nn x := by
  cases rat_total x with
  | inl hx => exact hx
  | inr hn =>
    have hm : ratPos.nn (N (A x x)) := by
      have e : N (A x x) = A (N x) (N x) := by lib_ring
      rw [e]
      exact ratPos.nn_add _ _ hn hn
    have hz : A x x = ratR.zero := rat_antisymm _ h hm
    have e : x = A (A x x) (N x) := by lib_ring
    rw [e, hz]
    have e2 : A ratR.zero (N x) = N x := by lib_ring
    rw [e2]
    exact hn

/-- **Some N2 has 2 h T <= K for every N >= N2, h = 1/N.** -/
theorem pick_N (K : Q) (hK : ratPos.nn K) (hK0 : K ≠ zeroQ) (T : Nat) :
    ∃ N2 : Nat, ∀ Nn : Nat, N2 ≤ Nn → 0 < Nn →
      ratPos.nn (A K (N (A (M (invQ (qI (Int.ofNat Nn))) (qI (Int.ofNat T)))
        (M (invQ (qI (Int.ofNat Nn))) (qI (Int.ofNat T)))))) := by
  obtain ⟨d, hd, hx⟩ := CNParam.arch_w (M (A (qI (Int.ofNat T)) (qI (Int.ofNat T))) (invQ K))
  revert hx
  generalize absN (M (A (qI (Int.ofNat T)) (qI (Int.ofNat T))) (invQ K)).num = N2
  intro hx
  refine ⟨N2, fun Nn hle hN => ?_⟩
  obtain ⟨s, hs⟩ := NegKernel.le_ex hle
  have hc : qI (Int.ofNat Nn) = A (castN ratR N2) (qI (Int.ofNat s)) := by
    rw [Enst2DBound.castN_qI N2, hs]
    show qI (Int.ofNat (N2 + s)) = addQ (qI (Int.ofNat N2)) (qI (Int.ofNat s))
    rw [CrossBasis.qI_add]
    all_goals rfl
  rw [← hx] at hc
  have hKi : M K (invQ K) = ratR.one := mul_invQ K hK0
  have hq := Enst2DBound.hq Nn hN
  have hh := Enst2DUnif.nn_h Nn
  have hs0 : ratPos.nn (qI (Int.ofNat s)) := nn_normQ (Nat.succ_le_succ (Nat.zero_le 0)) ⟨s, rfl⟩
  revert hc hKi hq hh hs0 hd
  generalize invQ (qI (Int.ofNat Nn)) = h
  generalize qI (Int.ofNat Nn) = q
  generalize qI (Int.ofNat T) = qT
  generalize qI (Int.ofNat s) = qs
  generalize invQ K = iK
  intro hd hc hKi hq hh hs0
  have e : A K (N (A (M h qT) (M h qT)))
      = A (M h (A (A (M K d) (M K qs)) (M (A qT qT) (A (M K iK) (N ratR.one)))))
        (M K (A ratR.one (N (M (A (A (M (A qT qT) iK) d) qs) h)))) := by
    lib_ring
  rw [e, ← hc, hq, hKi]
  exact PpLip.nn_eq (by lib_ring)
    (ratPos.nn_mul _ _ hh (ratPos.nn_add _ _ (ratPos.nn_mul _ _ hK hd) (ratPos.nn_mul _ _ hK hs0)))

/-- **EnstGrow c gives the small-data bound G795cnB2small c, with bound c nu^2.** -/
theorem small_of_grow (c : Q) (hc : 0 < c.num) (hg : EnstGrow c) : G795cnB2small c := by
  intro L ν T _ _ hν hsm
  have hνn := CNRunE.nn_of_pos ν hν
  have hcn := CNRunE.nn_of_pos c hc
  have hK : ratPos.nn (M c (M ν ν)) := ratPos.nn_mul _ _ hcn (ratPos.nn_mul _ _ hνn hνn)
  have hK0 : M c (M ν ν) ≠ zeroQ := Enst2DBound.mul_ne _ _ (Enst2DBound.nu_ne c hc)
    (Enst2DBound.mul_ne _ _ (Enst2DBound.nu_ne ν hν) (Enst2DBound.nu_ne ν hν))
  obtain ⟨N1, hN1⟩ := hg ν hν
  obtain ⟨N2, hN2⟩ := pick_N (M c (M ν ν)) hK hK0 T
  refine ⟨M c (M ν ν), N1 + N2, fun Nn R hle hN a hrun t ht => ?_⟩
  have h1 : N1 ≤ Nn := Nat.le_trans (Nat.le_add_right N1 N2) hle
  have h2 : N2 ≤ Nn := Nat.le_trans (Nat.le_add_left N2 N1) hle
  have p := hN2 Nn h2 hN
  have sm : ratPos.nn (A (M c (M ν ν)) (N (A (S0 L) (S0 L)))) := QLe.nn_sub_of_le hsm
  have h0 : ratPos.nn (A (S0 L) (N (enstrophy R (a 0)))) := by
    unfold enstrophy
    rw [FlatV.qsum_lsum (fun k => mulQ (k2 k) (vnorm2 (a 0 k))) (box R), hrun.1.1]
    have e := Enst2DUnif.e0_trunc R L
    have b := E0Bound.e0_bound R L
    rw [← e] at b
    exact b
  have hKt : ∀ t, t ≤ T * Nn → ratPos.nn (A (M c (M ν ν))
      (N (A (S0 L) (M (castN ratR t) (pow4 (invQ (qI (Int.ofNat Nn)))))))) := fun t ht => by
    have tb := Enst2DBound.time_bd T Nn t hN ht
    revert tb
    generalize M (castN ratR t) (pow4 (invQ (qI (Int.ofNat Nn)))) = W
    generalize M (invQ (qI (Int.ofNat Nn))) (qI (Int.ofNat T)) = hT at p ⊢
    intro tb
    apply half_nn
    exact PpLip.nn_eq (by lib_ring) (ratPos.nn_add _ _ (ratPos.nn_add _ _ p sm) (ratPos.nn_add _ _ tb tb))
  have hs : ∀ t, ratPos.nn (A (M c (M ν ν)) (N (enstrophy R (a t)))) →
      ratPos.nn (A (A (enstrophy R (a t)) (pow4 (invQ (qI (Int.ofNat Nn))))) (N (enstrophy R (a (t + 1))))) :=
    fun t kt => QLe.nn_sub_of_le (hN1 Nn R h1 hN (a t) (a (t + 1)) (hrun.2 t) (hrun.2 (t + 1)) (hrun.1.2 t)
      (QLe.le_of_nn_sub kt))
  have inv : ratPos.nn (A (A (S0 L) (M (castN ratR t) (pow4 (invQ (qI (Int.ofNat Nn)))))) (N (enstrophy R (a t)))) :=
    cond_iter (fun t => enstrophy R (a t)) (S0 L) (pow4 (invQ (qI (Int.ofNat Nn)))) (M c (M ν ν))
      (T * Nn) h0 hKt hs t ht
  have kt := hKt t ht
  have fin : ratPos.nn (A (M c (M ν ν)) (N (enstrophy R (a t)))) := by
    revert inv kt
    generalize enstrophy R (a t) = Et
    generalize M (castN ratR t) (pow4 (invQ (qI (Int.ofNat Nn)))) = W
    generalize S0 L = X
    intro inv kt
    exact PpLip.nn_eq (by lib_ring) (ratPos.nn_add _ _ kt inv)
  exact QLe.le_of_nn_sub fin

end B2Small

#print axioms B2Small.EnstGrow
#print axioms B2Small.S0
#print axioms B2Small.G795cnB2small
#print axioms B2Small.cond_iter
#print axioms B2Small.half_nn
#print axioms B2Small.pick_N
#print axioms B2Small.small_of_grow

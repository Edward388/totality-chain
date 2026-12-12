/-
  ns/EventSmall.lean — T37 cycle 1317 (goal G789 — done): a good time with small enstrophy, for arbitrary data, over
  an ordered field (pigeonhole on the integrated enstrophy of CFLGlobal).
    argmin          every finite family Y_0 … Y_n has a smallest member (order totality)
    sum_ge          c ≤ Y_s for all s < n  ⇒  n·c ≤ Σ_{s<n} Y_s
    pigeon          Σ_{s<n} Y_s ≤ S  ⇒  ∃ t < n + 1 … with (n + 1)·Y_t ≤ S   (n + 1 terms)
    event_small     under the cfl_global hypotheses, for every n there is t ≤ n with
                    (n + 1)·hν·Z_{t+1} ≤ E_0 + hν·Z_0,
  a bound on the right with no dependence on the truncation (β ≤ hν): among the first n + 1 steps one has enstrophy
  at most (E_0 + hνZ_0)/((n + 1)hν) — the discrete form of Leray's "eventually small" enstrophy.

  Lean 4 core plus ns/CFLGlobal, lib/RingTac.
-/
import ns.CFLGlobal

namespace EventSmall
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge FourierGalerkin GalerkinForce ForceBound ForceSob
  ModeCount CubeCount ForceUniform NormCompare EnstStep EnstGalerkin CFLStep CFLGlobal

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}
variable (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one) (h10 : K.one ≠ K.zero)

theorem lt_succ_cases {s n : Nat} (h : s < n + 1) : s < n ∨ s = n :=
  Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h)

theorem argmin (Y : Nat → R) : ∀ n, ∃ t, t < n + 1 ∧ ∀ s, s < n + 1 → Le K O.toCone (Y t) (Y s)
  | 0 => ⟨0, Nat.lt_succ_self 0, fun s hs => by
      cases lt_succ_cases hs with
      | inl h => exact absurd h (Nat.not_lt_zero s)
      | inr h => rw [h]; exact le_refl' K O.toCone _⟩
  | n + 1 => by
    have ⟨t, ht, hm⟩ := argmin Y n
    cases O.total (Y t) (Y (n + 1)) with
    | inl hle =>
      refine ⟨t, Nat.lt_succ_of_lt ht, fun s hs => ?_⟩
      cases lt_succ_cases hs with
      | inl h => exact hm s h
      | inr h => rw [h]; exact hle
    | inr hge =>
      refine ⟨n + 1, Nat.lt_succ_self (n + 1), fun s hs => ?_⟩
      cases lt_succ_cases hs with
      | inl h => exact le_trans' K O.toCone _ _ _ hge (hm s h)
      | inr h => rw [h]; exact le_refl' K O.toCone _

theorem sum_ge (Y : Nat → R) (c : R) : ∀ n, (∀ s, s < n → Le K O.toCone c (Y s)) →
    Le K O.toCone (K.mul (castN K n) c) (sumN K Y n)
  | 0, _ => ⟨K.zero, O.nn_zero, by show K.add (K.mul K.zero c) K.zero = K.zero; lib_ring⟩
  | n + 1, h => by
    have ih := sum_ge Y c n (fun s hs => h s (Nat.lt_succ_of_lt hs))
    have s := le_add' K O.toCone _ _ _ _ ih (h n (Nat.lt_succ_self n))
    refine le_trans' K O.toCone _ _ _ ⟨K.zero, O.nn_zero, ?_⟩ s
    show K.add (K.mul (K.add K.one (castN K n)) c) K.zero = K.add (K.mul (castN K n) c) c
    lib_ring

theorem pigeon (Y : Nat → R) (S : R) (n : Nat) (h : Le K O.toCone (sumN K Y (n + 1)) S) :
    ∃ t, t < n + 1 ∧ Le K O.toCone (K.mul (castN K (n + 1)) (Y t)) S := by
  have ⟨t, ht, hm⟩ := argmin K O Y n
  exact ⟨t, ht, le_trans' K O.toCone _ _ _ (sum_ge K O Y (Y t) (n + 1) hm) h⟩

include mul_inv h10 in
theorem event_small (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (M : Nat) (hM : ∀ p, p ∈ l → nrm (kz p) ≤ M + 1)
    (ι h ν Es : R) (hh : O.nn h) (hν : O.nn ν) (hEs : O.nn Es) (a N : Nat → I → V3 R)
    (hs : ∀ t r, Step K h ν (wt K kz r) (a (t + 1) r) (a t r) (N t r))
    (hneut : ∀ t, lsum K (fun r => dot3 K (N t r) (a t r)) l = K.zero)
    (hP : ∀ t, Le K O.toCone (lsum K (fun r => dot3 K (N t r) (N t r)) l)
      (lsum K (fun r => dot3 K (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (a t) (a t) r)
        (Nl K l (TriadSparse.delta K kz) ι (kv K kz) (a t) (a t) r)) l))
    (hcfl : Le K O.toCone (beta K M ι h ν Es) (K.mul h ν))
    (h0 : Le K O.toCone (K.add (lsum K (fun r => dot3 K (a 0 r) (a 0 r)) l)
      (K.mul (beta K M ι h ν Es) (lsum K (fun r => K.mul (wt K kz r) (dot3 K (a 0 r) (a 0 r))) l))) Es) (n : Nat) :
    ∃ t, t < n + 1 ∧ Le K O.toCone
      (K.mul (castN K (n + 1)) (K.mul (K.mul h ν) (lsum K (fun r => K.mul (wt K kz r) (dot3 K (a (t + 1) r) (a (t + 1) r))) l)))
      (K.add (lsum K (fun r => dot3 K (a 0 r) (a 0 r)) l)
        (K.mul (K.mul h ν) (lsum K (fun r => K.mul (wt K kz r) (dot3 K (a 0 r) (a 0 r))) l))) := by
  have hw : ∀ r, O.nn (wt K kz r) := fun r => dot3_nn K O.toCone _
  have nZ : ∀ t, O.nn (lsum K (fun r => K.mul (wt K kz r) (dot3 K (a t r) (a t r))) l) :=
    fun t => lsum_nn K O.toCone _ (fun r => O.nn_mul _ _ (hw r) (dot3_nn K O.toCone _)) l
  have nE : ∀ t, O.nn (lsum K (fun r => dot3 K (a t r) (a t r)) l) :=
    fun t => lsum_nn K O.toCone _ (fun r => dot3_nn K O.toCone _) l
  have nβ : O.nn (beta K M ι h ν Es) := by
    have three : O.nn (K.add (K.add K.one K.one) K.one) := O.nn_add _ _ (O.nn_add _ _ (RatModel.nn_one' K O.toCone) (RatModel.nn_one' K O.toCone)) (RatModel.nn_one' K O.toCone)
    have two : O.nn (K.add K.one K.one) := O.nn_add _ _ (RatModel.nn_one' K O.toCone) (RatModel.nn_one' K O.toCone)
    have nc := cM_nn K O M
    exact O.nn_mul _ _ (O.nn_sq h) (O.nn_add _ _ (O.nn_mul _ _ three (O.nn_mul _ _ (O.nn_sq ι) (O.nn_mul _ _ (RatModel.nn_cast K O.toCone 135) (O.nn_mul _ _ (O.nn_sq _) hEs))))
      (O.nn_mul _ _ two (O.nn_mul _ _ (O.nn_sq ν) nc)))
  have g := cfl_global K O inv mul_inv h10 l kz hd h1 M hM ι h ν Es hh hν hEs a N hs hneut hP hcfl h0 (n + 1)
  -- hν·Σ_{t ≤ n} Z_{t+1} ≤ V_0 ≤ E_0 + hν·Z_0
  have e1 : Le K O.toCone (K.mul (K.mul h ν) (sumN K (fun t => lsum K (fun r => K.mul (wt K kz r) (dot3 K (a (t + 1) r) (a (t + 1) r))) l) (n + 1)))
      (K.add (K.add (lsum K (fun r => dot3 K (a (n + 1) r) (a (n + 1) r)) l)
        (K.mul (K.mul h ν) (sumN K (fun t => lsum K (fun r => K.mul (wt K kz r) (dot3 K (a (t + 1) r) (a (t + 1) r))) l) (n + 1))))
        (K.mul (beta K M ι h ν Es) (lsum K (fun r => K.mul (wt K kz r) (dot3 K (a (n + 1) r) (a (n + 1) r))) l))) :=
    ⟨K.add (lsum K (fun r => dot3 K (a (n + 1) r) (a (n + 1) r)) l) (K.mul (beta K M ι h ν Es) (lsum K (fun r => K.mul (wt K kz r) (dot3 K (a (n + 1) r) (a (n + 1) r))) l)),
      O.nn_add _ _ (nE (n + 1)) (O.nn_mul _ _ nβ (nZ (n + 1))), by lib_ring⟩
  have e2 := le_add' K O.toCone _ _ _ _ (le_refl' K O.toCone (lsum K (fun r => dot3 K (a 0 r) (a 0 r)) l))
    (le_mul_right' K O.toCone hcfl (nZ 0))
  have tot := le_trans' K O.toCone _ _ _ e1 (le_trans' K O.toCone _ _ _ g e2)
  have sm : sumN K (fun t => K.mul (K.mul h ν) (lsum K (fun r => K.mul (wt K kz r) (dot3 K (a (t + 1) r) (a (t + 1) r))) l)) (n + 1)
      = K.mul (K.mul h ν) (sumN K (fun t => lsum K (fun r => K.mul (wt K kz r) (dot3 K (a (t + 1) r) (a (t + 1) r))) l) (n + 1)) :=
    NSChain.sumN_mul_left K _ _ (n + 1)
  rw [← sm] at tot
  exact pigeon K O _ _ n tot

end Gen

end EventSmall

#print axioms EventSmall.lt_succ_cases
#print axioms EventSmall.argmin
#print axioms EventSmall.sum_ge
#print axioms EventSmall.pigeon
#print axioms EventSmall.event_small

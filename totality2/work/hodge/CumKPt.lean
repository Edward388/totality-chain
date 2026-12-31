/-
  hodge/CumKPt.lean — HODGE goal HC-T1d-2c-8c2c-6a (cumulative sums of a simplex point): for a strictly increasing
  simplex s with vertices below V, the sum of the first i coordinates of kPoint V s t is the marginal sum of the
  barycentric weights over the vertices below i:
      cum (kPoint V s t) i = sumLt s (bary t) i = cum (bary t) (cntLt s i)          (cum_kp, cum_kp_cnt)
  This turns the coordinates of a factor point into the cumulative sums that enter the overlap formula of
  hodge/StairMono, the first step of the injective clause of the product triangulation.
    sumEq, sum_zero, sum_succ          the marginal sum at one key and the step i -> i + 1
    beq_eq, beq_self, beq_ne           Nat.beq by hand
    sumEq_none, sumEq_one              no vertex at i / one vertex at i
    find_or_none                       a vertex at i or none
    mono_of_incr                       a strictly increasing list is nondecreasing
    cum_kp, cum_kp_cnt                 the statements
  Lean 4 core plus hodge/ChainCum, hodge/KPtIncr. Proofs by hand.
-/
import hodge.ChainCum
import hodge.KPtIncr

namespace CumKPt
open Open.HodgeF LibRat Open.RQ LibRing CumLip ChainCum

local notation "A" => ratR.add

/-- The sum of the weights whose key is exactly i. -/
def sumEq : List Nat → List Q → Nat → Q
  | [], _, _ => ratR.zero
  | _ :: _, [], _ => ratR.zero
  | k :: ks, x :: u, i => A (cond (Nat.beq k i) x ratR.zero) (sumEq ks u i)

theorem beq_eq : ∀ a b : Nat, Nat.beq a b = true → a = b
  | 0, 0, _ => rfl
  | 0, _ + 1, h => Bool.noConfusion h
  | _ + 1, 0, h => Bool.noConfusion h
  | a + 1, b + 1, h => congrArg Nat.succ (beq_eq a b h)

theorem beq_self : ∀ a : Nat, Nat.beq a a = true
  | 0 => rfl
  | a + 1 => beq_self a

theorem beq_ne {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases e : Nat.beq a b with
  | false => rfl
  | true => exact absurd (beq_eq a b e) h

theorem blt_true {k i : Nat} (h : k < i) : Nat.blt k i = true := Nat.ble_eq_true_of_le h

theorem sum_zero : ∀ (ks : List Nat) (u : List Q), sumLt ks u 0 = ratR.zero
  | [], _ => rfl
  | _ :: _, [] => rfl
  | k :: ks, x :: u => by
    show A (cond (Nat.blt k 0) x ratR.zero) (sumLt ks u 0) = ratR.zero
    rw [blt_false (Nat.zero_le k), sum_zero ks u]
    show A ratR.zero ratR.zero = ratR.zero
    lib_ring

/-- **The marginal sum below i + 1 adds the weights with key i.** -/
theorem sum_succ (i : Nat) : ∀ (ks : List Nat) (u : List Q),
    sumLt ks u (i + 1) = A (sumLt ks u i) (sumEq ks u i)
  | [], _ => by
    show ratR.zero = A ratR.zero ratR.zero
    lib_ring
  | _ :: _, [] => by
    show ratR.zero = A ratR.zero ratR.zero
    lib_ring
  | k :: ks, x :: u => by
    show A (cond (Nat.blt k (i + 1)) x ratR.zero) (sumLt ks u (i + 1)) =
      A (A (cond (Nat.blt k i) x ratR.zero) (sumLt ks u i)) (A (cond (Nat.beq k i) x ratR.zero) (sumEq ks u i))
    rw [sum_succ i ks u]
    cases Nat.lt_or_ge k i with
    | inl hlt =>
      rw [blt_true (Nat.lt_succ_of_lt hlt), blt_true hlt, beq_ne (Nat.ne_of_lt hlt)]
      show A x (A (sumLt ks u i) (sumEq ks u i)) = A (A x (sumLt ks u i)) (A ratR.zero (sumEq ks u i))
      lib_ring
    | inr hge =>
      cases Nat.lt_or_ge i k with
      | inl hik =>
        rw [blt_false (Nat.succ_le_of_lt hik), blt_false hge, beq_ne (Nat.ne_of_gt hik)]
        show A ratR.zero (A (sumLt ks u i) (sumEq ks u i)) =
          A (A ratR.zero (sumLt ks u i)) (A ratR.zero (sumEq ks u i))
        lib_ring
      | inr hki =>
        have e : k = i := Nat.le_antisymm hki hge
        rw [blt_true (Nat.lt_succ_of_le hki), blt_false hge, e, beq_self i]
        show A x (A (sumLt ks u i) (sumEq ks u i)) = A (A ratR.zero (sumLt ks u i)) (A x (sumEq ks u i))
        lib_ring

/-- **No key equal to i: the sum at i is 0.** -/
theorem sumEq_none (i : Nat) : ∀ (ks : List Nat) (u : List Q),
    (∀ j, j < ks.length → nthD ks j 0 ≠ i) → sumEq ks u i = ratR.zero
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | k :: ks, x :: u, h => by
    show A (cond (Nat.beq k i) x ratR.zero) (sumEq ks u i) = ratR.zero
    rw [beq_ne (a := k) (h 0 (Nat.zero_lt_succ _)),
      sumEq_none i ks u (fun j hj => h (j + 1) (Nat.succ_lt_succ hj))]
    show A ratR.zero ratR.zero = ratR.zero
    lib_ring

/-- **In a strictly increasing list, the sum at the key of position k is the k-th weight.** -/
theorem sumEq_one (i : Nat) : ∀ (ks : List Nat) (u : List Q) (k : Nat), Incr ks → k < ks.length →
    ks.length ≤ u.length → nthD ks k 0 = i → sumEq ks u i = nthD u k zeroQ
  | [], _, k, _, hk, _, _ => absurd hk (Nat.not_lt_zero k)
  | _ :: _, [], _, _, _, hl, _ => absurd hl (Nat.not_succ_le_zero _)
  | a :: ks, x :: u, 0, hs, _, _, he => by
    show A (cond (Nat.beq a i) x ratR.zero) (sumEq ks u i) = x
    have ea : a = i := he
    have hn : ∀ j, j < ks.length → nthD ks j 0 ≠ i := fun j hj e => by
      have h2 := KPtIncr.incr_head a ks hs j hj
      rw [e, ea] at h2
      exact Nat.lt_irrefl i h2
    rw [ea, beq_self i, sumEq_none i ks u hn]
    show A x ratR.zero = x
    lib_ring
  | a :: ks, x :: u, k + 1, hs, hk, hl, he => by
    show A (cond (Nat.beq a i) x ratR.zero) (sumEq ks u i) = nthD u k zeroQ
    have he' : nthD ks k 0 = i := he
    have hai : a ≠ i := fun ea => by
      have h2 := KPtIncr.incr_head a ks hs k (Nat.lt_of_succ_lt_succ hk)
      rw [he', ← ea] at h2
      exact Nat.lt_irrefl a h2
    rw [beq_ne hai, sumEq_one i ks u k (KPtIncr.incr_tail a ks hs) (Nat.lt_of_succ_lt_succ hk)
      (Nat.le_of_succ_le_succ hl) he']
    show A ratR.zero (nthD u k zeroQ) = nthD u k zeroQ
    lib_ring

/-- A position with key i, or none. -/
theorem find_or_none (i : Nat) : ∀ s : List Nat,
    (∃ k, k < s.length ∧ nthD s k 0 = i) ∨ (∀ k, k < s.length → nthD s k 0 ≠ i)
  | [] => Or.inr (fun k hk => absurd hk (Nat.not_lt_zero k))
  | a :: s => by
    cases e : Nat.beq a i with
    | true => exact Or.inl ⟨0, Nat.zero_lt_succ _, beq_eq a i e⟩
    | false =>
      cases find_or_none i s with
      | inl h =>
        obtain ⟨k, hk, hv⟩ := h
        exact Or.inl ⟨k + 1, Nat.succ_lt_succ hk, hv⟩
      | inr h =>
        refine Or.inr (fun k hk => ?_)
        cases k with
        | zero =>
          intro ea
          have ea' : a = i := ea
          rw [ea', beq_self i] at e
          exact Bool.noConfusion e
        | succ k => exact h k (Nat.lt_of_succ_lt_succ hk)

theorem mono_of_incr : ∀ s : List Nat, Incr s → Mono s
  | [], _ => trivial
  | [_], _ => trivial
  | _ :: b :: l, h => ⟨Nat.le_of_lt h.1, mono_of_incr (b :: l) h.2⟩

/-- **The cumulative sums of a simplex point are the marginal sums of its barycentric weights.** -/
theorem cum_kp (V : Nat) (s : Simp) (t : List Q) (hs : Incr s) (hl : s.length ≤ (bary t).length) :
    ∀ i, i ≤ V → cum (kPoint V s t) i = sumLt s (bary t) i
  | 0, _ => (sum_zero s (bary t)).symm
  | i + 1, hi => by
    show A (cum (kPoint V s t) i) (nthD (kPoint V s t) i zeroQ) = sumLt s (bary t) (i + 1)
    have hc : nthD (kPoint V s t) i zeroQ = sumEq s (bary t) i := by
      cases find_or_none i s with
      | inl h =>
        obtain ⟨k, hk, hv⟩ := h
        have hV : nthD s k 0 < V := by
          rw [hv]
          exact hi
        rw [← hv]
        exact (KPtIncr.kp_incr V s t hs k hk hV).trans
          (sumEq_one (nthD s k 0) s (bary t) k hs hk hl rfl).symm
      | inr h =>
        exact (KPtAt.kp_none V s t i hi h).trans (sumEq_none i s (bary t) h).symm
    rw [cum_kp V s t hs hl i (Nat.le_of_succ_le hi), sum_succ i s (bary t), hc]

/-- **The same as a cumulative sum of the barycentric weights.** -/
theorem cum_kp_cnt (V : Nat) (s : Simp) (t : List Q) (hs : Incr s) (hl : s.length ≤ (bary t).length)
    (i : Nat) (hi : i ≤ V) : cum (kPoint V s t) i = cum (bary t) (cntLt s i) :=
  (cum_kp V s t hs hl i hi).trans (sum_prefix i s (bary t) (mono_of_incr s hs) hl)

end CumKPt

#print axioms CumKPt.sumEq
#print axioms CumKPt.beq_eq
#print axioms CumKPt.beq_self
#print axioms CumKPt.beq_ne
#print axioms CumKPt.blt_true
#print axioms CumKPt.sum_zero
#print axioms CumKPt.sum_succ
#print axioms CumKPt.sumEq_none
#print axioms CumKPt.sumEq_one
#print axioms CumKPt.find_or_none
#print axioms CumKPt.mono_of_incr
#print axioms CumKPt.cum_kp
#print axioms CumKPt.cum_kp_cnt

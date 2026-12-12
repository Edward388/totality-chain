/-
  ns/GreedyCut.lean — T37 (goal G859c2-s6f, piece b): cutting time into budget pieces, over an ordered ring. For
  b_t ≥ 0 with 4·b_t ≤ D at every step there are piece lengths n_j ≥ 1 (cut times σ_{j+1} = σ_j + n_j of
  ns/PieceEnstP) such that, for every T:
    greedy     every piece has 2·S_j ≤ D (S_j = Σ_{σ_j ≤ t < σ_{j+1}} b_t), the pieces before the current one have
               D ≤ 4·S_j, and σ_J ≤ T < σ_{J+1} for the current index J
    count      J·D ≤ 4·Σ_{t<σ_J} b_t ≤ 4·Σ_{t<T} b_t
  Constructive: induction on T, extending the current piece while its budget allows (totality of the order), the
  later pieces kept as single steps. So a total budget Σ_{t<T} b_t ≤ B leaves at most 4B/D + 1 pieces up to T.

  Lean 4 core plus ns/PieceAllP (cut, sum_mono).
-/
import ns.PieceAllP

namespace GreedyCut
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge PieceEnstP

theorem beq_self : ∀ n : Nat, Nat.beq n n = true
  | 0 => rfl
  | n + 1 => beq_self n

theorem beq_lt : ∀ j J : Nat, j < J → Nat.beq j J = false
  | 0, 0, h => absurd h (Nat.not_succ_le_zero 0)
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, h => absurd h (Nat.not_succ_le_zero _)
  | j + 1, J + 1, h => beq_lt j J (Nat.le_of_succ_le_succ h)

theorem beq_gt : ∀ j J : Nat, J < j → Nat.beq j J = false
  | 0, 0, h => absurd h (Nat.not_succ_le_zero 0)
  | 0, _ + 1, h => absurd h (Nat.not_succ_le_zero _)
  | _ + 1, 0, _ => rfl
  | j + 1, J + 1, h => beq_gt j J (Nat.le_of_succ_le_succ h)

/-- piece J one step longer -/
def upd (len : Nat → Nat) (J : Nat) (j : Nat) : Nat := cond (Nat.beq j J) (len J + 1) (len j)

theorem upd_lt (len : Nat → Nat) (J j : Nat) (h : j < J) : upd len J j = len j := by
  show cond (Nat.beq j J) (len J + 1) (len j) = len j
  rw [beq_lt j J h]; rfl

theorem upd_gt (len : Nat → Nat) (J j : Nat) (h : J < j) : upd len J j = len j := by
  show cond (Nat.beq j J) (len J + 1) (len j) = len j
  rw [beq_gt j J h]; rfl

theorem upd_eq (len : Nat → Nat) (J : Nat) : upd len J J = len J + 1 := by
  show cond (Nat.beq J J) (len J + 1) (len J) = len J + 1
  rw [beq_self J]; rfl

theorem cut_upd (len : Nat → Nat) (J : Nat) : ∀ j, j ≤ J → cut (upd len J) j = cut len j
  | 0, _ => rfl
  | j + 1, h => by
    show cut (upd len J) j + upd len J j = cut len j + len j
    rw [cut_upd len J j (Nat.le_of_succ_le h), upd_lt len J j h]

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K)

/-- the budget of piece j -/
def Sp (b : Nat → R) (len : Nat → Nat) (j : Nat) : R := sumN K (fun t => b (cut len j + t)) (len j)

def q4 (x : R) : R := K.add (K.add x x) (K.add x x)

/-- the invariant at time T with current piece J -/
def Inv (D : R) (b : Nat → R) (T J : Nat) (len : Nat → Nat) : Prop :=
  (∀ j, 1 ≤ len j) ∧ (∀ j, Le K O.toCone (K.add (Sp K b len j) (Sp K b len j)) D) ∧
  (∀ j, j < J → Le K O.toCone D (q4 K (Sp K b len j))) ∧ (∀ j, J < j → len j = 1) ∧
  cut len J ≤ T ∧ T < cut len (J + 1)

theorem single (D : R) (b : Nat → R) (hb : ∀ t, O.nn (b t)) (hs : ∀ t, Le K O.toCone (q4 K (b t)) D) (t : Nat) :
    Le K O.toCone (K.add (sumN K (fun i => b (t + i)) 1) (sumN K (fun i => b (t + i)) 1)) D := by
  refine le_trans' K O.toCone _ _ _ ⟨K.add (b t) (b t), O.nn_add _ _ (hb t) (hb t), ?_⟩ (hs t)
  show K.add (K.add (K.add K.zero (b (t + 0))) (K.add K.zero (b (t + 0)))) (K.add (b t) (b t)) = q4 K (b t)
  show K.add (K.add (K.add K.zero (b t)) (K.add K.zero (b t))) (K.add (b t) (b t))
    = K.add (K.add (b t) (b t)) (K.add (b t) (b t))
  lib_ring

theorem close (D S x : R) (h1 : Le K O.toCone D (K.add (K.add S x) (K.add S x))) (h2 : Le K O.toCone (q4 K x) D) :
    Le K O.toCone D (q4 K S) := by
  obtain ⟨e1, he1, E1⟩ := h1
  obtain ⟨e2, he2, E2⟩ := h2
  refine ⟨K.add (K.add e1 e1) e2, O.nn_add _ _ (O.nn_add _ _ he1 he1) he2, ?_⟩
  have t : K.add D (K.add (K.add e1 e1) e2) = K.add (K.add (K.add D e1) (K.add D e1)) (K.add e2 (K.neg D)) := by lib_ring
  rw [t, E1, ← E2]
  show K.add (K.add (K.add (K.add S x) (K.add S x)) (K.add (K.add S x) (K.add S x)))
      (K.add e2 (K.neg (K.add (K.add (K.add x x) (K.add x x)) e2)))
    = K.add (K.add S S) (K.add S S)
  lib_ring

/-- **Greedy cuts**: for every T there are lengths and a current piece satisfying the invariant. -/
theorem greedy (D : R) (b : Nat → R) (hb : ∀ t, O.nn (b t)) (hs : ∀ t, Le K O.toCone (q4 K (b t)) D) :
    ∀ T, ∃ J len, Inv K O D b T J len
  | 0 => ⟨0, fun _ => 1, fun _ => Nat.le_refl 1, fun j => single K O D b hb hs (cut (fun _ => 1) j),
      fun _ h => absurd h (Nat.not_succ_le_zero _), fun _ _ => rfl, Nat.le_refl 0, Nat.le_refl 1⟩
  | T + 1 => by
    obtain ⟨J, len, hA, hB, hC, hD, hE1, hE2⟩ := greedy D b hb hs T
    cases Nat.lt_or_ge (T + 1) (cut len (J + 1)) with
    | inl hlt => exact ⟨J, len, hA, hB, hC, hD, Nat.le_succ_of_le hE1, hlt⟩
    | inr hge =>
      -- the current piece ends at T + 1
      have heq : cut len (J + 1) = T + 1 := by
        cases Nat.eq_or_lt_of_le hge with
        | inl e => exact e
        | inr l => exact absurd (Nat.le_trans hE2 (Nat.le_of_lt_succ l)) (Nat.not_succ_le_self T)
      cases O.total (K.add (K.add (Sp K b len J) (b (cut len (J + 1)))) (K.add (Sp K b len J) (b (cut len (J + 1))))) D with
      | inl hext =>
        -- extend piece J by one step
        refine ⟨J, upd len J, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro j
          cases Nat.lt_or_ge j J with
          | inl l => rw [upd_lt len J j l]; exact hA j
          | inr g =>
            cases Nat.eq_or_lt_of_le g with
            | inl e => rw [← e, upd_eq]; exact Nat.succ_le_succ (Nat.zero_le _)
            | inr l => rw [upd_gt len J j l]; exact hA j
        · intro j
          cases Nat.lt_or_ge j J with
          | inl l =>
            have e : Sp K b (upd len J) j = Sp K b len j := by
              show sumN K (fun t => b (cut (upd len J) j + t)) (upd len J j) = sumN K (fun t => b (cut len j + t)) (len j)
              rw [cut_upd len J j (Nat.le_of_lt l), upd_lt len J j l]
            rw [e]; exact hB j
          | inr g =>
            cases Nat.eq_or_lt_of_le g with
            | inl e =>
              rw [← e]
              have e2 : Sp K b (upd len J) J = K.add (Sp K b len J) (b (cut len (J + 1))) := by
                show sumN K (fun t => b (cut (upd len J) J + t)) (upd len J J) = _
                rw [cut_upd len J J (Nat.le_refl J), upd_eq]
                rfl
              rw [e2]; exact hext
            | inr l =>
              have e : Sp K b (upd len J) j = sumN K (fun t => b (cut (upd len J) j + t)) 1 := by
                show sumN K (fun t => b (cut (upd len J) j + t)) (upd len J j) = _
                rw [upd_gt len J j l, hD j l]
              rw [e]; exact single K O D b hb hs _
        · intro j l
          have e : Sp K b (upd len J) j = Sp K b len j := by
            show sumN K (fun t => b (cut (upd len J) j + t)) (upd len J j) = sumN K (fun t => b (cut len j + t)) (len j)
            rw [cut_upd len J j (Nat.le_of_lt l), upd_lt len J j l]
          rw [e]; exact hC j l
        · intro j l; rw [upd_gt len J j l]; exact hD j l
        · rw [cut_upd len J J (Nat.le_refl J)]; exact Nat.le_succ_of_le hE1
        · show T + 1 < cut (upd len J) J + upd len J J
          rw [cut_upd len J J (Nat.le_refl J), upd_eq]
          show T + 1 < cut len (J + 1) + 1
          rw [heq]; exact Nat.lt_succ_self _
      | inr hcl =>
        -- close piece J; the current piece becomes the single step at T + 1
        refine ⟨J + 1, len, hA, hB, ?_, ?_, ?_, ?_⟩
        · intro j l
          cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l) with
          | inl e => rw [e]; exact close K O D (Sp K b len J) (b (cut len (J + 1))) hcl (hs _)
          | inr l2 => exact hC j l2
        · intro j l; exact hD j (Nat.lt_trans (Nat.lt_succ_self J) l)
        · rw [heq]; exact Nat.le_refl _
        · show T + 1 < cut len (J + 1) + len (J + 1)
          rw [heq, hD (J + 1) (Nat.lt_succ_self J)]; exact Nat.lt_succ_self _

theorem sum_split (b : Nat → R) (s : Nat) : ∀ n, sumN K b (s + n) = K.add (sumN K b s) (sumN K (fun t => b (s + t)) n)
  | 0 => by show sumN K b s = K.add (sumN K b s) K.zero; lib_ring
  | n + 1 => by
    show K.add (sumN K b (s + n)) (b (s + n)) = K.add (sumN K b s) (K.add (sumN K (fun t => b (s + t)) n) (b (s + n)))
    rw [sum_split b s n]; lib_ring

/-- **Count**: J·D ≤ 4·Σ_{t<σ_J} b_t for the closed pieces. -/
theorem count (D : R) (b : Nat → R) (len : Nat → Nat) (J : Nat)
    (hC : ∀ j, j < J → Le K O.toCone D (q4 K (Sp K b len j))) :
    ∀ j, j ≤ J → Le K O.toCone (K.mul (castN K j) D) (q4 K (sumN K b (cut len j)))
  | 0, _ => ⟨K.zero, O.nn_zero, by
      show K.add (K.mul (castN K 0) D) K.zero = q4 K K.zero
      show K.add (K.mul K.zero D) K.zero = K.add (K.add K.zero K.zero) (K.add K.zero K.zero)
      lib_ring⟩
  | j + 1, h => by
    have ih := count D b len J hC j (Nat.le_of_succ_le h)
    have s := le_add' K O.toCone _ _ _ _ ih (hC j h)
    refine le_trans' K O.toCone _ _ _ (SumGronwall.le_eq K O _ _ ?_) (le_trans' K O.toCone _ _ _ s (SumGronwall.le_eq K O _ _ ?_))
    · show K.mul (K.add K.one (castN K j)) D = _; lib_ring
    · show _ = q4 K (sumN K b (cut len j + len j))
      rw [sum_split K b (cut len j) (len j)]
      show _ = q4 K (K.add (sumN K b (cut len j)) (Sp K b len j))
      generalize sumN K b (cut len j) = X
      generalize Sp K b len j = Y
      show K.add (K.add (K.add X X) (K.add X X)) (K.add (K.add Y Y) (K.add Y Y))
        = K.add (K.add (K.add X Y) (K.add X Y)) (K.add (K.add X Y) (K.add X Y))
      lib_ring

/-- **Count up to T**: J·D ≤ 4·Σ_{t<T} b_t at the current piece J of time T. -/
theorem count_T (D : R) (b : Nat → R) (hb : ∀ t, O.nn (b t)) (T J : Nat) (len : Nat → Nat) (hI : Inv K O D b T J len) :
    Le K O.toCone (K.mul (castN K J) D) (q4 K (sumN K b T)) := by
  obtain ⟨_, _, hC, _, hE1, _⟩ := hI
  have c := count K O D b len J hC J (Nat.le_refl J)
  have m := PieceAllP.sum_mono K O b hb (cut len J) T hE1
  have m4 := le_add' K O.toCone _ _ _ _ (le_add' K O.toCone _ _ _ _ m m) (le_add' K O.toCone _ _ _ _ m m)
  exact le_trans' K O.toCone _ _ _ c m4

end Gen
end GreedyCut

#print axioms GreedyCut.beq_self
#print axioms GreedyCut.beq_lt
#print axioms GreedyCut.beq_gt
#print axioms GreedyCut.upd_lt
#print axioms GreedyCut.upd_gt
#print axioms GreedyCut.upd_eq
#print axioms GreedyCut.cut_upd
#print axioms GreedyCut.single
#print axioms GreedyCut.close
#print axioms GreedyCut.greedy
#print axioms GreedyCut.sum_split
#print axioms GreedyCut.count
#print axioms GreedyCut.count_T

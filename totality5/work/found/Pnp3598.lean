/-
  T330 piece 3598. found/Pnp3598 -- H67 route (i), step 8f-7d (path P6): membership in the code sets is a test.
  The approximate counter must decide "some x in S_qb hashes to y" without listing S_qb. For the code sets CdB of
  Pnp2807 (codes of length L of good circuits right on the pairs qb), membership is the Boolean test memCd: the length
  is L, the circuit is good, and it is right on qb (inCd_mem, mem_inCd). With cnt_pos and pos_cnt, a positive count
  over a list is the same as a member passing the test, so N m S s y <> 0 becomes an existential over strings.
    * cnt_pos, pos_cnt, mem_of_inL, memCd, inCd_mem, mem_inCd.
  CIC dependence: none.
-/
import found.Pnp2807
import found.Pnp2668
import found.Pnp2643
import found.Pnp193
namespace Found.Pnp3598
set_option autoImplicit false
open Found.Owf1 (count)
open Found.Pnp8 (allBits InL)

theorem cnt_pos (g : List Bool -> Bool) : forall A : List (List Bool), 0 < count g A ->
    Exists fun x => InL x A /\ g x = true
  | [], h => absurd h (Nat.lt_irrefl 0)
  | x :: A, h => by
    cases hx : g x with
    | true => exact ⟨x, Or.inl rfl, hx⟩
    | false =>
      have h' : 0 < count g A := by
        have e : count g (x :: A) = count g A := by
          show count g A + (match g x with | true => 1 | false => 0) = count g A
          rw [hx]; rfl
        rw [← e]; exact h
      match cnt_pos g A h' with
      | ⟨y, hy, hg⟩ => exact ⟨y, Or.inr hy, hg⟩

theorem pos_cnt (g : List Bool -> Bool) : forall (A : List (List Bool)) (x : List Bool), InL x A -> g x = true ->
    0 < count g A
  | y :: A, x, Or.inl e, hx => by
    show 0 < count g A + (match g y with | true => 1 | false => 0)
    rw [← e, hx]; exact Nat.succ_pos _
  | y :: A, x, Or.inr h, hx => by
    show 0 < count g A + (match g y with | true => 1 | false => 0)
    exact Nat.lt_of_lt_of_le (pos_cnt g A x h hx) (Nat.le_add_right _ _)

theorem mem_of_inL (p : List Bool) : forall A : List (List Bool), InL p A -> List.Mem p A
  | q :: _, Or.inl e => by rw [e]; exact List.Mem.head _
  | _ :: A, Or.inr h => List.Mem.tail _ (mem_of_inL p A h)

/-- the membership test of the code set of qb. -/
def memCd (n s L : Nat) (qb : Prod (Prod (List (List Bool)) (List Bool)) (List Bool)) (w : List Bool) : Bool :=
  Nat.beq w.length L && Found.Pnp2665.goodB n s (Found.Pnp2665.toV L w) &&
    Found.Pnp2803.rightB (qb.1.1 ++ [qb.1.2]) qb.2 (Found.Pnp2665.toV L w)

theorem inCd_mem (n s L : Nat) (qb : Prod (Prod (List (List Bool)) (List Bool)) (List Bool)) (w : List Bool)
    (h : InL w (Found.Pnp2807.CdB n s L qb)) : memCd n s L qb w = true := by
  have m1 := Found.Pnp2607.mem_filt _ _ w (mem_of_inL w _ h)
  have m2 := Found.Pnp2607.mem_filt _ _ w m1.1
  have hl : w.length = L := Found.Pnp8.allBits_len L w (Found.Pnp193.inL_of_mem w _ m2.1)
  show (Nat.beq w.length L && Found.Pnp2665.goodB n s (Found.Pnp2665.toV L w) &&
    Found.Pnp2803.rightB (qb.1.1 ++ [qb.1.2]) qb.2 (Found.Pnp2665.toV L w)) = true
  rw [hl, Found.Pnp2643.beq_self, m2.2, m1.2]
  rfl

theorem mem_inCd (n s L : Nat) (qb : Prod (Prod (List (List Bool)) (List Bool)) (List Bool)) (w : List Bool)
    (h : memCd n s L qb w = true) : InL w (Found.Pnp2807.CdB n s L qb) := by
  have hl : w.length = L := by
    cases e : Nat.beq w.length L with
    | true => exact Nat.eq_of_beq_eq_true e
    | false =>
      have h' : memCd n s L qb w = false := by
        show (Nat.beq w.length L && _ && _) = false
        rw [e]; rfl
      rw [h'] at h; exact Bool.noConfusion h
  have hg : Found.Pnp2665.goodB n s (Found.Pnp2665.toV L w) = true := by
    cases e : Found.Pnp2665.goodB n s (Found.Pnp2665.toV L w) with
    | true => rfl
    | false =>
      have h' : memCd n s L qb w = false := by
        show (Nat.beq w.length L && Found.Pnp2665.goodB n s (Found.Pnp2665.toV L w) && _) = false
        rw [e]; cases Nat.beq w.length L <;> rfl
      rw [h'] at h; exact Bool.noConfusion h
  have hr : Found.Pnp2803.rightB (qb.1.1 ++ [qb.1.2]) qb.2 (Found.Pnp2665.toV L w) = true := by
    cases e : Found.Pnp2803.rightB (qb.1.1 ++ [qb.1.2]) qb.2 (Found.Pnp2665.toV L w) with
    | true => rfl
    | false =>
      have h' : memCd n s L qb w = false := by
        show (_ && Found.Pnp2803.rightB (qb.1.1 ++ [qb.1.2]) qb.2 (Found.Pnp2665.toV L w)) = false
        rw [e]; cases (Nat.beq w.length L && Found.Pnp2665.goodB n s (Found.Pnp2665.toV L w)) <;> rfl
      rw [h'] at h; exact Bool.noConfusion h
  exact Found.Pnp193.inL_of_mem w _
    (Found.Pnp2607.filt_mem _ _ w (Found.Pnp2607.filt_mem _ _ w (Found.Pnp2668.mem_allBits L w hl) hg) hr)

end Found.Pnp3598

#print axioms Found.Pnp3598.cnt_pos
#print axioms Found.Pnp3598.pos_cnt
#print axioms Found.Pnp3598.mem_of_inL
#print axioms Found.Pnp3598.inCd_mem
#print axioms Found.Pnp3598.mem_inCd

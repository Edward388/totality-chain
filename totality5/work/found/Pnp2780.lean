/-
  T330 piece 2780. found/Pnp2780 -- W53s attack (b2), step b2-5: some block is touched by few gates.
  Split the inputs m, ..., m (q + 1) - 1 into q blocks of m inputs, block t starting at m + m t. A gate touches a
  block only if it has a nonzero coefficient there, so the number of blocks it touches is at most its fan-in nz on
  m, ..., m (q + 1) - 1 (touch_le, nz_blocks). Summing over the gates, the total number of (block, gate) touches is
  at most the total fan-in FAN (touches_le). So if q (B + 1) > FAN, some block is touched by at most B gates
  (few_block); with cntW_any of Pnp2778 the list on m + j inputs (m (q + 1) <= m + j) has a count-keeping input with
  a zero whenever CntW m B (cntW_fan).
    * touch, gsum, liveCnt, live_touch, nz, sum_add, sum_split, dead_nz, touch_le, nz_blocks, gsum_sumF, sum_mono,
      gsum_mono, touches_le, few_block, cntW_fan.
  CIC dependence: none.
-/
import found.Pnp2778
namespace Found.Pnp2780
set_option autoImplicit false
open LibMod (md)
open Found.Pnp2579 (Gate)
open Found.Pnp2589 (cnt)
open Found.Pnp2678 (Per)
open Found.Pnp2770 (CntW)
open Found.Pnp2772 (deadB liveL)
open Found.Pnp2776 (sumF)
open Found.Pnp2778 (shG)

/-- One when the gate touches the block of m inputs starting at s. -/
def touch (s m : Nat) (g : Gate) : Nat := cond (deadB (fun k => g.1 (s + k)) m) 0 1

def gsum (h : Gate -> Nat) : List Gate -> Nat
  | [] => 0
  | g :: gs => h g + gsum h gs

def liveCnt (s m : Nat) (gs : List Gate) : Nat := (liveL m (gs.map (shG s))).length

theorem live_touch (s m : Nat) : forall gs : List Gate, liveCnt s m gs = gsum (touch s m) gs
  | [] => rfl
  | g :: gs => by
    show (cond (deadB (fun k => g.1 (s + k)) m) (liveL m (gs.map (shG s))) (shG s g :: liveL m (gs.map (shG s)))).length =
      cond (deadB (fun k => g.1 (s + k)) m) 0 1 + gsum (touch s m) gs
    rw [<- live_touch s m gs]
    cases deadB (fun k => g.1 (s + k)) m with
    | true => exact (Nat.zero_add _).symm
    | false => exact Nat.add_comm _ _

/-- The fan-in of a gate on the m inputs starting at s. -/
def nz (a : Nat -> Nat) (s m : Nat) : Nat := sumF (fun k => cond (Nat.beq (a (s + k)) 0) 0 1) m

theorem sum_add (u v : Nat -> Nat) : forall q, sumF (fun t => u t + v t) q = sumF u q + sumF v q
  | 0 => rfl
  | q + 1 => by
    show sumF (fun t => u t + v t) q + (u q + v q) = sumF u q + u q + (sumF v q + v q)
    rw [sum_add u v q]
    generalize sumF u q = a
    generalize sumF v q = b
    generalize u q = c
    generalize v q = d
    lib_nat

theorem sum_split (t : Nat -> Nat) (m1 : Nat) : forall m2, sumF t (m1 + m2) = sumF t m1 + sumF (fun k => t (m1 + k)) m2
  | 0 => rfl
  | m2 + 1 => by
    show sumF t (m1 + m2) + t (m1 + m2) = sumF t m1 + (sumF (fun k => t (m1 + k)) m2 + t (m1 + m2))
    rw [sum_split t m1 m2, Nat.add_assoc]

theorem dead_nz (a : Nat -> Nat) (s : Nat) : forall m, deadB (fun k => a (s + k)) m = false -> 1 ≤ nz a s m
  | 0, h => Bool.noConfusion h
  | m + 1, h => by
    show 1 ≤ nz a s m + cond (Nat.beq (a (s + m)) 0) 0 1
    cases hb : Nat.beq (a (s + m)) 0 with
    | false => exact Nat.le_add_left 1 _
    | true =>
      have hd : deadB (fun k => a (s + k)) m = false := by
        cases e : deadB (fun k => a (s + k)) m with
        | false => rfl
        | true =>
          have h' : (deadB (fun k => a (s + k)) m && Nat.beq (a (s + m)) 0) = false := h
          rw [e, hb] at h'
          exact Bool.noConfusion h'
      exact Nat.le_trans (dead_nz a s m hd) (Nat.le_add_right _ _)

theorem touch_le (s m : Nat) (g : Gate) : touch s m g ≤ nz g.1 s m := by
  unfold touch
  cases h : deadB (fun k => g.1 (s + k)) m with
  | true => exact Nat.zero_le _
  | false => exact dead_nz g.1 s m h

/-- **The blocks together see at most the fan-in.** -/
theorem nz_blocks (a : Nat -> Nat) (m : Nat) : forall q, sumF (fun t => nz a (m + m * t) m) q = nz a m (m * q)
  | 0 => rfl
  | q + 1 => by
    show sumF (fun t => nz a (m + m * t) m) q + nz a (m + m * q) m = nz a m (m * q + m)
    rw [nz_blocks a m q]
    unfold nz
    rw [sum_split _ (m * q) m]
    exact congrArg (_ + ·) (Found.Pnp2776.sum_congr _ _ m (fun k _ => by
      show cond (Nat.beq (a (m + m * q + k)) 0) 0 1 = cond (Nat.beq (a (m + (m * q + k))) 0) 0 1
      rw [Nat.add_assoc]))

theorem gsum_sumF (q : Nat) (u : Nat -> Gate -> Nat) : forall gs : List Gate,
    sumF (fun t => gsum (u t) gs) q = gsum (fun g => sumF (fun t => u t g) q) gs
  | [] => by
    show sumF (fun _ => 0) q = 0
    induction q with
    | zero => rfl
    | succ q ih => show sumF (fun _ => 0) q + 0 = 0; rw [ih]
  | g :: gs => by
    show sumF (fun t => u t g + gsum (u t) gs) q = sumF (fun t => u t g) q + gsum (fun g => sumF (fun t => u t g) q) gs
    rw [sum_add, gsum_sumF q u gs]

theorem sum_mono (u v : Nat -> Nat) : forall q, (forall t, t < q -> u t ≤ v t) -> sumF u q ≤ sumF v q
  | 0, _ => Nat.le_refl 0
  | q + 1, h => Nat.add_le_add (sum_mono u v q (fun t ht => h t (Nat.lt_succ_of_lt ht))) (h q (Nat.lt_succ_self q))

theorem gsum_mono (u v : Gate -> Nat) : forall gs : List Gate, (forall g, u g ≤ v g) -> gsum u gs ≤ gsum v gs
  | [], _ => Nat.le_refl 0
  | g :: gs, h => Nat.add_le_add (h g) (gsum_mono u v gs h)

/-- **All touches are at most the total fan-in.** -/
theorem touches_le (m q : Nat) (gs : List Gate) :
    sumF (fun t => liveCnt (m + m * t) m gs) q ≤ gsum (fun g => nz g.1 m (m * q)) gs := by
  have e : sumF (fun t => liveCnt (m + m * t) m gs) q = sumF (fun t => gsum (touch (m + m * t) m) gs) q :=
    Found.Pnp2776.sum_congr _ _ q (fun t _ => live_touch _ m gs)
  rw [e, gsum_sumF q (fun t => touch (m + m * t) m) gs]
  apply gsum_mono
  intro g
  rw [<- nz_blocks g.1 m q]
  exact sum_mono _ _ q (fun t _ => touch_le _ m g)

/-- **Some block is touched by few gates.** -/
theorem few_block (B : Nat) (u : Nat -> Nat) : forall q,
    (Exists fun t => t < q /\ u t ≤ B) \/ q * (B + 1) ≤ sumF u q
  | 0 => .inr (Nat.le_of_eq (Nat.zero_mul _))
  | q + 1 => by
    cases few_block B u q with
    | inl h => obtain ⟨t, ht, hu⟩ := h; exact .inl ⟨t, Nat.lt_succ_of_lt ht, hu⟩
    | inr h =>
      cases Nat.lt_or_ge B (u q) with
      | inl hb =>
        refine .inr ?_
        rw [Nat.succ_mul]
        exact Nat.add_le_add h hb
      | inr hb => exact .inl ⟨q, Nat.lt_succ_self q, hb⟩

/-- **Few total fan-in leaves a count-keeping input with a zero.** -/
theorem cntW_fan (m j B q : Nat) (h : CntW m B) (hq : m * (q + 1) ≤ m + j) (gs : List Gate) (hp : Per gs)
    (hF : gsum (fun g => nz g.1 m (m * q)) gs < q * (B + 1)) :
    Exists fun x : Nat -> Bool => Exists fun i => i < m + j /\ x i = false /\
      md 2 (cnt (m + j) x gs) = md 2 (cnt (m + j) (fun _ => true) gs) /\
      md 3 (cnt (m + j) x gs) = md 3 (cnt (m + j) (fun _ => true) gs) := by
  cases few_block B (fun t => liveCnt (m + m * t) m gs) q with
  | inr hs => exact absurd (Nat.lt_of_le_of_lt (Nat.le_trans hs (touches_le m q gs)) hF) (Nat.lt_irrefl _)
  | inl ht =>
    obtain ⟨t, htq, hl⟩ := ht
    have hs : m ≤ m + m * t := Nat.le_add_right m _
    have hn : m + m * t + m ≤ m + j := by
      refine Nat.le_trans ?_ hq
      show m + m * t + m ≤ m * q + m
      exact Nat.add_le_add_right (by
        show m + m * t ≤ m * q
        rw [Nat.add_comm, <- Nat.mul_succ]
        exact Nat.mul_le_mul_left m htq) m
    exact Found.Pnp2778.cntW_any m j B (m + m * t) h hs hn gs hp hl

end Found.Pnp2780

#print axioms Found.Pnp2780.live_touch
#print axioms Found.Pnp2780.sum_add
#print axioms Found.Pnp2780.sum_split
#print axioms Found.Pnp2780.dead_nz
#print axioms Found.Pnp2780.touch_le
#print axioms Found.Pnp2780.nz_blocks
#print axioms Found.Pnp2780.gsum_sumF
#print axioms Found.Pnp2780.sum_mono
#print axioms Found.Pnp2780.gsum_mono
#print axioms Found.Pnp2780.touches_le
#print axioms Found.Pnp2780.few_block
#print axioms Found.Pnp2780.cntW_fan

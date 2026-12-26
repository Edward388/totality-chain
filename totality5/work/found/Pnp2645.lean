/-
  T330 piece 2645. found/Pnp2645 -- W53s attack (l), step l2: zero-sum blocks as functions, window by window.
  pick t g n is the subset returned by the finite search of Pnp2643 (empty if the search fails), so it is a function
  and no choice principle is needed. For n >= 10 (t + 1) it is a nonempty zero-sum subset (pick_ok). For a list as of
  coefficient functions (the large-support gates) and window width W = 10 (|as| + 1), the window starting at o has
  the selector blk as o, nonempty and with every coefficient sum 0 mod 6 (blk_ok).
    * pick, pick_ok, colW, blk, blk_ok.
  CIC dependence: none.
-/
import found.Pnp2644
namespace Found.Pnp2645
set_option autoImplicit false
open LibMod (md)
open Found.Pnp2557 (zz)
open Found.Pnp2558 (ss ZSF ss_congr)
open Found.Pnp2643 (testZ findL sets)

/-- The subset found by the search (empty if none). -/
def pick (t : Nat) (g : Nat -> Nat -> Nat) (n : Nat) : Nat -> Bool :=
  match findL (testZ (t + 1) g n) (sets n) with
  | some s => s
  | none => fun _ => false

/-- **The search succeeds on n >= 10 (t + 1) columns.** -/
theorem pick_ok (t : Nat) (g : Nat -> Nat -> Nat) (n : Nat) (hn : 10 * (t + 1) ≤ n) :
    zz (t + 1) (ss g (pick t g n) n) = 1 /\ (Exists fun j => j < n /\ pick t g n j = true) := by
  unfold pick
  cases e : findL (testZ (t + 1) g n) (sets n) with
  | some s =>
    have h := Found.Pnp2643.findL_some _ _ s e
    have h2 : (Nat.beq (zz (t + 1) (ss g s n)) 1 && Found.Pnp2643.anyB s n) = true := h
    cases e1 : Nat.beq (zz (t + 1) (ss g s n)) 1 with
    | false => rw [e1] at h2; cases h2
    | true =>
      rw [e1] at h2
      exact ⟨Nat.eq_of_beq_eq_true e1, Found.Pnp2643.anyB_ex s n h2⟩
  | none =>
    apply False.elim
    obtain ⟨s, hz, j, hj, hs⟩ := Found.Pnp2643.zs_exists t g n hn
    obtain ⟨s', hm, ha⟩ := Found.Pnp2643.sets_cover s n
    have hf := Found.Pnp2643.findL_none _ _ e s' hm
    have hzz : zz (t + 1) (ss g s' n) = 1 := by
      rw [Found.Pnp2558.zz_congr (t + 1) (ss g s' n) (ss g s n) (ss_congr g s' s n ha)]; exact hz
    have han : Found.Pnp2643.anyB s' n = true := by
      rw [Found.Pnp2643.anyB_congr s' s n ha]; exact Found.Pnp2643.anyB_true s n j hj hs
    have ht : testZ (t + 1) g n s' = true := by
      show (Nat.beq (zz (t + 1) (ss g s' n)) 1 && Found.Pnp2643.anyB s' n) = true
      rw [hzz, han]; rfl
    rw [hf] at ht; cases ht

/-- Column j of the window at o: coordinate i is the coefficient of form i at o + j. -/
def colW (as : List (Nat -> Nat)) (o : Nat) (j i : Nat) : Nat := Found.Pnp2560.getI as i (o + j)

/-- The block selector of the window at o. -/
def blk (as : List (Nat -> Nat)) (o : Nat) : Nat -> Bool := pick as.length (colW as o) (10 * (as.length + 1))

/-- **Each window has a nonempty block on which every listed form sums to 0 mod 6.** -/
theorem blk_ok (as : List (Nat -> Nat)) (o : Nat) :
    (forall i, i < as.length + 1 -> md 6 (ss (colW as o) (blk as o) (10 * (as.length + 1)) i) = 0) /\
    (Exists fun j => j < 10 * (as.length + 1) /\ blk as o j = true) := by
  have h := pick_ok as.length (colW as o) (10 * (as.length + 1)) (Nat.le_refl _)
  exact ⟨Found.Pnp2560.zz_one (as.length + 1) _ h.1, h.2⟩

end Found.Pnp2645

#print axioms Found.Pnp2645.pick_ok
#print axioms Found.Pnp2645.blk_ok

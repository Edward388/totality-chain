import lib.acc.AccSumGrow
/-
  lib/acc/AccSumMask.lean — T46 shared library, P vs NP cell 5' (round 353, wall W58: linear D5, piece G3a).
  Mask witnesses for the subset-sum lists of AccSumGrow. evalM s vs m is the state of a 0/1 mask m over the vectors
  vs; every element of sig s vs is evalM of a mask of the same length (sig_mask). Coordinates: the i-th vector entry of
  evalM is (Σ_{j : m_j} v_j[i]) mod 6 (nth_eval) and the Z_5 part is (#true m) mod 5 (snd_eval). Hence (two_masks):
  if 6^(L+s) < 7^L there are masks m1, m2 with Σ_{m1} v[i] ≡ Σ_{m2} v[i] (mod 6) for every i < s and
  #m1 ≢ #m2 (mod 5).
    nthN, evalM, val_eval, sig_mask, allL, allL_true, allL_false, pinjB, pair_of, nth_addR, sumM, cntM, nth_eval,
    snd_eval, two_masks
  Lean 4 core only, proofs by hand, no axioms.
-/
namespace LibAccSumMask
open LibMod
open LibPoly (Dist)
open LibAccGrowth (memE memE_mem)
open LibAccSumSt (rot hdN tlN addR tau AllLt St PInj)
open LibAccSumGrow (nxt Val val_tau zeros val_zeros sig sig_noninj)

def nthN : List Nat → Nat → Nat
  | [], _ => 0
  | a :: _, 0 => a
  | _ :: x, i + 1 => nthN x i

/-- the state of the mask m over the vectors vs. -/
def evalM (s : Nat) : List (List Nat) → List Bool → St
  | [], _ => (zeros s, 0)
  | _ :: vs, [] => evalM s vs []
  | v :: vs, b :: m => cond b (tau v (evalM s vs m)) (evalM s vs m)

theorem val_eval (s : Nat) : ∀ (vs : List (List Nat)) (m : List Bool), Val s (evalM s vs m)
  | [], _ => ⟨(val_zeros s).1, (val_zeros s).2, Nat.succ_pos 4⟩
  | _ :: vs, [] => val_eval s vs []
  | v :: vs, b :: m => by
    show Val s (cond b (tau v (evalM s vs m)) (evalM s vs m))
    cases b
    · exact val_eval s vs m
    · exact val_tau s v _ (val_eval s vs m)

/-- **Every subset-sum state is the state of a mask.** -/
theorem sig_mask (s : Nat) : ∀ (vs : List (List Nat)) (q : St), q ∈ sig s vs →
    ∃ m : List Bool, m.length = vs.length ∧ q = evalM s vs m
  | [], _, .head _ => ⟨[], rfl, rfl⟩
  | v :: vs, q, h => by
    apply LibAccSumGrow.dist_app.mem_app_split (sig s vs) _ q h
    · intro hq
      match sig_mask s vs q hq with
      | ⟨m, hm, e⟩ => exact ⟨false :: m, by show m.length + 1 = vs.length + 1; rw [hm], e⟩
    · intro hq
      match LibDist.mem_map' (LibDist.mem_filt hq).1 with
      | ⟨q', hq', e⟩ =>
        match sig_mask s vs q' hq' with
        | ⟨m, hm, e'⟩ => exact ⟨true :: m, by show m.length + 1 = vs.length + 1; rw [hm], by rw [e, e']; rfl⟩

/-- f holds on every element. -/
def allL (f : St → Bool) : List St → Bool
  | [] => true
  | a :: l => f a && allL f l

theorem allL_true (f : St → Bool) : ∀ l, allL f l = true → ∀ a, a ∈ l → f a = true
  | [], _, _, h => nomatch h
  | b :: l, h, a, ha => by
    have h' : (f b && allL f l) = true := h
    cases q : f b
    · rw [q] at h'; exact absurd (show false = true from h') (by decide)
    · rw [q] at h'
      cases ha with
      | head => exact q
      | tail _ ha => exact allL_true f l h' a ha

theorem allL_false (f : St → Bool) : ∀ l, allL f l = false → ∃ a, a ∈ l ∧ f a = false
  | [], h => nomatch h
  | b :: l, h => by
    cases q : f b
    · exact ⟨b, List.Mem.head l, q⟩
    · have h' : (f b && allL f l) = false := h
      rw [q] at h'
      match allL_false f l h' with
      | ⟨a, ha, fa⟩ => exact ⟨a, List.Mem.tail b ha, fa⟩

/-- Boolean projection-injectivity check. -/
def pinjB (l : List St) : Bool := allL (fun a => allL (fun b => !(decide (a.1 = b.1)) || decide (a = b)) l) l

theorem pair_of (l : List St) (hn : ¬ PInj l) : ∃ a b, a ∈ l ∧ b ∈ l ∧ a.1 = b.1 ∧ a ≠ b := by
  cases q : pinjB l
  · match allL_false _ l q with
    | ⟨a, ha, fa⟩ =>
      match allL_false _ l fa with
      | ⟨b, hb, fb⟩ =>
        refine ⟨a, b, ha, hb, ?_, ?_⟩
        · cases e : decide (a.1 = b.1)
          · rw [e] at fb; exact absurd (show true = false from fb) (by decide)
          · exact of_decide_eq_true e
        · intro e
          rw [e] at fb
          have t : decide (b = b) = true := decide_eq_true rfl
          rw [t] at fb
          revert fb
          cases decide (b.1 = b.1) <;> intro fb <;> exact absurd (show true = false from fb) (by decide)
  · exfalso
    apply hn
    intro a b ha hb e
    have t := allL_true _ l (allL_true _ l q a ha) b hb
    rw [decide_eq_true e] at t
    exact of_decide_eq_true t

theorem nth_addR : ∀ (v x : List Nat) (i : Nat), AllLt 6 x → i < x.length →
    nthN (addR v x) i = md 6 (nthN x i + nthN v i)
  | _, [], i, _, h => absurd h (Nat.not_lt_zero i)
  | v, a :: x, 0, hx, _ => by
    show rot 6 (hdN v) a = md 6 (a + nthN v 0)
    have e : nthN v 0 = hdN v := by cases v <;> rfl
    rw [e]; unfold rot; rw [Nat.ble_eq_true_of_le hx.1]; rfl
  | v, a :: x, i + 1, hx, h => by
    show nthN (addR (tlN v) x) i = md 6 (nthN x i + nthN v (i + 1))
    have e : nthN v (i + 1) = nthN (tlN v) i := by cases v <;> rfl
    rw [e]
    exact nth_addR (tlN v) x i hx.2 (Nat.lt_of_succ_lt_succ h)

/-- Σ_{j : m_j} v_j[i]. -/
def sumM (i : Nat) : List (List Nat) → List Bool → Nat
  | [], _ => 0
  | _ :: vs, [] => sumM i vs []
  | v :: vs, b :: m => cond b (nthN v i) 0 + sumM i vs m

/-- #true. -/
def cntM : List Bool → Nat
  | [] => 0
  | b :: m => cond b 1 0 + cntM m

theorem allLt_nth : ∀ (x : List Nat) (i : Nat), AllLt 6 x → i < x.length → nthN x i < 6
  | [], i, _, h => absurd h (Nat.not_lt_zero i)
  | _ :: _, 0, hx, _ => hx.1
  | _ :: x, i + 1, hx, h => allLt_nth x i hx.2 (Nat.lt_of_succ_lt_succ h)

theorem nth_zeros : ∀ s i, nthN (zeros s) i = 0
  | 0, _ => rfl
  | _ + 1, 0 => rfl
  | s + 1, i + 1 => nth_zeros s i

/-- **The i-th entry is the mask sum mod 6.** -/
theorem nth_eval (s i : Nat) (hi : i < s) : ∀ (vs : List (List Nat)) (m : List Bool),
    nthN (evalM s vs m).1 i = md 6 (sumM i vs m)
  | [], _ => by show nthN (zeros s) i = md 6 0; rw [nth_zeros]; rfl
  | _ :: vs, [] => nth_eval s i hi vs []
  | v :: vs, b :: m => by
    have ih := nth_eval s i hi vs m
    have va := val_eval s vs m
    show nthN (cond b (tau v (evalM s vs m)) (evalM s vs m)).1 i = md 6 (cond b (nthN v i) 0 + sumM i vs m)
    cases b
    · show nthN (evalM s vs m).1 i = md 6 (0 + sumM i vs m)
      rw [Nat.zero_add, ih]
    · show nthN (addR v (evalM s vs m).1) i = md 6 (nthN v i + sumM i vs m)
      rw [nth_addR v _ i va.1 (by rw [va.2.1]; exact hi), ih, md_add_l (by decide : 0 < 6), Nat.add_comm]

/-- **The Z_5 part is the count mod 5.** -/
theorem snd_eval (s : Nat) : ∀ (vs : List (List Nat)) (m : List Bool), m.length = vs.length →
    (evalM s vs m).2 = md 5 (cntM m)
  | [], [], _ => rfl
  | [], _ :: _, h => nomatch h
  | _ :: _, [], h => nomatch h
  | v :: vs, b :: m, h => by
    have ih := snd_eval s vs m (Nat.succ.inj h)
    show (cond b (tau v (evalM s vs m)) (evalM s vs m)).2 = md 5 (cond b 1 0 + cntM m)
    cases b
    · show (evalM s vs m).2 = md 5 (0 + cntM m)
      rw [Nat.zero_add, ih]
    · show rot 5 1 (evalM s vs m).2 = md 5 (1 + cntM m)
      rw [ih, LibAccSumSt.rot_md 4]
      show md 5 (cntM m + 1) = md 5 (1 + cntM m)
      rw [Nat.add_comm (cntM m) 1]

/-- **Two masks with equal sums mod 6 in every coordinate and counts different mod 5.** -/
theorem two_masks (s : Nat) (vs : List (List Nat)) (h : 6 ^ vs.length * 6 ^ s < 7 ^ vs.length) :
    ∃ m1 m2 : List Bool, m1.length = vs.length ∧ m2.length = vs.length ∧
      (∀ i, i < s → md 6 (sumM i vs m1) = md 6 (sumM i vs m2)) ∧ md 5 (cntM m1) ≠ md 5 (cntM m2) := by
  match pair_of (sig s vs) (sig_noninj s vs h) with
  | ⟨a, b, ha, hb, e1, ne⟩ =>
    match sig_mask s vs a ha, sig_mask s vs b hb with
    | ⟨m1, l1, ea⟩, ⟨m2, l2, eb⟩ =>
      refine ⟨m1, m2, l1, l2, fun i hi => ?_, fun e => ne ?_⟩
      · rw [← nth_eval s i hi vs m1, ← nth_eval s i hi vs m2, ← ea, ← eb, e1]
      · have z1 : a.2 = md 5 (cntM m1) := (congrArg Prod.snd ea).trans (snd_eval s vs m1 l1)
        have z2 : b.2 = md 5 (cntM m2) := (congrArg Prod.snd eb).trans (snd_eval s vs m2 l2)
        exact Prod.ext e1 (z1.trans (e.trans z2.symm))

end LibAccSumMask

#print axioms LibAccSumMask.val_eval
#print axioms LibAccSumMask.sig_mask
#print axioms LibAccSumMask.allL_true
#print axioms LibAccSumMask.allL_false
#print axioms LibAccSumMask.pair_of
#print axioms LibAccSumMask.nth_addR
#print axioms LibAccSumMask.allLt_nth
#print axioms LibAccSumMask.nth_zeros
#print axioms LibAccSumMask.nth_eval
#print axioms LibAccSumMask.snd_eval
#print axioms LibAccSumMask.two_masks

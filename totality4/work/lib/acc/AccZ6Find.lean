/-
  lib/acc/AccZ6Find.lean — T46 shared library, P vs NP cell 5' (round 1283, linear jzs ladder L5a).
  chk: a Boolean test at all points of Z_6^k; chk_false gives an explicit failing point (no excluded middle).
  bad_point: if 2 * 6^k * 15^N < 16^N, an explicit point of Z_6^k has nonzero subset counts in size classes 0 and 2
  (or 1 and 3) mod 4, via zs_linB (the counting bound with the check in place of NoGood).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccZ6Low
namespace LibAccZ6Find
open LibAccZ6Sum (sumV s6 cons sumV_congr)
open LibAccZ6Sos (NN nn_add nn_cmul nn_sq nn_sumV nn_of_mul sumV_add sumV_sub sumV_cmul cv)
open LibAccZ6Dp (A nrm)
open LibAccZ6Iter (nrm_iter)
open LibAccZ6Low (Q tot A_Q pt_id tot_sum cauchy fin_id1 fin_id2)

/-- Check a Boolean test at every point of Z_6^k (digits built by cons from zero). -/
def chk : Nat → ((Nat → Nat) → Bool) → Bool
  | 0, f => f (fun _ => 0)
  | k + 1, f => chk k (fun u => f (cons 0 u)) && chk k (fun u => f (cons 1 u)) && chk k (fun u => f (cons 2 u)) &&
      chk k (fun u => f (cons 3 u)) && chk k (fun u => f (cons 4 u)) && chk k (fun u => f (cons 5 u))

theorem and_l {a b : Bool} (h : (a && b) = true) : a = true := by cases a <;> cases b <;> first | rfl | exact absurd h (by decide)
theorem and_r {a b : Bool} (h : (a && b) = true) : b = true := by cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

theorem nn_chk : ∀ (k : Nat) (g : (Nat → Nat) → Bool) (f : (Nat → Nat) → Int), chk k g = true →
    (∀ u, g u = true → NN (f u)) → NN (sumV k f)
  | 0, _, _, hc, h => h _ hc
  | k + 1, g, f, hc, h => by
    have h5 := and_r hc
    have h4 := and_r (and_l hc)
    have h3 := and_r (and_l (and_l hc))
    have h2 := and_r (and_l (and_l (and_l hc)))
    have h1 := and_r (and_l (and_l (and_l (and_l hc))))
    have h0 := and_l (and_l (and_l (and_l (and_l hc))))
    show NN (sumV k (fun u => f (cons 0 u)) + sumV k (fun u => f (cons 1 u)) + sumV k (fun u => f (cons 2 u)) +
      sumV k (fun u => f (cons 3 u)) + sumV k (fun u => f (cons 4 u)) + sumV k (fun u => f (cons 5 u)))
    exact nn_add (nn_add (nn_add (nn_add (nn_add (nn_chk k _ _ h0 (fun u hu => h _ hu)) (nn_chk k _ _ h1 (fun u hu => h _ hu)))
      (nn_chk k _ _ h2 (fun u hu => h _ hu))) (nn_chk k _ _ h3 (fun u hu => h _ hu))) (nn_chk k _ _ h4 (fun u hu => h _ hu)))
      (nn_chk k _ _ h5 (fun u hu => h _ hu))

/-- Digits below 6 beyond the zero tail. -/
def Bd6 (u : Nat → Nat) : Prop := ∀ t, u t < 6

theorem bd6_cons (d : Nat) (hd : d < 6) (u : Nat → Nat) (hu : Bd6 u) : Bd6 (cons d u) := fun t => by
  cases t with
  | zero => exact hd
  | succ t => exact hu t

/-- A failing check has an explicit failing point with digits below 6. -/
theorem chk_false : ∀ (k : Nat) (g : (Nat → Nat) → Bool), chk k g = false → ∃ u, Bd6 u ∧ g u = false
  | 0, g, h => ⟨fun _ => 0, fun _ => LibAccZ6Sum.six_pos, h⟩
  | k + 1, g, h => by
    have pick : ∀ d, d < 6 → chk k (fun u => g (cons d u)) = false → ∃ u, Bd6 u ∧ g u = false := fun d hd hf => by
      obtain ⟨u, hu, hg⟩ := chk_false k _ hf
      exact ⟨cons d u, bd6_cons d hd u hu, hg⟩
    revert h
    show (chk k (fun u => g (cons 0 u)) && chk k (fun u => g (cons 1 u)) && chk k (fun u => g (cons 2 u)) &&
      chk k (fun u => g (cons 3 u)) && chk k (fun u => g (cons 4 u)) && chk k (fun u => g (cons 5 u))) = false → _
    cases e0 : chk k (fun u => g (cons 0 u))
    · intro _; exact pick 0 (by decide) e0
    cases e1 : chk k (fun u => g (cons 1 u))
    · intro _; exact pick 1 (by decide) e1
    cases e2 : chk k (fun u => g (cons 2 u))
    · intro _; exact pick 2 (by decide) e2
    cases e3 : chk k (fun u => g (cons 3 u))
    · intro _; exact pick 3 (by decide) e3
    cases e4 : chk k (fun u => g (cons 4 u))
    · intro _; exact pick 4 (by decide) e4
    cases e5 : chk k (fun u => g (cons 5 u))
    · intro _; exact pick 5 (by decide) e5
    intro h; exact absurd h (by decide)

/-- The no-good-pair test at one point. -/
def good (k : Nat) (v : Nat → Nat → Nat) (N : Nat) (u : Nat → Nat) : Bool :=
  decide ((Q k v N u).1 * (Q k v N u).2.2.1 = 0) && decide ((Q k v N u).2.1 * (Q k v N u).2.2.2 = 0)

theorem pt_boundB (k : Nat) (v : Nat → Nat → Nat) (N : Nat) (u : Nat → Nat) (hg : good k v N u = true) :
    NN (2 * ((A k v N u).1 * (A k v N u).1 + (A k v N u).2 * (A k v N u).2) - tot (Q k v N u) * tot (Q k v N u)) := by
  have e1 : (Q k v N u).1 * (Q k v N u).2.2.1 = 0 := of_decide_eq_true (and_l hg)
  have e2 : (Q k v N u).2.1 * (Q k v N u).2.2.2 = 0 := of_decide_eq_true (and_r hg)
  rw [(A_Q k v N u).1, (A_Q k v N u).2]
  unfold tot
  rw [pt_id, e1, e2]
  have e : ∀ z : Int, z - 8 * 0 - 8 * 0 = z := fun z => by lib_int
  rw [e]
  exact nn_sq _

theorem zs_linB (k : Nat) (v : Nat → Nat → Nat) (N : Nat) (h : chk k (good k v N) = true) :
    NN (2 * Int.ofNat (6 ^ k) * Int.ofNat (15 ^ N) - Int.ofNat (4 ^ N) * (Int.ofNat (2 ^ N) * Int.ofNat (2 ^ N))) := by
  have h1 := nn_chk k _ _ h (pt_boundB k v N)
  rw [sumV_sub, sumV_cmul] at h1
  have h2 := cauchy k (fun u => tot (Q k v N u))
  rw [tot_sum] at h2
  have h3' := nn_add (nn_cmul (6 ^ k) h1) h2
  have h3 : NN (2 * Int.ofNat (6 ^ k) * nrm k v N - Int.ofNat (2 ^ N) * Int.ofNat (2 ^ N)) := by
    rw [fin_id1] at h3'; exact h3'
  have h4 := nn_add (nn_cmul (2 * 6 ^ k) (nrm_iter k v N)) (nn_cmul (4 ^ N) h3)
  rw [show Int.ofNat (2 * 6 ^ k) = 2 * Int.ofNat (6 ^ k) from rfl, fin_id2] at h4
  exact h4

theorem nn_neg (a b : Nat) (h : a < b) (hn : NN (Int.ofNat a - Int.ofNat b)) : False := by
  obtain ⟨n, hn⟩ := hn
  obtain ⟨c, hc⟩ := Nat.le.dest h
  have e : Int.ofNat a - Int.ofNat b = Int.negSucc c := by
    rw [← hc]
    have e1 : Int.ofNat (a.succ + c) = Int.ofNat a + Int.ofNat (c + 1) := by
      rw [show a.succ + c = a + (c + 1) by lib_nat]; rfl
    rw [e1]
    have e2 : Int.ofNat a - (Int.ofNat a + Int.ofNat (c + 1)) = -Int.ofNat (c + 1) := by lib_int
    rw [e2]; rfl
  rw [e] at hn; exact Int.noConfusion hn

/-- **bad_point.** If 2 * 6^k * 15^N < 16^N, some point of Z_6^k carries counts in residues 0 and 2 (or 1 and 3). -/
theorem bad_point (k : Nat) (v : Nat → Nat → Nat) (N : Nat) (hN : 2 * 6 ^ k * 15 ^ N < 4 ^ N * (2 ^ N * 2 ^ N)) :
    ∃ u, Bd6 u ∧ good k v N u = false := by
  cases hc : chk k (good k v N)
  · exact chk_false k _ hc
  · exact absurd (zs_linB k v N hc) (fun hn => nn_neg _ _ hN hn)

end LibAccZ6Find

#print axioms LibAccZ6Find.and_l
#print axioms LibAccZ6Find.and_r
#print axioms LibAccZ6Find.nn_chk
#print axioms LibAccZ6Find.bd6_cons
#print axioms LibAccZ6Find.chk_false
#print axioms LibAccZ6Find.pt_boundB
#print axioms LibAccZ6Find.zs_linB
#print axioms LibAccZ6Find.nn_neg
#print axioms LibAccZ6Find.bad_point

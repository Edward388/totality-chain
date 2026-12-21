/-
  lib/acc/AccEwThr.lean — T46 shared library, P vs NP cell 4 (A3-EW), route 5 of A3EW_SURVEY 10: the threshold
  function thr D x = [wt x > D] (a depth-2 OR of ANDs of size C(ell, D+1) + 1 ≤ ell^(D+1) + 1) is false on every
  low-weight word of lw ell D and true on at least half of the cube when 2·D < ell. So the low-weight words without
  shifts are no hitting set for dense circuits of size ell^(D+1); every lw attack needs shifts (A5d).
    lw_wt, thr_lw             every word of lw ell D has weight ≤ D; thr D is false on all of them
    onesL, wt_flip            wt (1…1 ⊕ x) + wt x = |x|
    cnt_le                    pointwise implication ⇒ count inequality
    thr_dense                 2·D < ell ⇒ Dense (thr D) ell
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccEwRSWall

namespace LibAccEwThr
open LibAccEwSplit LibAccEwHit LibAccEwLowWt LibAccEwShift LibAccEwUnion LibAccEwPrune LibAccEwMulti LibAccEwParity

def thr (D : Nat) (x : List Bool) : Bool := decide (D < wt x)

theorem allQ_consL (b : Bool) (P Q : List Bool → Prop) (h : ∀ w, P w → Q (b :: w)) :
    ∀ l, AllQ P l → AllQ Q (consL b l)
  | [], _ => trivial
  | w :: l, ⟨hw, hl⟩ => ⟨h w hw, allQ_consL b P Q h l hl⟩

theorem lw_wt : ∀ ell D, AllQ (fun w => wt w ≤ D) (lw ell D)
  | 0, D => ⟨Nat.zero_le D, trivial⟩
  | ell + 1, 0 => allQ_consL false _ _ (fun w hw => by show 0 + wt w ≤ 0; rw [Nat.zero_add]; exact hw) _ (lw_wt ell 0)
  | ell + 1, d + 1 => allQ_app _ _ _
      (allQ_consL false _ _ (fun w hw => by show 0 + wt w ≤ d + 1; rw [Nat.zero_add]; exact hw) _ (lw_wt ell (d + 1)))
      (allQ_consL true _ _ (fun w hw => by show 1 + wt w ≤ d + 1; rw [Nat.add_comm]; exact Nat.succ_le_succ hw) _ (lw_wt ell d))

theorem any_false_all (g : List Bool → Bool) : ∀ l : List (List Bool), AllQ (fun w => g w = false) l → anyB g l = false
  | [], _ => rfl
  | w :: l, ⟨hw, hl⟩ => by show (g w || anyB g l) = false; rw [hw, any_false_all g l hl]; rfl

/-- **The threshold function is false on all low-weight words.** -/
theorem thr_lw (ell D : Nat) : anyB (thr D) (lw ell D) = false :=
  any_false_all _ _ (allQ_map_id (lw_wt ell D))
where
  allQ_map_id : ∀ {l : List (List Bool)}, AllQ (fun w => wt w ≤ D) l → AllQ (fun w => thr D w = false) l
    | [], _ => trivial
    | _ :: _, ⟨hw, hl⟩ => ⟨decide_eq_false (Nat.not_lt_of_le hw), allQ_map_id hl⟩

def onesL : Nat → List Bool
  | 0 => []
  | n + 1 => true :: onesL n

theorem len_ones : ∀ n, (onesL n).length = n
  | 0 => rfl
  | n + 1 => congrArg (· + 1) (len_ones n)

theorem wt_flip : ∀ x : List Bool, wt (xorW (onesL x.length) x) + wt x = x.length
  | [] => rfl
  | b :: x => by
    show bw (xor true b) + wt (xorW (onesL x.length) x) + (bw b + wt x) = x.length + 1
    have ih := wt_flip x
    generalize wt (xorW (onesL x.length) x) = A at ih ⊢
    generalize wt x = B at ih ⊢
    rw [← ih]
    cases b
    · show 1 + A + (0 + B) = A + B + 1; lib_nat
    · show 0 + A + (1 + B) = A + B + 1; lib_nat

theorem cnt_le (ell : Nat) (f g : List Bool → Bool) (h : ∀ x : List Bool, x.length = ell → f x = true → g x = true) :
    ∀ ws, AllLen ell ws → cntT f ws ≤ cntT g ws
  | [], _ => Nat.le_refl 0
  | w :: ws, ⟨hw, hs⟩ => by
    show cntT f ws + (match f w with | true => 1 | false => 0) ≤ cntT g ws + (match g w with | true => 1 | false => 0)
    have ih := cnt_le ell f g h ws hs
    cases hf : f w with
    | false => exact Nat.le_trans ih (Nat.le_add_right _ _)
    | true => rw [h w hw hf]; exact Nat.add_le_add_right ih 1

/-- **The threshold function is dense.** -/
theorem thr_dense (ell D : Nat) (hD : 2 * D < ell) : Dense (thr D) ell := by
  show 2 ^ ell ≤ 4 * cntT (thr D) (cube ell)
  have s := cnt_compl (thr D) (cube ell)
  rw [LibAccEwAvg.len_cube] at s
  have e := cnt_shift ell (onesL ell) (fun x => !thr D x) (len_ones ell)
  have hle : cntT (shiftF (onesL ell) (fun x => !thr D x)) (cube ell) ≤ cntT (thr D) (cube ell) := by
    refine cnt_le ell _ _ (fun x hx hn => ?_) _ (LibAccEwAvg.all_cube ell)
    have hn' : (!decide (D < wt (xorW (onesL ell) x))) = true := hn
    have hf : wt (xorW (onesL ell) x) ≤ D := by
      cases hd : decide (D < wt (xorW (onesL ell) x)) with
      | false => exact Nat.ge_of_not_lt (of_decide_eq_false hd)
      | true => rw [hd] at hn'; exact Bool.noConfusion hn'
    have hw := wt_flip x
    rw [hx] at hw
    apply decide_eq_true
    refine Nat.lt_of_not_le (fun hx2 => Nat.lt_irrefl ell (Nat.lt_of_le_of_lt ?_ hD))
    rw [← hw, Nat.two_mul]; exact Nat.add_le_add hf hx2
  rw [e] at hle
  generalize cntT (thr D) (cube ell) = C at s hle
  generalize cntT (fun x => !thr D x) (cube ell) = N at s hle
  rw [← s]
  refine Nat.le_trans (Nat.add_le_add_right hle C) ?_
  exact Nat.le_trans (Nat.le_of_eq (show C + C = 2 * C by lib_nat)) (Nat.mul_le_mul_right C (by decide : 2 ≤ 4))
  
end LibAccEwThr

#print axioms LibAccEwThr.allQ_consL
#print axioms LibAccEwThr.lw_wt
#print axioms LibAccEwThr.any_false_all
#print axioms LibAccEwThr.thr_lw
#print axioms LibAccEwThr.len_ones
#print axioms LibAccEwThr.wt_flip
#print axioms LibAccEwThr.cnt_le
#print axioms LibAccEwThr.thr_dense

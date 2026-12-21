/-
  lib/acc/AccEwUnion.lean — T46 shared library, P vs NP cell 4 (A3-EW), attack A5d1: a good shift exists and is
  found by search when the error set is small. For a word list W and an error test Err on ell bits:
    xor_comm, cnt_shift     r ↦ w ⊕ r permutes the cube: #{r : Err (w ⊕ r)} = #{x : Err x}
    union_cnt               #{r : ∃ w ∈ W, Err (r ⊕ w)} ≤ Σ_{w ∈ W} #{r : Err (r ⊕ w)}
    bad_cnt                 #{bad r} ≤ |W|·#Err
    good_shift              |W|·#Err < 2^ell ⇒ the search finds r (ell bits) with Avoids Err r W
  With AccEwShift.approx_hit and W = lw ell D this hits every circuit whose degree-D approximation errs on fewer than
  2^ell / (ell+1)^D points — when Err is known; choosing r without Err is the remaining step (A5d3).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccEwShift

namespace LibAccEwUnion
open LibAccEwSplit LibAccEwHit LibAccEwAvg LibAccEwSZ LibAccEwShift

theorem xor_comm' (a b : Bool) : xor a b = xor b a := by cases a <;> cases b <;> rfl

theorem xor_comm : ∀ r w : List Bool, xorW r w = xorW w r
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | a :: r, b :: w => by
    show xor a b :: xorW r w = xor b a :: xorW w r
    rw [xor_comm' a b, xor_comm r w]

/-- **Shifting permutes the cube.** -/
theorem cnt_shift : ∀ (ell : Nat) (w : List Bool) (E : List Bool → Bool), w.length = ell →
    cntT (shiftF w E) (cube ell) = cntT E (cube ell)
  | 0, [], E, _ => rfl
  | 0, _ :: _, _, h => Nat.noConfusion h
  | _ + 1, [], _, h => Nat.noConfusion h
  | ell + 1, a :: w, E, h => by
    have hw : w.length = ell := Nat.succ.inj h
    rw [LibAccEwSZ.cnt_cube_succ, LibAccEwSZ.cnt_cube_succ]
    rw [LibAccEwSZ.cnt_ext _ _ ell (sh_shift ell a w E false), LibAccEwSZ.cnt_ext _ _ ell (sh_shift ell a w E true),
      cnt_shift ell w _ hw, cnt_shift ell w _ hw]
    cases a
    · rfl
    · exact Nat.add_comm _ _

/-- bad shifts: some word lands in Err. -/
def badR (Err : List Bool → Bool) (W : List (List Bool)) (r : List Bool) : Bool := anyB (fun w => Err (xorW r w)) W

theorem bv_or (a b : Bool) : bv (a || b) ≤ bv a + bv b := by cases a <;> cases b <;> decide

theorem sumW_mono (f g : List Bool → Nat) (h : ∀ x, f x ≤ g x) : ∀ ws, sumW f ws ≤ sumW g ws
  | [] => Nat.le_refl 0
  | w :: ws => Nat.add_le_add (h w) (sumW_mono f g h ws)

/-- Σ over a word list of counts. -/
def sumL (g : List Bool → Nat) : List (List Bool) → Nat
  | [] => 0
  | w :: W => g w + sumL g W

/-- **Union bound.** -/
theorem union_cnt (Err : List Bool → Bool) (ws : List (List Bool)) : ∀ W : List (List Bool),
    cntT (badR Err W) ws ≤ sumL (fun w => cntT (fun r => Err (xorW r w)) ws) W
  | [] => by
    rw [cnt_sum]
    exact Nat.le_of_eq (sumW_zero ws)
  | w :: W => by
    show cntT (fun r => Err (xorW r w) || badR Err W r) ws ≤
      cntT (fun r => Err (xorW r w)) ws + sumL (fun w => cntT (fun r => Err (xorW r w)) ws) W
    refine Nat.le_trans ?_ (Nat.add_le_add_left (union_cnt Err ws W) _)
    rw [cnt_sum, cnt_sum, cnt_sum, ← sumW_add]
    exact sumW_mono _ _ (fun x => bv_or _ _) ws

theorem sumL_const (c : Nat) (g : List Bool → Nat) (h : ∀ w, g w = c) : ∀ W : List (List Bool), sumL g W = W.length * c
  | [] => (Nat.zero_mul c).symm
  | w :: W => by
    show g w + sumL g W = (W.length + 1) * c
    rw [h w, sumL_const c g h W, Nat.succ_mul, Nat.add_comm]

/-- all words of W have ell bits. -/
theorem bad_cnt (Err : List Bool → Bool) (ell : Nat) (W : List (List Bool)) (hW : AllLen ell W) :
    cntT (badR Err W) (cube ell) ≤ W.length * cntT Err (cube ell) := by
  refine Nat.le_trans (union_cnt Err (cube ell) W) (Nat.le_of_eq ?_)
  have key : ∀ W : List (List Bool), AllLen ell W →
      sumL (fun w => cntT (fun r => Err (xorW r w)) (cube ell)) W = W.length * cntT Err (cube ell) := by
    intro W hW
    induction W with
    | nil => exact (Nat.zero_mul _).symm
    | cons w W ih =>
      show cntT (fun r => Err (xorW r w)) (cube ell) + sumL (fun w => cntT (fun r => Err (xorW r w)) (cube ell)) W =
        (W.length + 1) * cntT Err (cube ell)
      have e1 : cntT (fun r => Err (xorW r w)) (cube ell) = cntT Err (cube ell) := by
        have e := cnt_shift ell w Err hW.1
        refine Eq.trans ?_ e
        exact LibAccEwSZ.cnt_ext _ _ ell (fun x _ => by show Err (xorW x w) = Err (xorW w x); rw [xor_comm]) 
      rw [e1, ih hW.2, Nat.succ_mul, Nat.add_comm]
  exact key W hW

theorem any_not_of_lt (p : List Bool → Bool) : ∀ ws : List (List Bool), cntT p ws < ws.length →
    anyB (fun x => !p x) ws = true
  | [], h => absurd h (Nat.not_lt_zero 0)
  | w :: ws, h => by
    show ((!p w) || anyB (fun x => !p x) ws) = true
    cases hp : p w with
    | false => rfl
    | true =>
      have h' : cntT p ws + 1 < ws.length + 1 := by
        have e : cntT p (w :: ws) = cntT p ws + 1 := by
          show cntT p ws + (match p w with | true => 1 | false => 0) = _
          rw [hp]
        rw [← e]; exact h
      exact any_not_of_lt p ws (Nat.lt_of_succ_lt_succ h')

theorem avoids_of (Err : List Bool → Bool) (r : List Bool) : ∀ W, badR Err W r = false → Avoids Err r W
  | [], _ => trivial
  | w :: W, h => by
    have h' : (Err (xorW r w) || badR Err W r) = false := h
    cases he : Err (xorW r w) with
    | true => rw [he] at h'; exact Bool.noConfusion h'
    | false =>
      rw [he] at h'
      exact ⟨he, avoids_of Err r W h'⟩

/-- **A good shift is found by search when |W|·#Err < 2^ell.** -/
theorem good_shift (Err : List Bool → Bool) (ell : Nat) (W : List (List Bool)) (hW : AllLen ell W)
    (h : W.length * cntT Err (cube ell) < 2 ^ ell) :
    ∃ r : List Bool, r.length = ell ∧ Avoids Err r W := by
  have h1 : cntT (badR Err W) (cube ell) < (cube ell).length := by
    rw [len_cube]; exact Nat.lt_of_le_of_lt (bad_cnt Err ell W hW) h
  have ⟨r, hr, hb⟩ := of_any ell _ (any_not_of_lt _ _ h1)
  have hb' : badR Err W r = false := by
    revert hb; cases badR Err W r <;> intro hb
    · rfl
    · exact Bool.noConfusion hb
  exact ⟨r, hr, avoids_of Err r W hb'⟩

end LibAccEwUnion

#print axioms LibAccEwUnion.xor_comm'
#print axioms LibAccEwUnion.xor_comm
#print axioms LibAccEwUnion.cnt_shift
#print axioms LibAccEwUnion.bv_or
#print axioms LibAccEwUnion.sumW_mono
#print axioms LibAccEwUnion.union_cnt
#print axioms LibAccEwUnion.sumL_const
#print axioms LibAccEwUnion.bad_cnt
#print axioms LibAccEwUnion.any_not_of_lt
#print axioms LibAccEwUnion.avoids_of
#print axioms LibAccEwUnion.good_shift

/-
  lib/acc/AccF2Shrink.lean — T46 shared library, P vs NP cell 5' (round 1309, small blocks over F2).
  extract: for Boolean vectors g p (p < S) of length K and a 0/1 block x whose XOR sum is tgt in every coordinate,
  there is a sub-block x' (x' p -> x p) with the same XOR sums and at most K elements. Shrinking step: with at least
  K + 1 elements, AccF2Dep.dep_f2 on the first K + 1 support positions (supp, descending, so nthD is injective)
  gives a nonempty zero-sum part z; x xor z keeps the sums and has fewer elements. Fuel induction on the count.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccF2Dep
namespace LibAccF2Shrink
open LibAccCoverB (sumN)
open LibAccF2Alt (bx xs xs_bx xs_and xs_congr beq_self bx_and)
open LibAccF2Dep (dep_f2 sumN_congr)

theorem xs_swap (h : Nat → Nat → Bool) (J : Nat) : ∀ S : Nat,
    xs (fun p => xs (fun j => h p j) J) S = xs (fun j => xs (fun p => h p j) S) J
  | 0 => (zeroJ J).symm
  | S + 1 => by
    show bx (xs (fun p => xs (fun j => h p j) J) S) (xs (fun j => h S j) J) = xs (fun j => bx (xs (fun p => h p j) S) (h S j)) J
    rw [xs_swap h J S, xs_bx]
where
  zeroJ : ∀ J : Nat, xs (fun j => xs (fun p => h p j) 0) J = false
    | 0 => rfl
    | J + 1 => by show bx (xs (fun j => xs (fun p => h p j) 0) J) false = false; rw [zeroJ J]; rfl

theorem beq_comm (a b : Nat) : Nat.beq a b = Nat.beq b a := by
  cases e : Nat.beq a b
  · cases e2 : Nat.beq b a
    · rfl
    · rw [Nat.eq_of_beq_eq_true e2, beq_self] at e; exact Bool.noConfusion e
  · rw [Nat.eq_of_beq_eq_true e, beq_self]

theorem xs_beq (s : Nat) (f : Nat → Bool) (S : Nat) (hs : s < S) : xs (fun p => Nat.beq s p && f p) S = f s := by
  rw [xs_congr _ (fun p => LibAccF2Alt.ind s p && f p) S (fun p _ => by unfold LibAccF2Alt.ind; rw [beq_comm])]
  exact LibAccF2Alt.xs_ind s f S hs

theorem xs_ex (f : Nat → Bool) : ∀ J : Nat, xs f J = true → ∃ j, j < J ∧ f j = true
  | 0, h => Bool.noConfusion h
  | J + 1, h => by
    cases e : f J
    · have h' : bx (xs f J) (f J) = true := h
      rw [e, LibAccF2Alt.bx_false] at h'
      obtain ⟨j, hj, fj⟩ := xs_ex f J h'
      exact ⟨j, Nat.lt_succ_of_lt hj, fj⟩
    · exact ⟨J, Nat.lt_succ_self J, e⟩

theorem xs_allf (f : Nat → Bool) : ∀ J : Nat, (∀ j, j < J → f j = false) → xs f J = false
  | 0, _ => rfl
  | J + 1, h => by
    show bx (xs f J) (f J) = false
    rw [xs_allf f J (fun j hj => h j (Nat.lt_succ_of_lt hj)), h J (Nat.lt_succ_self J)]; rfl

theorem xs_single (f : Nat → Bool) (j0 : Nat) : ∀ J : Nat, j0 < J → (∀ j, j < J → j ≠ j0 → f j = false) → xs f J = f j0
  | 0, h, _ => absurd h (Nat.not_lt_zero _)
  | J + 1, hJ, h => by
    show bx (xs f J) (f J) = f j0
    cases Nat.lt_or_ge j0 J with
    | inl q =>
      rw [xs_single f j0 J q (fun j hj hne => h j (Nat.lt_succ_of_lt hj) hne),
        h J (Nat.lt_succ_self J) (fun z => Nat.lt_irrefl J (z ▸ q)), LibAccF2Alt.bx_false]
    | inr q =>
      have hj : j0 = J := Nat.le_antisymm (Nat.le_of_lt_succ hJ) q
      rw [xs_allf f J (fun j hj2 => h j (Nat.lt_succ_of_lt hj2) (fun z => Nat.lt_irrefl J (by rw [← hj, ← z]; rw [hj] at z; rw [z] at hj2 ⊢; exact hj2))), hj]
      cases f J <;> rfl

def AllB (P : Nat → Prop) : List Nat → Prop
  | [] => True
  | a :: l => P a ∧ AllB P l

def Desc : List Nat → Prop
  | [] => True
  | a :: l => AllB (fun b => b < a) l ∧ Desc l

def supp (x : Nat → Bool) : Nat → List Nat
  | 0 => []
  | S + 1 => cond (x S) (S :: supp x S) (supp x S)

def nthD : List Nat → Nat → Nat
  | [], _ => 0
  | a :: _, 0 => a
  | _ :: l, j + 1 => nthD l j

def cntX (x : Nat → Bool) (S : Nat) : Nat := sumN (fun p => cond (x p) 1 0) S

theorem allB_mono {P Q : Nat → Prop} (h : ∀ a, P a → Q a) : ∀ l, AllB P l → AllB Q l
  | [], _ => trivial
  | a :: l, hl => ⟨h a hl.1, allB_mono h l hl.2⟩

theorem supp_all (x : Nat → Bool) : ∀ S : Nat, AllB (fun p => p < S ∧ x p = true) (supp x S)
  | 0 => trivial
  | S + 1 => by
    have ih := allB_mono (fun p (h : p < S ∧ x p = true) => (⟨Nat.lt_succ_of_lt h.1, h.2⟩ : p < S + 1 ∧ x p = true)) _ (supp_all x S)
    show AllB _ (cond (x S) (S :: supp x S) (supp x S))
    cases e : x S
    · exact ih
    · exact ⟨⟨Nat.lt_succ_self S, e⟩, ih⟩

theorem supp_desc (x : Nat → Bool) : ∀ S : Nat, Desc (supp x S)
  | 0 => trivial
  | S + 1 => by
    show Desc (cond (x S) (S :: supp x S) (supp x S))
    cases x S
    · exact supp_desc x S
    · exact ⟨allB_mono (fun p (h : p < S ∧ x p = true) => h.1) _ (supp_all x S), supp_desc x S⟩

theorem len_supp (x : Nat → Bool) : ∀ S : Nat, (supp x S).length = cntX x S
  | 0 => rfl
  | S + 1 => by
    show (cond (x S) (S :: supp x S) (supp x S)).length = sumN (fun p => cond (x p) 1 0) S + cond (x S) 1 0
    cases x S
    · exact len_supp x S
    · exact congrArg Nat.succ (len_supp x S)

theorem nth_all {P : Nat → Prop} : ∀ (l : List Nat) (j : Nat), AllB P l → j < l.length → P (nthD l j)
  | [], _, _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, 0, hl, _ => hl.1
  | _ :: l, j + 1, hl, h => nth_all l j hl.2 (Nat.lt_of_succ_lt_succ h)

theorem nth_lt : ∀ (l : List Nat) (j j' : Nat), Desc l → j < j' → j' < l.length → nthD l j' < nthD l j
  | [], _, _, _, _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, _, 0, _, h, _ => absurd h (Nat.not_lt_zero _)
  | _ :: l, 0, j' + 1, hd, _, h => nth_all l j' hd.1 (Nat.lt_of_succ_lt_succ h)
  | _ :: l, j + 1, j' + 1, hd, hj, h => nth_lt l j j' hd.2 (Nat.lt_of_succ_lt_succ hj) (Nat.lt_of_succ_lt_succ h)

theorem nth_inj (l : List Nat) (hd : Desc l) (j j' : Nat) (hj : j < l.length) (hj' : j' < l.length)
    (e : nthD l j = nthD l j') : j = j' := by
  cases Nat.lt_or_ge j j' with
  | inl q => exact absurd (e ▸ nth_lt l j j' hd q hj') (Nat.lt_irrefl _)
  | inr q =>
    cases Nat.lt_or_ge j' j with
    | inl q2 => exact absurd (e ▸ nth_lt l j' j hd q2 hj) (Nat.lt_irrefl _)
    | inr q2 => exact Nat.le_antisymm q2 q

theorem sumN_ge (f : Nat → Nat) (q : Nat) : ∀ S : Nat, q < S → f q ≤ sumN f S
  | 0, h => absurd h (Nat.not_lt_zero _)
  | S + 1, h => by
    show f q ≤ sumN f S + f S
    cases Nat.lt_or_ge q S with
    | inl a => exact Nat.le_trans (sumN_ge f q S a) (Nat.le_add_right _ _)
    | inr a => rw [Nat.le_antisymm (Nat.le_of_lt_succ h) a]; exact Nat.le_add_left _ _

theorem sumN_add (f g : Nat → Nat) : ∀ S : Nat, sumN f S + sumN g S = sumN (fun p => f p + g p) S
  | 0 => rfl
  | S + 1 => by
    show sumN f S + f S + (sumN g S + g S) = sumN (fun p => f p + g p) S + (f S + g S)
    rw [← sumN_add f g S]; lib_nat

/-- **shrink.** -/
theorem shrink (K S : Nat) (g : Nat → Nat → Bool) (tgt : Nat → Bool) (x : Nat → Bool)
    (hx : ∀ i, i < K → xs (fun p => x p && g p i) S = tgt i) (hc : K + 1 ≤ cntX x S) :
    ∃ x' : Nat → Bool, (∀ p, x' p = true → x p = true) ∧ (∀ i, i < K → xs (fun p => x' p && g p i) S = tgt i) ∧
      cntX x' S < cntX x S := by
  let L := supp x S
  have hlen : K + 1 ≤ L.length := by show K + 1 ≤ (supp x S).length; rw [len_supp]; exact hc
  have hall := supp_all x S
  have hdesc := supp_desc x S
  obtain ⟨y, ⟨j0, hj0, hy0⟩, hy⟩ := dep_f2 K (fun j i => g (nthD L j) i)
  let zf : Nat → Bool := fun p => xs (fun j => y j && Nat.beq (nthD L j) p) (K + 1)
  have hltS : ∀ j, j < K + 1 → nthD L j < S ∧ x (nthD L j) = true := fun j hj =>
    nth_all L j hall (Nat.lt_of_lt_of_le hj hlen)
  have hzsum : ∀ i, i < K → xs (fun p => zf p && g p i) S = false := fun i hi => by
    have e1 : xs (fun p => zf p && g p i) S = xs (fun p => xs (fun j => y j && (Nat.beq (nthD L j) p && g p i)) (K + 1)) S :=
      xs_congr _ _ S (fun p _ => by
        show (xs (fun j => y j && Nat.beq (nthD L j) p) (K + 1) && g p i) = _
        rw [← xs_and]
        exact xs_congr _ _ (K + 1) (fun j _ => LibAccF2Alt.and_assoc' _ _ _))
    rw [e1, xs_swap]
    rw [xs_congr _ (fun j => y j && g (nthD L j) i) (K + 1) (fun j hj => by
      show xs (fun p => y j && (Nat.beq (nthD L j) p && g p i)) S = (y j && g (nthD L j) i)
      cases y j
      · exact (xs_congr _ (fun _ => false) S (fun _ _ => rfl)).trans (LibAccF2Alt.xs_ind.zero S)
      · show xs (fun p => Nat.beq (nthD L j) p && g p i) S = g (nthD L j) i
        exact xs_beq _ _ S (hltS j hj).1)]
    exact hy i hi
  have hsub : ∀ p, zf p = true → x p = true := fun p h => by
    obtain ⟨j, hj, hjt⟩ := xs_ex _ (K + 1) h
    have hb : Nat.beq (nthD L j) p = true := by
      cases e : Nat.beq (nthD L j) p
      · rw [e] at hjt
        have hf : (y j && false) = false := by cases y j <;> rfl
        rw [hf] at hjt; exact Bool.noConfusion hjt
      · rfl
    rw [← Nat.eq_of_beq_eq_true hb]; exact (hltS j hj).2
  have hz0 : zf (nthD L j0) = true := by
    show xs (fun j => y j && Nat.beq (nthD L j) (nthD L j0)) (K + 1) = true
    rw [xs_single _ j0 (K + 1) hj0 (fun j hj hne => by
      show (y j && Nat.beq (nthD L j) (nthD L j0)) = false
      cases e : Nat.beq (nthD L j) (nthD L j0)
      · cases y j <;> rfl
      · exact absurd (nth_inj L hdesc j j0 (Nat.lt_of_lt_of_le hj hlen) (Nat.lt_of_lt_of_le hj0 hlen)
          (Nat.eq_of_beq_eq_true e)) hne)]
    show (y j0 && Nat.beq (nthD L j0) (nthD L j0)) = true
    rw [beq_self, hy0]; rfl
  refine ⟨fun p => bx (x p) (zf p), fun p h0 => ?_, fun i hi => ?_, ?_⟩
  · have h : bx (x p) (zf p) = true := h0
    cases e : zf p
    · rw [e, LibAccF2Alt.bx_false] at h; exact h
    · cases e2 : x p
      · rw [hsub p e] at e2; exact Bool.noConfusion e2
      · rfl
  · rw [xs_congr _ (fun p => bx (x p && g p i) (zf p && g p i)) S (fun p _ => bx_and _ _ _), xs_bx, hx i hi, hzsum i hi,
      LibAccF2Alt.bx_false]
  · have hpt : ∀ p, cond (bx (x p) (zf p)) 1 0 + cond (zf p) 1 0 = cond (x p) 1 0 := fun p => by
      cases e : zf p
      · cases x p <;> rfl
      · rw [hsub p e]; rfl
    have hs := sumN_add (fun p => cond (bx (x p) (zf p)) 1 0) (fun p => cond (zf p) 1 0) S
    rw [sumN_congr _ _ hpt S] at hs
    have hge : 1 ≤ sumN (fun p => cond (zf p) 1 0) S := by
      have := sumN_ge (fun p => cond (zf p) 1 0) (nthD L j0) S (hltS j0 hj0).1
      rw [hz0] at this; exact this
    show sumN (fun p => cond (bx (x p) (zf p)) 1 0) S < sumN (fun p => cond (x p) 1 0) S
    rw [← hs]
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.add_le_add_left hge _)

/-- **extract.** -/
theorem extract (K S : Nat) (g : Nat → Nat → Bool) (tgt : Nat → Bool) :
    ∀ F : Nat, ∀ x : Nat → Bool, cntX x S ≤ F → (∀ i, i < K → xs (fun p => x p && g p i) S = tgt i) →
    ∃ x' : Nat → Bool, (∀ p, x' p = true → x p = true) ∧ (∀ i, i < K → xs (fun p => x' p && g p i) S = tgt i) ∧
      cntX x' S ≤ K
  | 0, x, hF, hx => ⟨x, fun _ h => h, hx, Nat.le_trans hF (Nat.zero_le K)⟩
  | F + 1, x, hF, hx => by
    cases Nat.lt_or_ge K (cntX x S) with
    | inr h => exact ⟨x, fun _ h => h, hx, h⟩
    | inl h =>
      obtain ⟨x1, hs1, hx1, hc1⟩ := shrink K S g tgt x hx h
      obtain ⟨x2, hs2, hx2, hc2⟩ := extract K S g tgt F x1 (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hc1 hF)) hx1
      exact ⟨x2, fun p q => hs1 p (hs2 p q), hx2, hc2⟩

end LibAccF2Shrink

#print axioms LibAccF2Shrink.xs_swap
#print axioms LibAccF2Shrink.beq_comm
#print axioms LibAccF2Shrink.xs_beq
#print axioms LibAccF2Shrink.xs_ex
#print axioms LibAccF2Shrink.xs_allf
#print axioms LibAccF2Shrink.xs_single
#print axioms LibAccF2Shrink.allB_mono
#print axioms LibAccF2Shrink.supp_all
#print axioms LibAccF2Shrink.supp_desc
#print axioms LibAccF2Shrink.len_supp
#print axioms LibAccF2Shrink.nth_all
#print axioms LibAccF2Shrink.nth_lt
#print axioms LibAccF2Shrink.nth_inj
#print axioms LibAccF2Shrink.sumN_ge
#print axioms LibAccF2Shrink.sumN_add
#print axioms LibAccF2Shrink.shrink
#print axioms LibAccF2Shrink.extract

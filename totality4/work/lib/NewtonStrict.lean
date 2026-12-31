/-
  lib/NewtonStrict.lean — T46 shared library: strict Newton inequality for positive numbers that are not all equal.

    SS_pos, PS_pos   Φ > 0 on the right sublists and two different entries ⇒ the pair sum is ≠ 0
    L_pos            positive o, j ≤ |o|:  e_j(o)² − e_{j−1}(o)e_{j+1}(o) ≠ 0 (and ≥ 0)
    newton_strict    positive l, |l| = j + 1 + m, m ≥ 1, x_a ≠ x_b for some a, b ∈ l:
                     (j+1)(j+2)(m+1) e_j e_{j+2} ≠ (j+1)² m e_{j+1}²   (so Newton is strict)
  Equality with zero is assumed decidable. Lean 4 core only, proofs by hand, no axioms.
-/
import lib.NewtonAll
import lib.MaclaurinN

namespace LibNewtonStrict
open DetChain LibRing YMChain LibPascalLC LibNewton LibEsymRev LibTTFam LibPairSumL LibTTSum LibNewtonRev LibEsymTP2 LibNewtonAll

variable {R : Type} (K : CRing R) (O : ORing K)

include O in
theorem sq_pos (h10 : K.one ≠ K.zero) (a b : R) (hab : a ≠ b) :
    K.mul (K.add a (K.neg b)) (K.add a (K.neg b)) ≠ K.zero := by
  have hd : K.add a (K.neg b) ≠ K.zero := fun e => hab (by
    have : a = K.add (K.add a (K.neg b)) b := by lib_ring
    rw [this, e]; lib_ring)
  exact LibNewtonK2Dual.sq_ne_zero K O _ hd

theorem SS_nonnegP (P : R → Prop) (t : R) : ∀ (l : List R) (Φ : List R → R), (∀ x, List.Mem x l → P x) →
    (∀ o : List R, (∀ x, List.Mem x o → P x) → o.length + 1 = l.length → O.le K.zero (Φ o)) → O.le K.zero (SS K Φ t l)
  | [], _, _, _ => O.le_refl _
  | b :: l, Φ, hP, h => by
    have hPl : ∀ x, List.Mem x l → P x := fun x hx => hP x (List.Mem.tail b hx)
    show O.le K.zero (K.add (K.mul (K.mul (K.add t (K.neg b)) (K.add t (K.neg b))) (Φ l)) (SS K (fun o => Φ (b :: o)) t l))
    exact nn_add K O (O.mul_nonneg _ _ (LibNewtonK2.sq_nn K O _) (h l hPl rfl))
      (SS_nonnegP P t l _ hPl (fun o hPo ho => h (b :: o) (fun x hx => by
        cases hx with
        | head => exact hP b (List.Mem.head l)
        | tail _ hx' => exact hPo x hx') (congrArg Nat.succ ho)))

theorem PS_nonnegP (P : R → Prop) : ∀ (l : List R) (Φ : List R → R), (∀ x, List.Mem x l → P x) →
    (∀ o : List R, (∀ x, List.Mem x o → P x) → o.length + 2 = l.length → O.le K.zero (Φ o)) → O.le K.zero (PS K Φ l)
  | [], _, _, _ => O.le_refl _
  | t :: l, Φ, hP, h => by
    have hPl : ∀ x, List.Mem x l → P x := fun x hx => hP x (List.Mem.tail t hx)
    show O.le K.zero (K.add (SS K Φ t l) (PS K (fun o => Φ (t :: o)) l))
    exact nn_add K O (SS_nonnegP K O P t l Φ hPl (fun o hPo ho => h o hPo (congrArg Nat.succ ho)))
      (PS_nonnegP P l _ hPl (fun o hPo ho => h (t :: o) (fun x hx => by
        cases hx with
        | head => exact hP t (List.Mem.head l)
        | tail _ hx' => exact hPo x hx') (congrArg Nat.succ ho)))

theorem SS_pos (h10 : K.one ≠ K.zero) (P : R → Prop) (t : R) : ∀ (l : List R) (Φ : List R → R), (∀ x, List.Mem x l → P x) →
    (∀ o : List R, (∀ x, List.Mem x o → P x) → o.length + 1 = l.length → O.le K.zero (Φ o) ∧ Φ o ≠ K.zero) →
    (∃ b, List.Mem b l ∧ b ≠ t) → SS K Φ t l ≠ K.zero
  | [], _, _, _, ⟨_, hb, _⟩ => nomatch hb
  | b :: l, Φ, hP, h, ⟨c, hc, hct⟩ => by
    have hPl : ∀ x, List.Mem x l → P x := fun x hx => hP x (List.Mem.tail b hx)
    have h' : ∀ o : List R, (∀ x, List.Mem x o → P x) → o.length + 1 = l.length → O.le K.zero (Φ (b :: o)) ∧ Φ (b :: o) ≠ K.zero :=
      fun o hPo ho => h (b :: o) (fun x hx => by
        cases hx with
        | head => exact hP b (List.Mem.head l)
        | tail _ hx' => exact hPo x hx') (congrArg Nat.succ ho)
    show K.add (K.mul (K.mul (K.add t (K.neg b)) (K.add t (K.neg b))) (Φ l)) (SS K (fun o => Φ (b :: o)) t l) ≠ K.zero
    have hrest : O.le K.zero (SS K (fun o => Φ (b :: o)) t l) :=
      SS_nonnegP K O P t l _ hPl (fun o hPo ho => (h' o hPo ho).1)
    have hfirst : O.le K.zero (K.mul (K.mul (K.add t (K.neg b)) (K.add t (K.neg b))) (Φ l)) :=
      O.mul_nonneg _ _ (LibNewtonK2.sq_nn K O _) (h l hPl rfl).1
    cases hc with
    | head =>
      exact add_ne_zero_nn K O _ _ hfirst hrest
        (mul_ne K O _ _ (sq_pos K O h10 t b (fun e => hct e.symm)) (h l hPl rfl).2)
    | tail _ hc' =>
      have := SS_pos h10 P t l _ hPl h' ⟨c, hc', hct⟩
      intro e
      apply this
      have e' : K.add (SS K (fun o => Φ (b :: o)) t l) (K.mul (K.mul (K.add t (K.neg b)) (K.add t (K.neg b))) (Φ l)) = K.zero := by
        rw [← e]; lib_ring
      exact O.le_antisymm _ _ (congr_le K O (show K.add (SS K (fun o => Φ (b :: o)) t l) K.zero = _ by lib_ring) e'
        (O.add_le_add _ _ _ _ (O.le_refl _) hfirst)) hrest

theorem all_or_exists (hdec : ∀ a : R, a = K.zero ∨ a ≠ K.zero) (t : R) :
    ∀ l : List R, (∀ b, List.Mem b l → b = t) ∨ (∃ b, List.Mem b l ∧ b ≠ t)
  | [] => Or.inl (fun _ hb => nomatch hb)
  | c :: l => by
    rcases hdec (K.add c (K.neg t)) with hz | hz
    · have hct : c = t := by
        have : c = K.add (K.add c (K.neg t)) t := by lib_ring
        rw [this, hz]; lib_ring
      rcases all_or_exists hdec t l with ha | ⟨b, hb, hbt⟩
      · exact Or.inl (fun b hb => by
          cases hb with
          | head => exact hct
          | tail _ hb' => exact ha b hb')
      · exact Or.inr ⟨b, List.Mem.tail c hb, hbt⟩
    · exact Or.inr ⟨c, List.Mem.head l, fun e => hz (by rw [e]; lib_ring)⟩

theorem PS_pos (hdec : ∀ a : R, a = K.zero ∨ a ≠ K.zero) (h10 : K.one ≠ K.zero) (P : R → Prop) (l : List R) (Φ : List R → R)
    (hP : ∀ x, List.Mem x l → P x)
    (h : ∀ o : List R, (∀ x, List.Mem x o → P x) → o.length + 2 = l.length → O.le K.zero (Φ o) ∧ Φ o ≠ K.zero)
    (hd : ∃ a b, List.Mem a l ∧ List.Mem b l ∧ a ≠ b) : PS K Φ l ≠ K.zero := by
  cases l with
  | nil => obtain ⟨a, _, ha, _, _⟩ := hd; exact nomatch ha
  | cons t l =>
    have hPl : ∀ x, List.Mem x l → P x := fun x hx => hP x (List.Mem.tail t hx)
    show K.add (SS K Φ t l) (PS K (fun o => Φ (t :: o)) l) ≠ K.zero
    have hrest : O.le K.zero (PS K (fun o => Φ (t :: o)) l) :=
      PS_nonnegP K O P l _ hPl (fun o hPo ho => (h (t :: o) (fun x hx => by
        cases hx with
        | head => exact hP t (List.Mem.head l)
        | tail _ hx' => exact hPo x hx') (congrArg Nat.succ ho)).1)
    rcases all_or_exists K hdec t l with ha | hex
    · exfalso
      obtain ⟨a, b, hma, hmb, hab⟩ := hd
      have ea : a = t := by cases hma with | head => rfl | tail _ h' => exact ha a h'
      have eb : b = t := by cases hmb with | head => rfl | tail _ h' => exact ha b h'
      exact hab (ea.trans eb.symm)
    · have hss := SS_pos K O h10 P t l Φ hPl (fun o hPo ho => h o hPo (congrArg Nat.succ ho)) hex
      have hss0 : O.le K.zero (SS K Φ t l) := SS_nonnegP K O P t l Φ hPl (fun o hPo ho => (h o hPo (congrArg Nat.succ ho)).1)
      exact add_ne_zero_nn K O _ _ hss0 hrest hss

/-- For positive o with j + 1 ≤ |o|: e_{j+1}² − e_j e_{j+2} ≠ 0 (as TT o (j+3) (j+2)). -/
theorem L_pos (h10 : K.one ≠ K.zero) (o : List R) (hx : ∀ x, List.Mem x o → O.le K.zero x ∧ x ≠ K.zero)
    (j m : Nat) (hl : o.length = j + 1 + m) : TT K o (j + 3) (j + 2) ≠ K.zero := by
  have h := newton_all K O h10 j m o hl
  unfold NI at h
  have he := LibMaclaurinN.esym_pos K O h10 o hx (j + 1) (by rw [hl]; exact Nat.le_add_right _ _)
  have e : TT K o (j + 3) (j + 2) = K.add (K.mul (esym K o (j + 1)) (esym K o (j + 1))) (K.neg (K.mul (esym K o j) (esym K o (j + 2)))) := by
    unfold TT
    rw [show j + 3 = (j + 1) + 2 from rfl, eh_esym K o (j + 1), show j + 1 + 2 + 1 = (j + 2) + 2 from rfl, eh_esym K o (j + 2),
      show j + 2 = j + 2 from rfl, eh_esym K o j]
    lib_ring
  rw [e]
  intro hz
  -- X = e²; then c1 e² ≤ c2 e², but (c1 − c2) e² > 0
  have hX : K.mul (esym K o j) (esym K o (j + 2)) = K.mul (esym K o (j + 1)) (esym K o (j + 1)) := by
    have : K.mul (esym K o (j + 1)) (esym K o (j + 1)) = K.add (K.add (K.mul (esym K o (j + 1)) (esym K o (j + 1))) (K.neg (K.mul (esym K o j) (esym K o (j + 2))))) (K.mul (esym K o j) (esym K o (j + 2))) := by lib_ring
    rw [this, hz]; lib_ring
  rw [hX] at h
  let A := castN K (j + 1)
  let M := castN K m
  have hpos : O.le K.zero (K.mul (K.mul A (K.add (K.add A M) K.one)) (K.mul (esym K o (j + 1)) (esym K o (j + 1)))) :=
    O.mul_nonneg _ _ (O.mul_nonneg _ _ (LibLCHeat.castN_nonneg K O _) (nn_add K O (nn_add K O (LibLCHeat.castN_nonneg K O _)
      (LibLCHeat.castN_nonneg K O _)) (LibLCHeat.zero_le_one K O))) (LibNewtonK2.sq_nn K O _)
  have hne : K.mul (K.mul A (K.add (K.add A M) K.one)) (K.mul (esym K o (j + 1)) (esym K o (j + 1))) ≠ K.zero := by
    have hA := LibNewtonK2.castN_succ_ne_zero K O h10 j
    have hS : K.add (K.add A M) K.one ≠ K.zero := by
      have : K.add (K.add A M) K.one = castN K (j + 1 + m + 1) := by
        show _ = K.add K.one (castN K (j + 1 + m)); rw [LibRingZ.castN_add']; lib_ring
      rw [this]; exact LibNewtonK2.castN_succ_ne_zero K O h10 _
    exact mul_ne K O _ _ (mul_ne K O _ _ hA hS) (LibNewtonK2Dual.sq_ne_zero K O _ he.2)
  apply hne
  apply O.le_antisymm _ _ _ hpos
  change O.le (K.mul (K.mul (K.mul A (K.add K.one A)) (K.add K.one M)) (K.mul (esym K o (j + 1)) (esym K o (j + 1))))
    (K.mul (K.mul (K.mul A A) M) (K.mul (esym K o (j + 1)) (esym K o (j + 1)))) at h
  have h2 := O.add_le_add _ _ _ _ h (O.le_refl (K.neg (K.mul (K.mul (K.mul A A) M) (K.mul (esym K o (j + 1)) (esym K o (j + 1))))))
  exact congr_le K O (by lib_ring) (by lib_ring) h2

/-- **Strict Newton**: positive entries, not all equal, k = j + 1 ≤ n − 1. -/
theorem newton_strict (hdec : ∀ a : R, a = K.zero ∨ a ≠ K.zero) (h10 : K.one ≠ K.zero) (j m : Nat) (l : List R)
    (hl : l.length = j + 1 + (m + 1)) (hx : ∀ x, List.Mem x l → O.le K.zero x ∧ x ≠ K.zero)
    (hd : ∃ a b, List.Mem a l ∧ List.Mem b l ∧ a ≠ b) :
    K.mul (K.mul (K.mul (castN K (j + 1)) (castN K (j + 2))) (castN K (m + 1 + 1))) (K.mul (esym K l j) (esym K l (j + 2)))
      ≠ K.mul (K.mul (K.mul (castN K (j + 1)) (castN K (j + 1))) (castN K (m + 1))) (K.mul (esym K l (j + 1)) (esym K l (j + 1))) := by
  have hc := cert K j (m + 1) l hl
  have hPS : PS K (fun o => TT K o (j + 2) (j + 1)) l ≠ K.zero := by
    apply PS_pos K O hdec h10 (fun x => O.le K.zero x ∧ x ≠ K.zero) l _ hx _ hd
    intro o hPo ho
    cases j with
    | zero =>
      exact ⟨TT0_nonneg K O o, by
        have : TT K o 2 1 = K.one := by
          unfold TT; rw [eh_one, show (2 : Nat) = 0 + 2 from rfl, eh_esym K o 0, esym_zero]; lib_ring
        rw [this]; exact h10⟩
    | succ j' =>
      have hlen : o.length = j' + 1 + m := Nat.succ.inj ((Nat.succ.inj (ho.trans hl)).trans (Nat.succ_add (j' + 1) m))
      exact ⟨TT_nonneg_of K O o j' (lc_of_ni K O h10 j' m o (newton_all K O h10 j' m o hlen)), L_pos K O h10 o hPo j' m hlen⟩
  intro e
  rw [e] at hc
  have : K.mul (castN K (j + 1)) (PS K (fun o => TT K o (j + 2) (j + 1)) l) = K.zero := by
    lib_lc K [hc] [K.neg K.one]
  exact mul_ne K O _ _ (LibNewtonK2.castN_succ_ne_zero K O h10 j) hPS this

end LibNewtonStrict

#print axioms LibNewtonStrict.SS_pos
#print axioms LibNewtonStrict.PS_pos
#print axioms LibNewtonStrict.L_pos
#print axioms LibNewtonStrict.newton_strict

#print axioms LibNewtonStrict.sq_pos
#print axioms LibNewtonStrict.SS_nonnegP
#print axioms LibNewtonStrict.PS_nonnegP
#print axioms LibNewtonStrict.all_or_exists

/-
  hodge/GpSplit.lean — T41 cycle 1914 (goal G862a, structure side): for any indecomposable F at modulus M = 2k,
  the only splitting of the doubled character G = M :: 2·F (modulus 2M) into two nonempty balanced parts is
  {M} ⊔ 2·F. With F = F_p (M = 14p) this is the split of G_p = 2F_p ∪ {m/2} used in G862.

  Proof: a part containing M is balanced iff the rest is (GcdHand.rest_bal_even); a doubled list 2·X balanced at
  2M gives X balanced at M (every unit t of M is a unit of 2M: t odd, gcd(t, 2M) odd divides M; tsum of 2·X at 2M
  is 2·tsum of X at M, FamDouble.tsum_map2); so a splitting gives a balanced splitting of F, which is trivial.

  Lean 4 core plus hodge/FamDouble, hodge/UnitMul, hodge/APPairIrrGen, hodge/FamIndec3, lib/Semi (lib_nat);
  hand proofs, no axioms.
-/
import hodge.FamDouble
import hodge.UnitMul
import hodge.APPairIrrGen
import hodge.FamIndec3

namespace GpSplit
open Indecomp ModHand GcdHand APPair1 FamBal FamDouble TorsionImage APPairIrrGen

theorem double_inj : ∀ a b : Nat, a + a = b + b → a = b
  | 0, 0, _ => rfl
  | 0, _ + 1, h => Nat.noConfusion h
  | _ + 1, 0, h => Nat.noConfusion h
  | a + 1, b + 1, h => by
    have h2 : (a + a) + 2 = (b + b) + 2 := calc
      (a + a) + 2 = (a + 1) + (a + 1) := by lib_nat
      _ = (b + 1) + (b + 1) := h
      _ = (b + b) + 2 := by lib_nat
    exact congrArg (· + 1) (double_inj a b (add_right_cancel' (a + a) (b + b) 2 h2))

/-- a unit of 2k is a unit of 4k -/
theorem unit_double (k t : Nat) (hg : Nat.gcd t (k + k) = 1) : Nat.gcd t ((k + k) + (k + k)) = 1 := by
  obtain ⟨c, hc⟩ := parity t
  cases hc with
  | inl e =>
    have ⟨d, hd⟩ := dvd_gcd 2 t (k + k) ⟨c, e⟩ ⟨k, by lib_nat⟩
    rw [hg] at hd
    exact (one_eq_mul 2 d hd (Nat.le_refl 2)).elim
  | inr e =>
    obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := UnitMul.gcd_dvd t ((k + k) + (k + k))
    generalize Nat.gcd t ((k + k) + (k + k)) = g at hi hj ⊢
    obtain ⟨a, ha⟩ := parity g
    cases ha with
    | inl ga =>
      rw [ga, e] at hi
      exact (odd_ne_even c (a * i) (by rw [hi]; lib_nat)).elim
    | inr ga =>
      obtain ⟨b, hb⟩ := parity j
      cases hb with
      | inr jb =>
        rw [ga, jb] at hj
        exact (odd_ne_even (2 * a * b + a + b) (k + k)
          (by rw [show 2 * (k + k) = (k + k) + (k + k) by lib_nat, hj]; lib_nat)).elim
      | inl jb =>
        rw [jb] at hj
        have hM : k + k = g * b := double_inj _ _ (by rw [hj]; lib_nat)
        have ⟨d, hd⟩ := dvd_gcd g t (k + k) ⟨i, hi⟩ ⟨b, hM⟩
        rw [hg] at hd
        exact UnitMul.one_of_dvd_one g d hd

theorem all_app (P : Nat → Bool) : ∀ l1 l2 : List Nat, l1.all P = true → l2.all P = true → (l1 ++ l2).all P = true
  | [], _, _, h2 => h2
  | x :: l1, l2, h1, h2 => by
    have h1' : (P x && l1.all P) = true := h1
    cases hx : P x with
    | false => rw [hx] at h1'; exact Bool.noConfusion h1'
    | true =>
      rw [hx] at h1'
      show (P x && (l1 ++ l2).all P) = true
      rw [hx, all_app P l1 l2 h1' h2]; rfl

theorem all_range (pr P : Nat → Bool) : ∀ M, (∀ t, t < M → pr t = true → P t = true) →
    ((List.range M).filter pr).all P = true
  | 0, _ => rfl
  | M + 1, h => by
    rw [range_succ' M, filter_append' pr (List.range M) [M]]
    apply all_app
    · exact all_range pr P M (fun t ht hp => h t (Nat.lt_succ_of_lt ht) hp)
    · cases hM : pr M with
      | false =>
        have e : [M].filter pr = [] := by
          show (match pr M with | true => M :: [].filter pr | false => [].filter pr) = _; rw [hM]; rfl
        rw [e]; rfl
      | true =>
        have e : [M].filter pr = [M] := by
          show (match pr M with | true => M :: [].filter pr | false => [].filter pr) = _; rw [hM]; rfl
        rw [e]
        show (P M && true) = true
        rw [h M (Nat.lt_succ_self M) hM]; rfl

/-- 2·X balanced at 4k ⇒ X balanced at 2k -/
theorem half (k : Nat) (hk : 0 < k) (X : List Nat) (h : bal ((k + k) + (k + k)) (X.map (fun x => 2 * x)) = true) :
    bal (k + k) X = true := by
  have hM : 0 < k + k := Nat.lt_of_lt_of_le hk (Nat.le_add_right k k)
  unfold bal FermatPrime.units
  apply all_range
  intro t ht hp
  have hg : Nat.gcd t (k + k) = 1 := Nat.eq_of_beq_eq_true hp
  have e := FamIndec3.bal_unit _ t _ h (Nat.lt_of_lt_of_le ht (Nat.le_add_right _ _)) (unit_double k t hg)
  rw [show (k + k) + (k + k) = 2 * (k + k) by lib_nat, tsum_map2 (k + k) t hM X, len_map] at e
  have e2 : (tsum (k + k) t X + tsum (k + k) t X) + (tsum (k + k) t X + tsum (k + k) t X)
      = X.length * (k + k) + X.length * (k + k) := calc
    _ = 2 * tsum (k + k) t X + 2 * tsum (k + k) t X := by lib_nat
    _ = X.length * (2 * (k + k)) := e
    _ = X.length * (k + k) + X.length * (k + k) := by lib_nat
  rw [double_inj _ _ e2]
  exact beq_refl' _

theorem mem_fm (x : Nat) : ∀ (L : List (List Nat × List Nat)) (A B : List Nat),
    (A, B) ∈ L.flatMap (fun p => [(x :: p.1, p.2), (p.1, x :: p.2)]) →
    ∃ A' B', (A', B') ∈ L ∧ ((A = x :: A' ∧ B = B') ∨ (A = A' ∧ B = x :: B'))
  | [], _, _, h => by cases h
  | p :: L, A, B, h => by
    have h' : (A, B) ∈ (x :: p.1, p.2) :: (p.1, x :: p.2) :: L.flatMap (fun p => [(x :: p.1, p.2), (p.1, x :: p.2)]) := h
    cases h' with
    | head => exact ⟨p.1, p.2, List.Mem.head _, Or.inl ⟨rfl, rfl⟩⟩
    | tail _ h2 =>
      cases h2 with
      | head => exact ⟨p.1, p.2, List.Mem.head _, Or.inr ⟨rfl, rfl⟩⟩
      | tail _ h3 =>
        have ⟨A', B', hm, hc⟩ := mem_fm x L A B h3
        exact ⟨A', B', List.Mem.tail _ hm, hc⟩

theorem mem_mapP (g : Nat → Nat) : ∀ (L : List (List Nat × List Nat)) (A B : List Nat),
    (A, B) ∈ L.map (fun p => (p.1.map g, p.2.map g)) → ∃ A0 B0, (A0, B0) ∈ L ∧ A = A0.map g ∧ B = B0.map g
  | [], _, _, h => by cases h
  | p :: L, A, B, h => by
    have h' : (A, B) ∈ (p.1.map g, p.2.map g) :: L.map (fun p => (p.1.map g, p.2.map g)) := h
    cases h' with
    | head => exact ⟨p.1, p.2, List.Mem.head _, rfl, rfl⟩
    | tail _ h2 =>
      have ⟨A0, B0, hm, e1, e2⟩ := mem_mapP g L A B h2
      exact ⟨A0, B0, List.Mem.tail _ hm, e1, e2⟩

theorem all_memG {α : Type} (P : α → Bool) : ∀ (l : List α), l.all P = true → ∀ r, r ∈ l → P r = true
  | [], _, _, h => nomatch h
  | x :: l, hl, r, hr => by
    have hx : P x = true ∧ l.all P = true := by
      cases e1 : P x with
      | false => rw [show (x :: l).all P = (P x && l.all P) from rfl, e1] at hl; exact nomatch hl
      | true => rw [show (x :: l).all P = (P x && l.all P) from rfl, e1] at hl; exact ⟨rfl, hl⟩
    cases hr with
    | head => exact hx.1
    | tail _ h' => exact all_memG P l hx.2 r h'

theorem empty_or (A0 B0 : List Nat) (h : (A0.isEmpty || B0.isEmpty || !(true && true)) = true) : A0 = [] ∨ B0 = [] := by
  cases A0 with
  | nil => exact Or.inl rfl
  | cons a l =>
    cases B0 with
    | nil => exact Or.inr rfl
    | cons b l' => exact Bool.noConfusion h

/-- **The only balanced splitting of M :: 2·F (F indecomposable at M = 2k) is {M} ⊔ 2·F.** -/
theorem gp_split (k : Nat) (hk : 0 < k) (F A B : List Nat) (hF : indec (k + k) F = true)
    (hs : (A, B) ∈ splits ((k + k) :: F.map (fun x => 2 * x)))
    (hA : bal ((k + k) + (k + k)) A = true) (hB : bal ((k + k) + (k + k)) B = true)
    (hAn : A ≠ []) (hBn : B ≠ []) : A = [k + k] ∨ B = [k + k] := by
  have hM : 0 < k + k := Nat.lt_of_lt_of_le hk (Nat.le_add_right k k)
  rw [splits_eq] at hs
  obtain ⟨A', B', hm, hc⟩ := mem_fm (k + k) _ A B hs
  rw [splits_map] at hm
  obtain ⟨A0, B0, h0, e1, e2⟩ := mem_mapP (fun x => 2 * x) _ A' B' hm
  have hi := all_memG _ (splits F) hF (A0, B0) (by rw [splits_eq]; exact h0)
  have hi' : (A0.isEmpty || B0.isEmpty || !(bal (k + k) A0 && bal (k + k) B0)) = true := hi
  rcases hc with ⟨ea, eb⟩ | ⟨ea, eb⟩
  · subst ea eb e1 e2
    rw [half k hk A0 (rest_bal_even (k + k) hM _ hA), half k hk B0 hB] at hi'
    rcases empty_or A0 B0 hi' with h | h
    · subst h; exact Or.inl rfl
    · subst h; exact (hBn rfl).elim
  · subst ea eb e1 e2
    rw [half k hk A0 hA, half k hk B0 (rest_bal_even (k + k) hM _ hB)] at hi'
    rcases empty_or A0 B0 hi' with h | h
    · subst h; exact (hAn rfl).elim
    · subst h; exact Or.inr rfl

-- the case p = 5: F_5 = fam 5 1 is indecomposable at 70, so G_5 = 70 :: 2·F_5 splits only as {70} ⊔ 2·F_5
set_option maxRecDepth 100000 in
theorem f5_indec : indec (35 + 35) (fam 5 1) = true := rfl

theorem g5_split (A B : List Nat) (hs : (A, B) ∈ splits ((35 + 35) :: (fam 5 1).map (fun x => 2 * x)))
    (hA : bal ((35 + 35) + (35 + 35)) A = true) (hB : bal ((35 + 35) + (35 + 35)) B = true)
    (hAn : A ≠ []) (hBn : B ≠ []) : A = [35 + 35] ∨ B = [35 + 35] :=
  gp_split 35 (Nat.succ_pos 34) (fam 5 1) A B f5_indec hs hA hB hAn hBn

end GpSplit

#print axioms GpSplit.double_inj
#print axioms GpSplit.unit_double
#print axioms GpSplit.all_app
#print axioms GpSplit.all_range
#print axioms GpSplit.half
#print axioms GpSplit.mem_fm
#print axioms GpSplit.mem_mapP
#print axioms GpSplit.all_memG
#print axioms GpSplit.empty_or
#print axioms GpSplit.gp_split
#print axioms GpSplit.f5_indec
#print axioms GpSplit.g5_split

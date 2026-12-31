/-
  Line Turing machines ↔ register machines, part 1. found/RegIf —
  conditionals in the structured register language (found/RegComp1):
  `if r ≠ 0 then P` runs P once when r is non-zero (a copy of r is used
  as a one-shot loop guard), with the specification transported from P;
  frame conditions are preserved.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.RegComp2

namespace Found

namespace RC

/-- if r ≠ 0 then P (scratch t, which P must not touch) -/
def ifNZ (r t : Nat) (P : Prog) : Prog := .seq (copy r t (t + 1)) (.loop t (.seq (clear t) P))

/-- the one-shot loop: if the guard is non-zero, P runs once -/
theorem once_spec (t : Nat) (P : Prog) (s : Store) (Q : Store → Prop)
    (hP : ∀ s0, s0 t = 0 → (∀ q, q ≠ t → s0 q = s q) → ∃ s1, Run P s0 s1 ∧ s1 t = 0 ∧ Q s1) (ht : s t ≠ 0) :
    ∃ s', Run (.loop t (.seq (clear t) P)) s s' ∧ Q s' :=
  match clear_ex t s with
  | ⟨s0, r0, h0, f0⟩ => match hP s0 h0 f0 with
    | ⟨s1, r1, h1, q1⟩ => ⟨s1, .loopS ht (.seq r0 r1) (.loopZ h1), q1⟩

theorem once_skip (t : Nat) (P : Prog) (s : Store) (ht : s t = 0) : Run (.loop t (.seq (clear t) P)) s s := .loopZ ht

/-- the body of the halving loop on registers r (input), h (quotient), b (bit), f, t (scratch) -/
def halveBody (r h b f t : Nat) : Prog :=
  .seq (.dec r) (.seq (clear f) (.seq (.inc f)
    (.seq (ifNZ b t (.seq (.dec f) (.seq (clear b) (.inc h)))) (ifNZ f t (.inc b)))))

/-- a general frame-preserving specification for ifNZ: if r ≠ 0 the effect of P, otherwise nothing,
  with the scratch registers t, t+1 changed -/
theorem ifNZ_spec (r t : Nat) (P : Prog) (hrt : r ≠ t) (hrt1 : r ≠ t + 1) (s : Store) (Q : Store → Prop)
    (hP : s r ≠ 0 → ∀ s0, s0 t = 0 → (∀ q, q ≠ t → q ≠ t + 1 → s0 q = s q) → s0 (t + 1) = 0 →
      ∃ s1, Run P s0 s1 ∧ s1 t = 0 ∧ Q s1)
    (hskip : ∀ s0, s r = 0 → (∀ q, q ≠ t → q ≠ t + 1 → s0 q = s q) → Q s0) :
    ∃ s', Run (ifNZ r t P) s s' ∧ Q s' := by
  match copy_spec r t (t + 1) hrt hrt1 (fun e => Nat.succ_ne_self t e.symm) s with
  | ⟨s1, r1, h1t, _, h1t1, f1⟩ =>
    match Nat.decEq (s r) 0 with
    | isTrue hz => exact ⟨s1, .seq r1 (once_skip t P s1 (h1t.trans hz)), hskip s1 hz f1⟩
    | isFalse hnz =>
      match once_spec t P s1 Q (fun s0 h0 f0 => hP hnz s0 h0 (fun q qt qt1 => (f0 q qt).trans (f1 q qt qt1))
          ((f0 (t + 1) (Nat.succ_ne_self t)).trans h1t1)) (fun e => hnz (h1t.symm.trans e)) with
      | ⟨s', r', q'⟩ => exact ⟨s', .seq r1 r', q'⟩

/-- registers outside [B, B+6) -/
def Out (B q : Nat) : Prop := q < B ∨ B + 6 ≤ q

theorem out_ne {B q : Nat} (h : Out B q) (i : Nat) (hi : i < 6) : q ≠ B + i := fun e => by
  cases h with
  | inl h => exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h (e ▸ Nat.le_add_right B i))
  | inr h => exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (e ▸ Nat.add_lt_add_left hi B) h)

/-- one round of halving: r −1, and (2h + b) +1 with b ∈ {0,1} -/
theorem halveBody_spec (B : Nat) (s : Store) (_ : s B ≠ 0) (hb : s (B + 2) = 0 ∨ s (B + 2) = 1) :
    ∃ s', Run (halveBody B (B + 1) (B + 2) (B + 3) (B + 4)) s s' ∧ s' B = s B - 1 ∧
      2 * s' (B + 1) + s' (B + 2) = 2 * s (B + 1) + s (B + 2) + 1 ∧ (s' (B + 2) = 0 ∨ s' (B + 2) = 1) ∧
      ∀ q, Out B q → s' q = s q := by
  let s1 := upd s B (s B - 1)
  match clear_ex (B + 3) s1 with
  | ⟨s2, r2, h2, f2⟩ =>
    let s3 := upd s2 (B + 3) (s2 (B + 3) + 1)
    have n02 : B ≠ B + 2 := fun e => ne_off B (nelit 0 2 rfl) (by rw [Nat.add_zero]; exact e)
    have n03 : B ≠ B + 3 := fun e => ne_off B (nelit 0 3 rfl) (by rw [Nat.add_zero]; exact e)
    have n01 : B ≠ B + 1 := fun e => ne_off B (nelit 0 1 rfl) (by rw [Nat.add_zero]; exact e)
    have v3B : s3 B = s B - 1 := by
      show upd s2 (B + 3) _ B = _
      rw [upd_ne _ _ _ _ n03, f2 B n03]; exact upd_eq s B _
    have v3h : s3 (B + 1) = s (B + 1) := by
      show upd s2 (B + 3) _ (B + 1) = _
      rw [upd_ne _ _ _ _ (ne_off B (nelit 1 3 rfl)), f2 _ (ne_off B (nelit 1 3 rfl))]
      exact upd_ne s B _ (B + 1) (fun e => n01 e.symm)
    have v3b : s3 (B + 2) = s (B + 2) := by
      show upd s2 (B + 3) _ (B + 2) = _
      rw [upd_ne _ _ _ _ (ne_off B (nelit 2 3 rfl)), f2 _ (ne_off B (nelit 2 3 rfl))]
      exact upd_ne s B _ (B + 2) (fun e => n02 e.symm)
    have v3f : s3 (B + 3) = 1 := by
      show upd s2 (B + 3) (s2 (B + 3) + 1) (B + 3) = 1
      rw [upd_eq, h2]
    have v3o : ∀ q, Out B q → s3 q = s q := fun q hq => by
      show upd s2 (B + 3) _ q = _
      rw [upd_ne _ _ _ _ (out_ne hq 3 (ltlit 3 6 rfl)), f2 q (out_ne hq 3 (ltlit 3 6 rfl))]
      exact upd_ne s B _ q (by have := out_ne hq 0 (ltlit 0 6 rfl); rw [Nat.add_zero] at this; exact this)
    have r3 : Run (.seq (.dec B) (.seq (clear (B + 3)) (.inc (B + 3)))) s s3 := .seq .dec (.seq r2 .inc)
    have n4 : ∀ i, i < 4 → B + i ≠ B + 4 := fun i hi e => by
      have h' := add_cancel' B e
      rw [h'] at hi
      exact Nat.lt_irrefl _ hi
    have n5 : ∀ i, i < 4 → B + i ≠ B + 4 + 1 := fun i hi e => by
      have h' := add_cancel' B (show B + i = B + 5 from e)
      rw [h'] at hi
      exact Nat.lt_irrefl _ (Nat.lt_trans hi (ltlit 4 5 rfl))
    cases hb with
    | inl b0 =>
      -- the bit is 0: the first conditional is skipped, the second sets the bit
      match ifNZ_spec (B + 2) (B + 4) (.seq (.dec (B + 3)) (.seq (clear (B + 2)) (.inc (B + 1))))
          (n4 2 (ltlit 2 4 rfl)) (n5 2 (ltlit 2 4 rfl)) s3 (fun s4 => ∀ q, q ≠ B + 4 → q ≠ B + 4 + 1 → s4 q = s3 q)
          (fun hnz => absurd (v3b.trans b0) hnz) (fun s0 _ f0 => f0) with
      | ⟨s4, r4, f4⟩ =>
        match ifNZ_spec (B + 3) (B + 4) (.inc (B + 2)) (n4 3 (ltlit 3 4 rfl)) (n5 3 (ltlit 3 4 rfl)) s4
            (fun s5 => s5 (B + 2) = 1 ∧ ∀ q, q ≠ B + 2 → q ≠ B + 4 → q ≠ B + 4 + 1 → s5 q = s4 q)
            (fun _ s0 h0 f0 _ => ⟨upd s0 (B + 2) (s0 (B + 2) + 1), .inc,
                by rw [upd_ne _ _ _ _ (fun e => n4 2 (ltlit 2 4 rfl) e.symm)]; exact h0,
                by rw [upd_eq, f0 _ (n4 2 (ltlit 2 4 rfl)) (n5 2 (ltlit 2 4 rfl)), f4 _ (n4 2 (ltlit 2 4 rfl)) (n5 2 (ltlit 2 4 rfl)), v3b, b0],
                fun q q2 q4 q5 => by rw [upd_ne _ _ _ _ q2, f0 q q4 q5]⟩)
            (fun _ hz _ => absurd ((f4 _ (n4 3 (ltlit 3 4 rfl)) (n5 3 (ltlit 3 4 rfl))).symm.trans hz) (fun e => Nat.noConfusion (v3f.symm.trans e))) with
        | ⟨s5, r5, b5, f5⟩ =>
          have g : ∀ q, q ≠ B + 2 → q ≠ B + 4 → q ≠ B + 4 + 1 → s5 q = s3 q := fun q a c d => (f5 q a c d).trans (f4 q c d)
          refine ⟨s5, .seq (.dec) (.seq r2 (.seq .inc (.seq r4 r5))), ?_, ?_, Or.inr b5, ?_⟩
          · rw [g B n02 (n4 0 (ltlit 0 4 rfl)) (n5 0 (ltlit 0 4 rfl)), v3B]
          · rw [g (B + 1) (ne_off B (nelit 1 2 rfl)) (n4 1 (ltlit 1 4 rfl)) (n5 1 (ltlit 1 4 rfl)), v3h, b5, b0]
          · intro q hq
            rw [g q (out_ne hq 2 (ltlit 2 6 rfl)) (out_ne hq 4 (ltlit 4 6 rfl)) (out_ne hq 5 (ltlit 5 6 rfl)), v3o q hq]
    | inr b1 =>
      -- the bit is 1: the first conditional clears it and increments the quotient, the second is skipped
      match ifNZ_spec (B + 2) (B + 4) (.seq (.dec (B + 3)) (.seq (clear (B + 2)) (.inc (B + 1))))
          (n4 2 (ltlit 2 4 rfl)) (n5 2 (ltlit 2 4 rfl)) s3
          (fun s4 => s4 (B + 3) = 0 ∧ s4 (B + 2) = 0 ∧ s4 (B + 1) = s3 (B + 1) + 1 ∧
            ∀ q, q ≠ B + 1 → q ≠ B + 2 → q ≠ B + 3 → q ≠ B + 4 → q ≠ B + 4 + 1 → s4 q = s3 q)
          (fun _ s0 h0 f0 _ => by
            let u1 := upd s0 (B + 3) (s0 (B + 3) - 1)
            match clear_ex (B + 2) u1 with
            | ⟨u2, ru2, hu2, fu2⟩ =>
              refine ⟨upd u2 (B + 1) (u2 (B + 1) + 1), .seq .dec (.seq ru2 .inc), ?_, ?_, ?_, ?_, ?_⟩
              · rw [upd_ne _ _ _ _ (fun e => n4 1 (ltlit 1 4 rfl) e.symm), fu2 _ (fun e => n4 2 (ltlit 2 4 rfl) e.symm)]
                exact (upd_ne s0 (B + 3) _ (B + 4) (fun e => n4 3 (ltlit 3 4 rfl) e.symm)).trans h0
              · rw [upd_ne _ _ _ _ (ne_off B (nelit 3 1 rfl)), fu2 _ (ne_off B (nelit 3 2 rfl))]
                show upd s0 (B + 3) (s0 (B + 3) - 1) (B + 3) = 0
                rw [upd_eq, f0 _ (n4 3 (ltlit 3 4 rfl)) (n5 3 (ltlit 3 4 rfl)), v3f]
              · rw [upd_ne _ _ _ _ (ne_off B (nelit 2 1 rfl)), hu2]
              · rw [upd_eq, fu2 _ (ne_off B (nelit 1 2 rfl))]
                show upd s0 (B + 3) _ (B + 1) + 1 = _
                rw [upd_ne _ _ _ _ (ne_off B (nelit 1 3 rfl)), f0 _ (n4 1 (ltlit 1 4 rfl)) (n5 1 (ltlit 1 4 rfl))]
              · intro q q1 q2 q3 q4 q5
                rw [upd_ne _ _ _ _ q1, fu2 q q2]
                show upd s0 (B + 3) _ q = _
                rw [upd_ne _ _ _ _ q3, f0 q q4 q5])
          (fun _ hz _ => absurd (v3b.symm.trans hz) (fun e => Nat.noConfusion (b1.symm.trans e))) with
      | ⟨s4, r4, h4f, h4b, h4h, f4⟩ =>
        match ifNZ_spec (B + 3) (B + 4) (.inc (B + 2)) (n4 3 (ltlit 3 4 rfl)) (n5 3 (ltlit 3 4 rfl)) s4
            (fun s5 => ∀ q, q ≠ B + 4 → q ≠ B + 4 + 1 → s5 q = s4 q)
            (fun hnz => absurd h4f hnz) (fun _ _ f0 => f0) with
        | ⟨s5, r5, f5⟩ =>
          have g : ∀ q, q ≠ B + 4 → q ≠ B + 4 + 1 → s5 q = s4 q := f5
          refine ⟨s5, .seq (.dec) (.seq r2 (.seq .inc (.seq r4 r5))), ?_, ?_, ?_, ?_⟩
          · rw [g B (n4 0 (ltlit 0 4 rfl)) (n5 0 (ltlit 0 4 rfl)),
              f4 B n01 n02 n03 (n4 0 (ltlit 0 4 rfl)) (n5 0 (ltlit 0 4 rfl)), v3B]
          · rw [g (B + 1) (n4 1 (ltlit 1 4 rfl)) (n5 1 (ltlit 1 4 rfl)), g (B + 2) (n4 2 (ltlit 2 4 rfl)) (n5 2 (ltlit 2 4 rfl)),
              h4h, h4b, v3h, b1]
            show 2 * (s (B + 1) + 1) + 0 = 2 * s (B + 1) + 1 + 1
            rw [Nat.mul_succ, Nat.add_zero]
          · exact Or.inl ((g (B + 2) (n4 2 (ltlit 2 4 rfl)) (n5 2 (ltlit 2 4 rfl))).trans h4b)
          · intro q hq
            rw [g q (out_ne hq 4 (ltlit 4 6 rfl)) (out_ne hq 5 (ltlit 5 6 rfl)),
              f4 q (out_ne hq 1 (ltlit 1 6 rfl)) (out_ne hq 2 (ltlit 2 6 rfl)) (out_ne hq 3 (ltlit 3 6 rfl))
                (out_ne hq 4 (ltlit 4 6 rfl)) (out_ne hq 5 (ltlit 5 6 rfl)), v3o q hq]

/-- the halving loop: 2h + b grows by the input, which is consumed -/
theorem halve_loop (B : Nat) : (n : Nat) → (s : Store) → s B = n → (s (B + 2) = 0 ∨ s (B + 2) = 1) →
    ∃ s', Run (.loop B (halveBody B (B + 1) (B + 2) (B + 3) (B + 4))) s s' ∧ s' B = 0 ∧
      2 * s' (B + 1) + s' (B + 2) = 2 * s (B + 1) + s (B + 2) + n ∧ (s' (B + 2) = 0 ∨ s' (B + 2) = 1) ∧
      ∀ q, Out B q → s' q = s q
  | 0, s, h, hb => ⟨s, .loopZ h, h, rfl, hb, fun _ _ => rfl⟩
  | n + 1, s, h, hb =>
    match halveBody_spec B s (fun e => Nat.noConfusion (h.symm.trans e)) hb with
    | ⟨s1, r1, h1B, h1s, h1b, f1⟩ =>
      match halve_loop B n s1 (by rw [h1B, h]; rfl) h1b with
      | ⟨s', r', h'B, h's, h'b, f'⟩ => ⟨s', .loopS (fun e => Nat.noConfusion (h.symm.trans e)) r1 r', h'B,
          by rw [h's, h1s, Nat.add_assoc (2 * s (B + 1) + s (B + 2)) 1 n, Nat.add_comm 1 n], h'b,
          fun q hq => (f' q hq).trans (f1 q hq)⟩

/-- the store after one round of the doubling loop -/
def SD (s : Store) (x t : Nat) : Store :=
  upd (upd (upd s t (s t - 1)) x (upd s t (s t - 1) x + 1)) x (upd (upd s t (s t - 1)) x (upd s t (s t - 1) x + 1) x + 1)

theorem SD_t (s : Store) (x t : Nat) (h : x ≠ t) : SD s x t t = s t - 1 := by
  unfold SD
  rw [upd_ne _ _ _ _ (fun e => h e.symm), upd_ne _ _ _ _ (fun e => h e.symm), upd_eq]

theorem SD_x (s : Store) (x t : Nat) (h : x ≠ t) : SD s x t x = s x + 2 := by
  unfold SD
  rw [upd_eq, upd_eq, upd_ne _ _ _ _ h]

theorem SD_o (s : Store) (x t q : Nat) (qx : q ≠ x) (qt : q ≠ t) : SD s x t q = s q := by
  unfold SD
  rw [upd_ne _ _ _ _ qx, upd_ne _ _ _ _ qx, upd_ne _ _ _ _ qt]

/-- the loop t: (t −1, x +2) -/
theorem dbl_loop (x t : Nat) (h : x ≠ t) : (n : Nat) → (s : Store) → s t = n →
    ∃ s', Run (.loop t (.seq (.dec t) (.seq (.inc x) (.inc x)))) s s' ∧ s' t = 0 ∧ s' x = s x + 2 * n ∧
      ∀ q, q ≠ x → q ≠ t → s' q = s q
  | 0, s, hs => ⟨s, .loopZ hs, hs, rfl, fun _ _ _ => rfl⟩
  | n + 1, s, hs => by
    have r1 : Run (.seq (.dec t) (.seq (.inc x) (.inc x))) s (SD s x t) := .seq .dec (.seq .inc .inc)
    match dbl_loop x t h n (SD s x t) (by rw [SD_t s x t h, hs]; rfl) with
    | ⟨s', r', h't, h'x, f'⟩ =>
      refine ⟨s', .loopS (fun e => Nat.noConfusion (hs.symm.trans e)) r1 r', h't, ?_, fun q qx qt => ?_⟩
      · rw [h'x, SD_x s x t h, Nat.mul_succ, Nat.add_assoc, Nat.add_comm 2]
      · rw [f' q qx qt, SD_o s x t q qx qt]

/-- doubling: x := 2x, through the scratch register t -/
def dbl (x t : Nat) : Prog := .seq (clear t) (.seq (mvBack t x) (.loop t (.seq (.dec t) (.seq (.inc x) (.inc x)))))

theorem dbl_spec (x t : Nat) (h : x ≠ t) (s : Store) :
    ∃ s', Run (dbl x t) s s' ∧ s' x = 2 * s x ∧ s' t = 0 ∧ ∀ q, q ≠ x → q ≠ t → s' q = s q :=
  match clear_ex t s with
  | ⟨s1, r1, h1, f1⟩ => match mvBack_spec t x (fun e => h e.symm) (s1 x) s1 rfl with
    | ⟨s2, r2, h2x, h2t, f2⟩ => match dbl_loop x t h (s2 t) s2 rfl with
      | ⟨s3, r3, h3t, h3x, f3⟩ => ⟨s3, .seq r1 (.seq r2 r3), by
          rw [h3x, h2x, h2t, h1, Nat.zero_add, f1 x h, Nat.zero_add], h3t,
          fun q qx qt => by rw [f3 q qx qt, f2 q qt qx, f1 q qt]⟩

end RC

end Found

#print axioms Found.RC.once_spec
#print axioms Found.RC.once_skip
#print axioms Found.RC.ifNZ_spec
#print axioms Found.RC.halveBody_spec
#print axioms Found.RC.halve_loop
#print axioms Found.RC.dbl_loop
#print axioms Found.RC.dbl_spec
#print axioms Found.RC.out_ne
#print axioms Found.RC.SD_t
#print axioms Found.RC.SD_x
#print axioms Found.RC.SD_o

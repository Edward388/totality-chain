/-
  lib/acc/AccCubeAF.lean — T46 shared library (P vs NP cell 5' round 1693, route (u1'): the Alon–Füredi bound on the
  Boolean cube, which gives CGPT Theorem 11 directly). A function g on {0,1}^n (List Bool → R, head = first
  coordinate) has cube degree ≤ t (CDeg n t g) when g(b :: xs) = Q xs + b · R xs with Q of cube degree ≤ t and R of
  cube degree ≤ t − 1 (R = 0 on the cube when t = 0). cnt n g counts the points of {0,1}^n where g ≠ 0.
  **af_cube**: CDeg n t g and 0 < cnt n g ⇒ 2^(n − t) ≤ cnt n g (Alon–Füredi for the grid {0,1}^n, any commutative
  ring with decidable equality). Proof by induction on n with the three cases g(0,·) ≢ 0 ≢ g(1,·), g(0,·) ≡ 0 and
  g(1,·) ≡ 0 on the cube.
    cnt, EqOn, CDeg, cnt_congr, eqOn_refl, zero_of_cnt, cnt_neg, cdeg_zero, cdeg_add, cdeg_mono, sub_add_m, af_cube
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.RingTac

namespace LibAccCubeAF
open DetChain LibRing

variable {R : Type} [DecidableEq R] (K : CRing R)

/-- number of points of {0,1}^n where g ≠ 0. -/
def cnt : Nat → (List Bool → R) → Nat
  | 0, g => cond (decide (g [] = K.zero)) 0 1
  | n + 1, g => cnt n (fun xs => g (false :: xs)) + cnt n (fun xs => g (true :: xs))

/-- f = g on {0,1}^n. -/
def EqOn : Nat → (List Bool → R) → (List Bool → R) → Prop
  | 0, f, g => f [] = g []
  | n + 1, f, g => EqOn n (fun xs => f (false :: xs)) (fun xs => g (false :: xs)) ∧
      EqOn n (fun xs => f (true :: xs)) (fun xs => g (true :: xs))

/-- cube degree ≤ t. -/
def CDeg : Nat → Nat → (List Bool → R) → Prop
  | 0, _, _ => True
  | n + 1, t, g => ∃ Q Rr : List Bool → R, CDeg n t Q ∧
      (match t with
        | 0 => ∀ xs, Rr xs = K.zero
        | t' + 1 => CDeg n t' Rr) ∧
      ∀ xs, g (false :: xs) = Q xs ∧ g (true :: xs) = K.add (Q xs) (Rr xs)

theorem cnt_congr : ∀ (n : Nat) (f g : List Bool → R), EqOn n f g → cnt K n f = cnt K n g
  | 0, f, g, h => by show cond (decide (f [] = K.zero)) 0 1 = cond (decide (g [] = K.zero)) 0 1; rw [h]
  | n + 1, f, g, h => by
    show cnt K n _ + cnt K n _ = cnt K n _ + cnt K n _
    rw [cnt_congr n _ _ h.1, cnt_congr n _ _ h.2]

omit [DecidableEq R] in
theorem eqOn_all : ∀ (n : Nat) (f g : List Bool → R), (∀ xs, f xs = g xs) → EqOn n f g
  | 0, _, _, h => h []
  | n + 1, _, _, h => ⟨eqOn_all n _ _ (fun xs => h _), eqOn_all n _ _ (fun xs => h _)⟩

theorem zero_of_cnt : ∀ (n : Nat) (f : List Bool → R), cnt K n f = 0 → EqOn n f (fun _ => K.zero)
  | 0, f, h => by
    show f [] = K.zero
    cases hf : decide (f [] = K.zero) with
    | true => exact of_decide_eq_true hf
    | false =>
      have : cnt K 0 f = 1 := by show cond (decide (f [] = K.zero)) 0 1 = 1; rw [hf]; rfl
      rw [this] at h; exact Nat.noConfusion h
  | n + 1, f, h => by
    have h' : cnt K n (fun xs => f (false :: xs)) + cnt K n (fun xs => f (true :: xs)) = 0 := h
    exact ⟨zero_of_cnt n _ (Nat.eq_zero_of_add_eq_zero_right h'), zero_of_cnt n _ (Nat.eq_zero_of_add_eq_zero_left h')⟩

theorem cnt_neg : ∀ (n : Nat) (f : List Bool → R), cnt K n (fun xs => K.neg (f xs)) = cnt K n f
  | 0, f => by
    show cond (decide (K.neg (f []) = K.zero)) 0 1 = cond (decide (f [] = K.zero)) 0 1
    have e : decide (K.neg (f []) = K.zero) = decide (f [] = K.zero) := by
      cases h1 : decide (f [] = K.zero) with
      | true =>
        have h0 : f [] = K.zero := of_decide_eq_true h1
        apply decide_eq_true; rw [h0]; lib_ring
      | false =>
        apply decide_eq_false
        intro hn
        have h0 : f [] = K.zero := by
          have : f [] = K.neg (K.neg (f [])) := by lib_ring
          rw [this, hn]; lib_ring
        rw [decide_eq_true h0] at h1; exact Bool.noConfusion h1
    rw [e]
  | n + 1, f => by
    show cnt K n _ + cnt K n _ = cnt K n _ + cnt K n _
    rw [cnt_neg n (fun xs => f (false :: xs)), cnt_neg n (fun xs => f (true :: xs))]

omit [DecidableEq R] in
theorem cdeg_zero : ∀ (n s : Nat), CDeg K n s (fun _ => K.zero)
  | 0, _ => trivial
  | n + 1, s => by
    refine ⟨fun _ => K.zero, fun _ => K.zero, cdeg_zero n s, ?_, fun xs => ⟨rfl, by show K.zero = K.add K.zero K.zero; lib_ring⟩⟩
    cases s with
    | zero => exact fun _ => rfl
    | succ s' => exact cdeg_zero n s'

omit [DecidableEq R] in
theorem cdeg_congr : ∀ (n t : Nat) (f g : List Bool → R), (∀ xs, f xs = g xs) → CDeg K n t f → CDeg K n t g
  | 0, _, _, _, _, _ => trivial
  | _ + 1, _, f, g, he, ⟨Q, Rr, hQ, hR, hs⟩ =>
    ⟨Q, Rr, hQ, hR, fun xs => ⟨by rw [← he]; exact (hs xs).1, by rw [← he]; exact (hs xs).2⟩⟩

omit [DecidableEq R] in
theorem cdeg_add : ∀ (n t : Nat) (f g : List Bool → R), CDeg K n t f → CDeg K n t g →
    CDeg K n t (fun xs => K.add (f xs) (g xs))
  | 0, _, _, _, _, _ => trivial
  | n + 1, t, f, g, ⟨Q1, R1, hQ1, hR1, hs1⟩, ⟨Q2, R2, hQ2, hR2, hs2⟩ => by
    refine ⟨fun xs => K.add (Q1 xs) (Q2 xs), fun xs => K.add (R1 xs) (R2 xs), cdeg_add n t Q1 Q2 hQ1 hQ2, ?_, ?_⟩
    · cases t with
      | zero =>
        intro xs
        show K.add (R1 xs) (R2 xs) = K.zero
        rw [hR1 xs, hR2 xs]; lib_ring
      | succ t' => exact cdeg_add n t' R1 R2 hR1 hR2
    · intro xs
      refine ⟨?_, ?_⟩
      · show K.add (f (false :: xs)) (g (false :: xs)) = K.add (Q1 xs) (Q2 xs)
        rw [(hs1 xs).1, (hs2 xs).1]
      · show K.add (f (true :: xs)) (g (true :: xs)) = K.add (K.add (Q1 xs) (Q2 xs)) (K.add (R1 xs) (R2 xs))
        rw [(hs1 xs).2, (hs2 xs).2]
        generalize Q1 xs = a; generalize Q2 xs = b; generalize R1 xs = c; generalize R2 xs = d
        lib_ring

omit [DecidableEq R] in
theorem cdeg_mono : ∀ (n t : Nat) (f : List Bool → R), CDeg K n t f → CDeg K n (t + 1) f
  | 0, _, _, _ => trivial
  | n + 1, t, f, ⟨Q, Rr, hQ, hR, hs⟩ => by
    refine ⟨Q, Rr, cdeg_mono n t Q hQ, ?_, hs⟩
    cases t with
    | zero =>
      show CDeg K n 0 Rr
      exact cdeg_congr K n 0 _ _ (fun xs => (hR xs).symm) (cdeg_zero K n 0)
    | succ t' => exact cdeg_mono n t' Rr hR

omit [DecidableEq R] in
theorem eqOn_add_zero : ∀ (n : Nat) (Q Rr : List Bool → R), EqOn n Q (fun _ => K.zero) →
    EqOn n (fun xs => K.add (Q xs) (Rr xs)) Rr
  | 0, Q, Rr, h => by show K.add (Q []) (Rr []) = Rr []; rw [show Q [] = K.zero from h]; lib_ring
  | n + 1, _, _, h => ⟨eqOn_add_zero n _ _ h.1, eqOn_add_zero n _ _ h.2⟩

omit [DecidableEq R] in
theorem eqOn_neg_of_sum : ∀ (n : Nat) (Q Rr : List Bool → R), EqOn n (fun xs => K.add (Q xs) (Rr xs)) (fun _ => K.zero) →
    EqOn n Q (fun xs => K.neg (Rr xs))
  | 0, Q, Rr, h => by
    show Q [] = K.neg (Rr [])
    have h' : K.add (Q []) (Rr []) = K.zero := h
    have : Q [] = K.add (K.add (Q []) (Rr [])) (K.neg (Rr [])) := by lib_ring
    rw [this, h']; lib_ring
  | n + 1, _, _, h => ⟨eqOn_neg_of_sum n _ _ h.1, eqOn_neg_of_sum n _ _ h.2⟩

theorem sub_add_m : ∀ (a m : Nat), a + m - a = m
  | 0, m => Nat.zero_add m
  | a + 1, m => by
    show (a + 1 + m) - (a + 1) = m
    rw [show a + 1 + m = (a + m) + 1 by rw [Nat.add_assoc, Nat.add_comm 1 m, ← Nat.add_assoc], Nat.succ_sub_succ]
    exact sub_add_m a m

theorem sub_self_add : ∀ (n m : Nat), n - (n + m) = 0
  | 0, m => by rw [Nat.zero_add]; exact Nat.zero_sub m
  | n + 1, m => by
    rw [show n + 1 + m = (n + m) + 1 by rw [Nat.add_assoc, Nat.add_comm 1 m, ← Nat.add_assoc], Nat.succ_sub_succ]
    exact sub_self_add n m

theorem sub_zero_of_le (n t : Nat) (h : n ≤ t) : n - t = 0 := by
  obtain ⟨m, hm⟩ := Nat.le.dest h
  rw [← hm]; exact sub_self_add n m

/-- **Alon–Füredi on the Boolean cube.** -/
theorem af_cube : ∀ (n t : Nat) (g : List Bool → R), CDeg K n t g → 0 < cnt K n g → 2 ^ (n - t) ≤ cnt K n g
  | 0, t, g, _, hp => by rw [Nat.zero_sub]; exact hp
  | n + 1, t, g, ⟨Q, Rr, hQ, hR, hs⟩, hp => by
    have e0 : cnt K n (fun xs => g (false :: xs)) = cnt K n Q := cnt_congr K n _ _ (eqOn_all n _ _ (fun xs => (hs xs).1))
    have e1 : cnt K n (fun xs => g (true :: xs)) = cnt K n (fun xs => K.add (Q xs) (Rr xs)) :=
      cnt_congr K n _ _ (eqOn_all n _ _ (fun xs => (hs xs).2))
    show 2 ^ (n + 1 - t) ≤ cnt K n (fun xs => g (false :: xs)) + cnt K n (fun xs => g (true :: xs))
    rw [e0, e1]
    have hp' : 0 < cnt K n Q + cnt K n (fun xs => K.add (Q xs) (Rr xs)) := by
      have h2 : 0 < cnt K n (fun xs => g (false :: xs)) + cnt K n (fun xs => g (true :: xs)) := hp
      rw [e0, e1] at h2; exact h2
    cases t with
    | zero =>
      have hq : cnt K n (fun xs => K.add (Q xs) (Rr xs)) = cnt K n Q :=
        cnt_congr K n _ _ (eqOn_all n _ _ (fun xs => by show K.add (Q xs) (Rr xs) = Q xs; rw [hR xs]; lib_ring))
      rw [hq] at hp' ⊢
      have hc : 0 < cnt K n Q := by
        cases h0 : cnt K n Q with
        | zero => rw [h0] at hp'; exact hp'
        | succ c => exact Nat.succ_pos c
      have ih := af_cube n 0 Q hQ hc
      rw [Nat.sub_zero] at ih
      show 2 ^ (n + 1) ≤ _
      rw [Nat.pow_succ, Nat.mul_two]
      exact Nat.add_le_add ih ih
    | succ t' =>
      show 2 ^ (n + 1 - (t' + 1)) ≤ _
      rw [Nat.succ_sub_succ]
      cases hc0 : cnt K n Q with
      | zero =>
        rw [Nat.zero_add]
        rw [hc0, Nat.zero_add] at hp'
        have hz := zero_of_cnt K n Q hc0
        have hr : cnt K n (fun xs => K.add (Q xs) (Rr xs)) = cnt K n Rr := cnt_congr K n _ _ (eqOn_add_zero K n Q Rr hz)
        rw [hr] at hp' ⊢
        exact af_cube n t' Rr hR hp'
      | succ c0 =>
        cases hc1 : cnt K n (fun xs => K.add (Q xs) (Rr xs)) with
        | zero =>
          rw [Nat.add_zero, ← hc0]
          have hz := zero_of_cnt K n _ hc1
          have hq : cnt K n Q = cnt K n Rr := by
            rw [cnt_congr K n _ _ (eqOn_neg_of_sum K n Q Rr hz), cnt_neg]
          rw [hq]
          rw [hq] at hc0
          exact af_cube n t' Rr hR (by rw [hc0]; exact Nat.succ_pos c0)
        | succ c1 =>
          rw [← hc0, ← hc1]
          have hQ' := af_cube n (t' + 1) Q hQ (by rw [hc0]; exact Nat.succ_pos c0)
          have hS := af_cube n (t' + 1) _ (cdeg_add K n (t' + 1) Q Rr hQ (cdeg_mono K n t' Rr hR))
            (by rw [hc1]; exact Nat.succ_pos c1)
          cases Nat.lt_or_ge t' n with
          | inl hl =>
            obtain ⟨m, hm⟩ := Nat.le.dest hl
            rw [← hm] at hQ' hS ⊢
            rw [show t' + 1 + m - (t' + 1) = m from sub_add_m (t' + 1) m] at hQ' hS
            rw [show t' + 1 + m - t' = m + 1 by
              rw [Nat.add_assoc, sub_add_m t' (1 + m), Nat.add_comm]]
            rw [Nat.pow_succ, Nat.mul_two]
            exact Nat.add_le_add hQ' hS
          | inr hg =>
            rw [sub_zero_of_le n t' hg]
            exact Nat.le_trans (Nat.succ_le_succ (Nat.zero_le c0)) (Nat.le_trans (by rw [hc0]; exact Nat.le_refl _) (Nat.le_add_right _ _))

end LibAccCubeAF

#print axioms LibAccCubeAF.cnt_congr
#print axioms LibAccCubeAF.eqOn_all
#print axioms LibAccCubeAF.zero_of_cnt
#print axioms LibAccCubeAF.cnt_neg
#print axioms LibAccCubeAF.cdeg_zero
#print axioms LibAccCubeAF.cdeg_congr
#print axioms LibAccCubeAF.cdeg_add
#print axioms LibAccCubeAF.cdeg_mono
#print axioms LibAccCubeAF.eqOn_add_zero
#print axioms LibAccCubeAF.eqOn_neg_of_sum
#print axioms LibAccCubeAF.sub_add_m
#print axioms LibAccCubeAF.sub_self_add
#print axioms LibAccCubeAF.sub_zero_of_le
#print axioms LibAccCubeAF.af_cube

/-
  lib/acc/AccGatesLinAny.lean — T46 shared library, P vs NP cell 5' (round 1146). The linear gate lower bound with
  no side condition: if R + 1 MOD_3 gates with 0/1 weights on n inputs, XORed with a constant, compute the second
  count bit, then n <= 8*(R + 1) + 3 (gates_linear_any). A finite Boolean search (bad, allEqB) either certifies
  the distinct-support condition of LibAccGatesLin.gates_linear or finds two non-constant gates on the same support;
  those are merged into one gate with the XORed table (LibAccMergeSame.ev_tx), removing a gate (xsF_skip, xsF_upd),
  and the bound follows by induction on R.
    sk, sk_lt, xor_swap, xsF_skip, xsF_upd, allEqB, allEqB_t, allEqB_f, bad, bad_t, exB_true, gates_linear_any
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccGatesLin
import lib.acc.AccMergeSame
namespace LibAccGatesLinAny
set_option autoImplicit false
open LibAccDelta3 (T3 nc)
open LibAccSubXor (ev cntB bself bne)
open LibAccSubXorTop (xsF b2f)
open LibAccFacetCount (cntS xsF_congr)
open LibAccFacetList (cntS_eqOn)
open LibAccMergeSame (tx ev_tx)
open LibAccDegGe (exB_any exB_any_t exB_any_f)
open LibAccBandGates (exB_of)
open LibAccGatesLin (gates_linear)

/-- index map skipping b. -/
def sk (b h : Nat) : Nat := cond (Nat.blt h b) h (h + 1)

theorem sk_lt (b h : Nat) (l : h < b) : sk b h = h := by
  show cond (Nat.blt h b) h (h + 1) = h
  have e : Nat.blt h b = true := Nat.ble_eq_true_of_le l
  rw [e]; rfl

theorem xor_swap (a b c : Bool) : xor (xor a b) c = xor (xor a c) b := by
  cases a <;> cases b <;> cases c <;> rfl

/-- **Removing gate b from an XOR.** -/
theorem xsF_skip (F : Nat → (Nat → Bool) → Bool) (b : Nat) (y : Nat → Bool) : ∀ R, b ≤ R →
    xsF F (R + 1) y = xor (xsF (fun h => F (sk b h)) R y) (F b y)
  | R, h => by
    match Nat.eq_or_lt_of_le h with
    | .inl e =>
      rw [← e]
      show xor (xsF F b y) (F b y) = _
      rw [xsF_congr F (fun h => F (sk b h)) y b (fun g l => by rw [sk_lt b g l])]
    | .inr l =>
      match R, l with
      | 0, l0 => exact absurd l0 (Nat.not_lt_zero b)
      | R' + 1, l' =>
        show xor (xsF F (R' + 1) y) (F (R' + 1) y) = xor (xor (xsF (fun h => F (sk b h)) R' y) (F (sk b R') y)) (F b y)
        rw [xsF_skip F b y R' (Nat.le_of_lt_succ l')]
        have e : sk b R' = R' + 1 := by
          show cond (Nat.blt R' b) R' (R' + 1) = R' + 1
          cases a : Nat.blt R' b
          · rfl
          · exact absurd (Nat.lt_of_lt_of_le (Nat.le_of_ble_eq_true a) (Nat.le_of_lt_succ l')) (Nat.lt_irrefl R')
        rw [e, xor_swap]

/-- **Changing one gate by an XOR with v changes the whole XOR by v.** -/
theorem xsF_upd (F G : Nat → (Nat → Bool) → Bool) (a : Nat) (y : Nat → Bool) (v : Bool)
    (hG : ∀ h, h ≠ a → G h y = F h y) (ha : G a y = xor (F a y) v) : ∀ R, a < R →
    xsF G R y = xor (xsF F R y) v
  | 0, l => absurd l (Nat.not_lt_zero a)
  | R + 1, l => by
    show xor (xsF G R y) (G R y) = xor (xor (xsF F R y) (F R y)) v
    match Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l) with
    | .inl e =>
      rw [← e, ha, xsF_congr G F y a (fun h lh => hG h (Nat.ne_of_lt lh))]
      cases xsF F a y <;> cases F a y <;> cases v <;> rfl
    | .inr l' =>
      rw [xsF_upd F G a y v hG ha R l', hG R (Nat.ne_of_gt l')]
      cases xsF F R y <;> cases F R y <;> cases v <;> rfl

/-- Boolean check that two supports agree below n. -/
def allEqB (P Q : Nat → Bool) : Nat → Bool
  | 0 => true
  | k + 1 => allEqB P Q k && (P k == Q k)

theorem allEqB_t (P Q : Nat → Bool) : ∀ n, allEqB P Q n = true → ∀ j, j < n → P j = Q j
  | 0, _, j, l => absurd l (Nat.not_lt_zero j)
  | k + 1, h, j, l => by
    have h' : (allEqB P Q k && (P k == Q k)) = true := h
    match Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l) with
    | .inl e =>
      rw [e]
      revert h'; cases P k <;> cases Q k <;> cases allEqB P Q k <;> intro h <;> first | rfl | exact Bool.noConfusion h
    | .inr l' =>
      have a : allEqB P Q k = true := by revert h'; cases allEqB P Q k <;> intro h <;> first | rfl | exact Bool.noConfusion h
      exact allEqB_t P Q k a j l'

theorem allEqB_f (P Q : Nat → Bool) : ∀ n, allEqB P Q n = false → ∃ j, j < n ∧ P j ≠ Q j
  | 0, h => Bool.noConfusion h
  | k + 1, h => by
    have h' : (allEqB P Q k && (P k == Q k)) = false := h
    cases a : allEqB P Q k
    · obtain ⟨j, l, d⟩ := allEqB_f P Q k a
      exact ⟨j, Nat.lt_succ_of_lt l, d⟩
    · rw [a] at h'
      refine ⟨k, Nat.lt_succ_self k, fun e => ?_⟩
      rw [e] at h'; revert h'; cases Q k <;> intro h <;> exact Bool.noConfusion h

/-- a pair of gates violating the distinct-support condition. -/
def bad (n : Nat) (S : Nat → Nat → Bool) (t : Nat → T3) (g g' : Nat) : Bool :=
  !Nat.beq g g' && nc (t g) && nc (t g') && exB_any (S g) n && exB_any (S g') n && allEqB (S g) (S g') n

theorem bad_t (n : Nat) (S : Nat → Nat → Bool) (t : Nat → T3) (g g' : Nat) (h : bad n S t g g' = true) :
    g ≠ g' ∧ nc (t g) = true ∧ nc (t g') = true ∧ ∀ j, j < n → S g j = S g' j := by
  have h' : (!Nat.beq g g' && nc (t g) && nc (t g') && exB_any (S g) n && exB_any (S g') n && allEqB (S g) (S g') n) = true := h
  cases a1 : Nat.beq g g' <;> cases a2 : nc (t g) <;> cases a3 : nc (t g') <;> cases a4 : exB_any (S g) n <;>
    cases a5 : exB_any (S g') n <;> cases a6 : allEqB (S g) (S g') n <;> rw [a1, a2, a3, a4, a5, a6] at h' <;>
    first | exact Bool.noConfusion h' | skip
  refine ⟨fun e => ?_, rfl, rfl, allEqB_t _ _ n a6⟩
  rw [e, bself] at a1; exact Bool.noConfusion a1

theorem exB_true (P : Nat → Bool) (n : Nat) (h : ∃ j, j < n ∧ P j = true) : exB_any P n = true := by
  obtain ⟨j, l, p⟩ := h
  exact exB_of P j p n l

/-- **Linear gate lower bound without the distinct-support condition.** If R + 1 MOD_3 gates with 0/1 weights on n
  inputs, XORed with a constant c, compute the second count bit, then n <= 8*(R + 1) + 3. Gates on the same support
  are merged one pair at a time (induction on R). -/
theorem gates_linear_any (n : Nat) (c : Bool) : ∀ (R : Nat) (S : Nat → Nat → Bool) (t : Nat → T3),
    (∀ y : Nat → Bool, xsF (fun g y => ev (t g) (cntS (S g) y n)) (R + 1) y = xor c (b2f (cntB y n))) →
    n ≤ 8 * (R + 1) + 3
  | R, S, t, hC => by
    cases hs : exB_any (fun g => exB_any (fun g' => bad n S t g g') (R + 1)) (R + 1)
    · refine gates_linear n R S t c hC (fun g g' hg hg' hne n1 n2 e1 e2 => ?_)
      have nb := exB_any_f _ (R + 1) (exB_any_f _ (R + 1) hs g hg) g' hg'
      have nb' : (!Nat.beq g g' && nc (t g) && nc (t g') && exB_any (S g) n && exB_any (S g') n && allEqB (S g) (S g') n) = false := nb
      rw [bne g g' hne, n1, n2, exB_true _ n e1, exB_true _ n e2] at nb'
      exact allEqB_f _ _ n nb'
    · obtain ⟨g, hg, hb0⟩ := exB_any_t _ (R + 1) hs
      obtain ⟨g', hg', hb⟩ := exB_any_t _ (R + 1) hb0
      obtain ⟨hne, n1, n2, eq⟩ := bad_t n S t g g' hb
      have core : ∀ a b, a < b → b < R + 1 → (∀ j, j < n → S a j = S b j) → n ≤ 8 * (R + 1) + 3 := by
        intro a b lab lb eab
        match R, lb with
        | 0, lb0 => exact absurd (Nat.lt_of_lt_of_le lab (Nat.le_of_lt_succ lb0)) (Nat.not_lt_zero a)
        | R' + 1, lb1 =>
          let F : Nat → (Nat → Bool) → Bool := fun h y => ev (t h) (cntS (S h) y n)
          let S2 : Nat → Nat → Bool := fun h => S (sk b h)
          let t2 : Nat → T3 := fun h => cond (Nat.beq h a) (tx (t a) (t b)) (t (sk b h))
          have hC2 : ∀ y : Nat → Bool, xsF (fun h y => ev (t2 h) (cntS (S2 h) y n)) (R' + 1) y = xor c (b2f (cntB y n)) := by
            intro y
            have up := xsF_upd (fun h y => F (sk b h) y) (fun h y => ev (t2 h) (cntS (S2 h) y n)) a y (F b y)
              (fun h ne => by
                show ev (cond (Nat.beq h a) (tx (t a) (t b)) (t (sk b h))) _ = _
                rw [bne h a ne]; rfl)
              (by
                show ev (cond (Nat.beq a a) (tx (t a) (t b)) (t (sk b a))) (cntS (S (sk b a)) y n) = xor (F (sk b a) y) (F b y)
                rw [bself, sk_lt b a lab]
                show ev (tx (t a) (t b)) (cntS (S a) y n) = xor (ev (t a) (cntS (S a) y n)) (ev (t b) (cntS (S b) y n))
                rw [cntS_eqOn (S b) (S a) y n (fun j l => (eab j l).symm), ev_tx])
              (R' + 1) (Nat.lt_of_lt_of_le lab (Nat.le_of_lt_succ lb1))
            rw [up, ← xsF_skip F b y (R' + 1) (Nat.le_of_lt_succ lb1)]
            exact hC y
          exact Nat.le_trans (gates_linear_any n c R' S2 t2 hC2) (Nat.add_le_add_right (Nat.mul_le_mul_left 8 (Nat.le_succ (R' + 1))) 3)
      cases Nat.lt_or_ge g g' with
      | inl l => exact core g g' l hg' eq
      | inr ge =>
        exact core g' g (match Nat.eq_or_lt_of_le ge with
          | .inl e => absurd e.symm hne
          | .inr l => l) hg (fun j l => (eq j l).symm)

end LibAccGatesLinAny

#print axioms LibAccGatesLinAny.sk_lt
#print axioms LibAccGatesLinAny.xor_swap
#print axioms LibAccGatesLinAny.xsF_skip
#print axioms LibAccGatesLinAny.xsF_upd
#print axioms LibAccGatesLinAny.allEqB_t
#print axioms LibAccGatesLinAny.allEqB_f
#print axioms LibAccGatesLinAny.bad_t
#print axioms LibAccGatesLinAny.exB_true
#print axioms LibAccGatesLinAny.gates_linear_any

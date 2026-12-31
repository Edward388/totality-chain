/-
  lib/acc/AccGTZKill.lean — T46 shared library, P vs NP cell 5' (round 1676, route (o1) step 1): one mask that kills a
  term in a block for both its residues modulo m and the zero tests of its t forms. The key of a position u of block r
  (keyZ) codes, for every form q < t, the residue of its coefficient modulo m and whether the coefficient is positive,
  in base 2m. A most popular key has more than m positions when (2m)^t m < B, so mono_mask gives m + 1 positions with
  one key; dropping one of them (drop_one) leaves a mask with m trues that kills the residues (AccGTSigma.killB) and
  the zero test of every form (AccGTNorKill.killN): a form whose class coefficient is 0 has weight 0 on the whole mask,
  a form whose class coefficient is positive is positive at the dropped, now unmasked, position (zmask).
    bitP, keyZ, keyZ_lt, split_eq, val_lt, keyZ_inj, enc_congr, drop_one, beq_of_bit, zmask
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccGTNorKill
namespace LibAccGTZKill
set_option autoImplicit false
open LibMod (md dv md_lt)
open LibAccGTForms (enc enc_lt enc_inj pow_pos')
open LibAccGTMask (maskL maskAt cntPre cnt_of_mem mono_mask)
open LibAccGTSigma (killB keyT kill_of_mono allQ allQ_of)
open LibAccGTExp (anyR anyR_of)
open LibAccGTNorKill (killN maskL_ne)

/-- 1 for a positive coefficient, 0 for zero. -/
def bitP (x : Nat) : Nat := cond (Nat.beq x 0) 0 1

/-- the joint key: residues modulo m and positivity of the t coefficients, in base 2m. -/
def keyZ (m t B : Nat) (a : Nat → Nat → Nat) (r i u : Nat) : Nat :=
  enc (m + m) (fun q u => md m (a (i * t + q) (B * r + u)) + m * bitP (a (i * t + q) (B * r + u))) t u

theorem keyZ_lt (m t B : Nat) (hm : 0 < m) (a : Nat → Nat → Nat) (r i u : Nat) : keyZ m t B a r i u < (m + m) ^ t :=
  enc_lt (m + m) (Nat.add_pos_left hm m) _ u t

theorem split_eq (m x y b c : Nat) (hx : x < m) (hy : y < m) (h : x + m * b = y + m * c) : x = y ∧ b = c := by
  have h' : m * b + x = m * c + y := by rw [Nat.add_comm (m * b) x, Nat.add_comm (m * c) y]; exact h
  obtain ⟨e1, e2⟩ := LibMod.div_unique b c x y hx hy h'
  exact ⟨e2, e1⟩

theorem val_lt (m : Nat) (hm : 0 < m) (x : Nat) : md m x + m * bitP x < m + m := by
  have h1 : m * bitP x ≤ m := by
    unfold bitP
    cases Nat.beq x 0
    · show m * 1 ≤ m
      exact Nat.le_of_eq (Nat.mul_one m)
    · show m * 0 ≤ m
      rw [Nat.mul_zero]; exact Nat.zero_le m
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_right (md_lt hm x) _) (Nat.add_le_add_left h1 m)

theorem keyZ_inj (m t B : Nat) (hm : 0 < m) (a : Nat → Nat → Nat) (r i u u' : Nat)
    (h : keyZ m t B a r i u = keyZ m t B a r i u') : ∀ q, q < t →
      md m (a (i * t + q) (B * r + u)) = md m (a (i * t + q) (B * r + u')) ∧
      bitP (a (i * t + q) (B * r + u)) = bitP (a (i * t + q) (B * r + u')) := fun q hq => by
  have hmm : 0 < m + m := Nat.add_pos_left hm m
  have e := enc_inj (m + m) hmm _ u u' t h q hq
  rw [LibMod.md_of_lt hmm (val_lt m hm _), LibMod.md_of_lt hmm (val_lt m hm _)] at e
  exact split_eq m _ _ _ _ (md_lt hm _) (md_lt hm _) e

theorem enc_congr (m : Nat) (a : Nat → Nat → Nat) (u u' : Nat) : ∀ t, (∀ j, j < t → md m (a j u) = md m (a j u')) →
    enc m a t u = enc m a t u'
  | 0, _ => rfl
  | t + 1, h => by
    show md m (a t u) + m * enc m a t u = md m (a t u') + m * enc m a t u'
    rw [h t (Nat.lt_succ_self t), enc_congr m a u u' t (fun j hj => h j (Nat.lt_succ_of_lt hj))]

/-- **drop one true of a candidate.** -/
theorem drop_one : ∀ (B k : Nat) (w' : List Bool), w' ∈ maskL B (k + 1) →
    ∃ w u, w ∈ maskL B k ∧ u < B ∧ maskAt w' u = true ∧ maskAt w u = false ∧
      ∀ u', maskAt w u' = true → maskAt w' u' = true
  | 0, _, _, h => absurd h List.not_mem_nil
  | B + 1, k, w', h => by
    cases LibList.mem_append_or h with
    | inl h1 =>
      obtain ⟨w'', hw'', e⟩ := LibList.mem_map_ex h1
      obtain ⟨w, u, hw, hu, h2, h3, h4⟩ := drop_one B k w'' hw''
      refine ⟨false :: w, u + 1, ?_, Nat.succ_lt_succ hu, by rw [e]; exact h2, h3, fun u' hu' => ?_⟩
      · cases k with
        | zero => exact LibList.mem_map_of' (List.cons false) hw
        | succ k => exact LibList.mem_append_l _ (LibList.mem_map_of' (List.cons false) hw)
      · rw [e]
        cases u' with
        | zero => exact Bool.noConfusion hu'
        | succ u' => exact h4 u' hu'
    | inr h2 =>
      obtain ⟨w'', hw'', e⟩ := LibList.mem_map_ex h2
      refine ⟨false :: w'', 0, ?_, Nat.succ_pos B, by rw [e]; rfl, rfl, fun u' hu' => ?_⟩
      · cases k with
        | zero => exact LibList.mem_map_of' (List.cons false) hw''
        | succ k => exact LibList.mem_append_l _ (LibList.mem_map_of' (List.cons false) hw'')
      · rw [e]
        cases u' with
        | zero => exact Bool.noConfusion hu'
        | succ u' => exact hu'

theorem beq_of_bit (x y : Nat) (h : bitP x = bitP y) (hy : Nat.beq y 0 = true) : Nat.beq x 0 = true := by
  revert h
  unfold bitP
  rw [hy]
  cases Nat.beq x 0
  · intro e; exact Nat.noConfusion e
  · intro _; rfl

/-- **one mask kills the residues and every zero test of term i in block r.** -/
theorem zmask (m t B : Nat) (hm : 1 ≤ m) (hB : (m + m) ^ t * m < B) (a : Nat → Nat → Nat) (r i : Nat) :
    ∃ w, w ∈ maskL B m ∧ killB m t B a r w i = true ∧ ∀ q, q < t → killN B (a (i * t + q)) r w = true := by
  have hm0 : 0 < m := hm
  obtain ⟨w', v, hw', hv⟩ := mono_mask (keyZ m t B a r i) ((m + m) ^ t) (m + 1) B (pow_pos' (m + m) (Nat.add_pos_left hm0 m) t)
    (fun u _ => keyZ_lt m t B hm0 a r i u) hB (Nat.le_add_left 1 m)
  obtain ⟨w, u0, hw, hu0, h1, h2, hsub⟩ := drop_one B m w' hw'
  have hsame : ∀ u, maskAt w u = true → ∀ q, q < t →
      md m (a (i * t + q) (B * r + u)) = md m (a (i * t + q) (B * r + u0)) ∧
      bitP (a (i * t + q) (B * r + u)) = bitP (a (i * t + q) (B * r + u0)) := fun u hu =>
    keyZ_inj m t B hm0 a r i u u0 ((hv u (hsub u hu)).trans (hv u0 h1).symm)
  refine ⟨w, hw, ?_, fun q hq => ?_⟩
  · exact kill_of_mono m t B hm0 a r i w (keyT m t B a r i u0) (cnt_of_mem B m w hw) (fun u hu =>
      enc_congr m (fun q u => a (i * t + q) (B * r + u)) u u0 t (fun j hj => (hsame u hu j hj).1))
  · show (allQ _ B || anyR _ B) = true
    cases hz : Nat.beq (a (i * t + q) (B * r + u0)) 0 with
    | true =>
      have hA := allQ_of (fun u => !(maskAt w u) || Nat.beq (a (i * t + q) (B * r + u)) 0) B (fun u _ => by
        cases hm' : maskAt w u with
        | false => rfl
        | true =>
          show (!true || Nat.beq (a (i * t + q) (B * r + u)) 0) = true
          rw [beq_of_bit _ _ (hsame u hm' q hq).2 hz]
          rfl)
      rw [hA]
      rfl
    | false =>
      have hA := anyR_of (fun u => !(maskAt w u) && !(Nat.beq (a (i * t + q) (B * r + u)) 0)) B
        ⟨u0, hu0, by show (!(maskAt w u0) && !(Nat.beq (a (i * t + q) (B * r + u0)) 0)) = true; rw [h2, hz]; rfl⟩
      rw [hA]
      exact Bool.or_true _

end LibAccGTZKill

#print axioms LibAccGTZKill.keyZ_lt
#print axioms LibAccGTZKill.split_eq
#print axioms LibAccGTZKill.val_lt
#print axioms LibAccGTZKill.keyZ_inj
#print axioms LibAccGTZKill.enc_congr
#print axioms LibAccGTZKill.drop_one
#print axioms LibAccGTZKill.beq_of_bit
#print axioms LibAccGTZKill.zmask

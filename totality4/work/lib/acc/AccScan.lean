/-
  lib/acc/AccScan.lean — T46 shared library, P vs NP cell 4 (A3-EW), np_block attack (alpha): correctness of the
  seed-scan algorithm for gap unsatisfiability. scanB G D r = "some seed s of r bits has D (G s) true". If D has no
  satisfying M-bit word, the scan is false (all generator outputs have M bits); if D is satisfied by at least half of
  the M-bit words and 2·M·d < 2^r·2^M, the hitting-set hypothesis (concat_hit / nw_hit_des) makes the scan true.
  So "reject when the scan is true" decides the gap problem whenever the hitting set is available.
    anyB_true, anyB_false              Bool search over a list
    scan_unsat                         cnt D = 0 ∧ |G s| = M ⇒ scanB = false
    dense_gap                          2^M ≤ 2·cnt D ∧ 2·M·d < 2^r·2^M ⇒ M·d < 2^r·cnt D
    scan_dense                         hitting ⇒ scanB = true
    scan_concat                        the concatenated design: dense D and a hard f ⇒ scanB = true
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccConcatHit

namespace LibAccScan
open Found.Pnp815 LibAccEwAF2 LibAccAFSubst LibAccPrgNextBit LibAccSmallBias LibAccEwSplit LibAccEwHit LibAccEwProb
open LibAccNWGen LibAccNWDesThm LibAccConcatHit LibEulerCrit LibZp LibFFInst

def scanB (G : List Bool → List Bool) (D : AF) (r : Nat) : Bool := anyB (fun s => evA (asgB (G s)) D) (cube r)

theorem anyB_true {A : Type} (p : A → Bool) : ∀ (l : List A) (a : A), a ∈ l → p a = true → anyB p l = true
  | [], _, h, _ => nomatch h
  | b :: l, a, h, hp => by
    show (p b || anyB p l) = true
    cases h with
    | head => rw [hp]; rfl
    | tail _ h2 => rw [anyB_true p l a h2 hp]; cases p b <;> rfl

theorem anyB_false {A : Type} (p : A → Bool) : ∀ l : List A, (∀ a, a ∈ l → p a = false) → anyB p l = false
  | [], _ => rfl
  | b :: l, h => by
    show (p b || anyB p l) = false
    rw [h b (List.Mem.head _), anyB_false p l (fun a ha => h a (List.Mem.tail _ ha))]; rfl

theorem cnt_zero_false (g : List Bool → Bool) : ∀ l : List (List Bool), cntT g l = 0 → ∀ x, x ∈ l → g x = false
  | [], _, _, h => nomatch h
  | w :: l, h0, x, hx => by
    have h0' : cntT g l + (match g w with | true => 1 | false => 0) = 0 := h0
    cases hw : g w with
    | true => rw [hw] at h0'; exact absurd h0' (fun h => Nat.noConfusion h)
    | false =>
      rw [hw] at h0'
      cases hx with
      | head => exact hw
      | tail _ h2 => exact cnt_zero_false g l h0' x h2

theorem mem_cube_of_len : ∀ (n : Nat) (w : List Bool), w.length = n → w ∈ cube n
  | 0, [], _ => List.Mem.head _
  | 0, _ :: _, h => Nat.noConfusion h
  | _ + 1, [], h => Nat.noConfusion h
  | n + 1, b :: w, h => by
    have hw := mem_cube_of_len n w (Nat.succ.inj h)
    show b :: w ∈ consL false (cube n) ++ consL true (cube n)
    have hc : ∀ (c : Bool) (L : List (List Bool)), w ∈ L → c :: w ∈ consL c L := by
      intro c L hL
      induction L with
      | nil => exact nomatch hL
      | cons a L ih =>
        cases hL with
        | head => exact List.Mem.head _
        | tail _ h2 => exact List.Mem.tail _ (ih h2)
    cases b with
    | false => exact LibAccNWPolys.mem_app_l _ _ _ (hc false _ hw)
    | true => exact LibAccNWPolys.mem_app_r _ _ _ (hc true _ hw)

/-- **No satisfying word: the scan finds nothing.** -/
theorem scan_unsat (G : List Bool → List Bool) (D : AF) (r M : Nat) (hG : ∀ s, (G s).length = M)
    (h0 : cntT (fun L => evA (asgB L) D) (cube M) = 0) : scanB G D r = false :=
  anyB_false _ _ (fun s _ => cnt_zero_false _ _ h0 _ (mem_cube_of_len M (G s) (hG s)))

theorem dense_gap (M r d c : Nat) (hc : 2 ^ M ≤ 2 * c) (hd : 2 * (M * d) < 2 ^ r * 2 ^ M) : M * d < 2 ^ r * c := by
  have h1 : 2 * (M * d) < 2 * (2 ^ r * c) :=
    Nat.lt_of_lt_of_le hd (Nat.le_trans (Nat.mul_le_mul_left _ hc) (Nat.le_of_eq (by
      generalize 2 ^ r = R; lib_nat)))
  cases Nat.decLt (M * d) (2 ^ r * c) with
  | isTrue h => exact h
  | isFalse h => exact absurd h1 (Nat.not_lt_of_le (Nat.mul_le_mul_left 2 (Nat.ge_of_not_lt h)))

/-- **A hitting seed makes the scan true.** -/
theorem scan_dense (G : List Bool → List Bool) (D : AF) (r : Nat)
    (h : ∃ s, s ∈ cube r ∧ evA (asgB (G s)) D = true) : scanB G D r = true :=
  match h with
  | ⟨s, hs, he⟩ => anyB_true _ _ s hs he

variable (m t kk : Nat)

/-- **The concatenated design: a dense test is caught by the scan when f is hard.** -/
theorem scan_concat (hp : Prime1 (k m)) (hT : k m + 1 ≤ 2 ^ (t + 1)) (d : Nat) (f : List Bool → Bool) (D : AF)
    (hdense : 2 ^ ((k m + 1) ^ kk) ≤ 2 * cntT (fun L => evA (asgB L) D) (cube ((k m + 1) ^ kk)))
    (hd : 2 * ((k m + 1) ^ kk * d) < 2 ^ (2 * ((k m + 1) * 2 ^ (t + 1))) * 2 ^ ((k m + 1) ^ kk))
    (hH : ∀ F : AF, szA F ≤ szA D + 1 + lvA D * (5 * 2 ^ (2 ^ t * (k m + 1 + kk) - 1)) + 1 →
      2 ^ (2 * ((k m + 1) * 2 ^ (t + 1))) * 2 ^ ((k m + 1) ^ kk) * 2 *
          cntT (fun y => beq' (evA (asgB y) F) (f y)) (cube ((k m + 1) * 2 ^ (t + 1))) ≤
        2 ^ ((k m + 1) * 2 ^ (t + 1)) * (2 ^ (2 * ((k m + 1) * 2 ^ (t + 1))) * 2 ^ ((k m + 1) ^ kk) + 2 * d)) :
    scanB (nwD f (desC m t kk)) D (2 * ((k m + 1) * 2 ^ (t + 1))) = true :=
  scan_dense _ _ _ (concat_hit m t kk hp hT d f D (dense_gap _ _ d _ hdense hd) hH)

end LibAccScan

#print axioms LibAccScan.anyB_true
#print axioms LibAccScan.anyB_false
#print axioms LibAccScan.cnt_zero_false
#print axioms LibAccScan.mem_cube_of_len
#print axioms LibAccScan.scan_unsat
#print axioms LibAccScan.dense_gap
#print axioms LibAccScan.scan_dense
#print axioms LibAccScan.scan_concat

/-
  lib/acc/AccTripSplit.lean — T46 shared library, P vs NP cell 5' (round 818, attack (a) on W65b). **Splitting into
  equal-column triples.** Elements carry a column col e; values v e j that depend only on the column. Every list
  splits into triples of elements with equal column (each coordinate sum is 3 v e j, divisible by 3) plus a remainder
  with at most 2 elements of every column, with all sums adding up for every value function (trip_split). With the
  column = the type pattern of an element across the gates of a cluster, the triples are zero-mod-3 blocks for
  AccMixCluVanish.clu_vanish independently of the number of gates (clu_trip): the reserve is at most 2 per distinct
  column instead of 3^k. Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccMixCluSplit
namespace LibAccTripSplit
set_option autoImplicit false
open LibMod (md)
open LibAccMixDiff (Per6)
open LibAccAffineBlocks (sumL)
open LibAccAffVanish (drop1)
open LibAccMixCluVanish (C4 padd pzero xk zq nq clu_vanish)
open LibAccZsList (len lsum lsum_app app len_app)
open LibAccZsSplit (ssum)
open LibAccMixCluSplit (wt ptL mapL zq_pt)

variable {β : Type}

def filt (p : β → Bool) : List β → List β
  | [] => []
  | e :: l => cond (p e) (e :: filt p l) (filt p l)

theorem lsum_filt (p : β → Bool) (w : β → Nat → Nat) (j : Nat) : ∀ l : List β,
    lsum w j l = lsum w j (filt p l) + lsum w j (filt (fun x => !p x) l)
  | [] => rfl
  | e :: l => by
    have ih := lsum_filt p w j l
    show w e j + lsum w j l = lsum w j (cond (p e) (e :: filt p l) (filt p l)) +
      lsum w j (cond (!p e) (e :: filt (fun x => !p x) l) (filt (fun x => !p x) l))
    cases h : p e
    · show w e j + lsum w j l = lsum w j (filt p l) + (w e j + lsum w j (filt (fun x => !p x) l))
      rw [ih, Nat.add_left_comm]
    · show w e j + lsum w j l = (w e j + lsum w j (filt p l)) + lsum w j (filt (fun x => !p x) l)
      rw [ih, Nat.add_assoc]

theorem len_filt (p : β → Bool) : ∀ l : List β, len l = len (filt p l) + len (filt (fun x => !p x) l)
  | [] => rfl
  | e :: l => by
    have ih := len_filt p l
    show len l + 1 = len (cond (p e) (e :: filt p l) (filt p l)) +
      len (cond (!p e) (e :: filt (fun x => !p x) l) (filt (fun x => !p x) l))
    cases h : p e
    · show len l + 1 = len (filt p l) + (len (filt (fun x => !p x) l) + 1)
      rw [ih, Nat.add_assoc]
    · show len l + 1 = (len (filt p l) + 1) + len (filt (fun x => !p x) l)
      rw [ih, Nat.add_right_comm]

theorem filt_all (p : β → Bool) : ∀ (l : List β) x, x ∈ filt p l → p x = true
  | [], _, hx => by cases hx
  | e :: l, x, hx => by
    have hx' : x ∈ cond (p e) (e :: filt p l) (filt p l) := hx
    cases h : p e
    · rw [h] at hx'; exact filt_all p l x hx'
    · rw [h] at hx'
      cases hx' with
      | head => exact h
      | tail _ hx'' => exact filt_all p l x hx''

theorem lsum_zero (w : β → Nat → Nat) (j : Nat) (P : β → Prop) (hw : ∀ x, P x → w x j = 0) :
    ∀ l : List β, (∀ x, x ∈ l → P x) → lsum w j l = 0
  | [], _ => rfl
  | e :: l, h => by
    show w e j + lsum w j l = 0
    rw [hw e (h e (List.Mem.head l)), lsum_zero w j P hw l (fun x hx => h x (List.Mem.tail e hx))]

def tri : List β → List (List β)
  | [] => []
  | [_] => []
  | [_, _] => []
  | a :: b :: c :: l => [a, b, c] :: tri l

def rem3 : List β → List β
  | [] => []
  | [a] => [a]
  | [a, b] => [a, b]
  | _ :: _ :: _ :: l => rem3 l

theorem tri_sum (w : β → Nat → Nat) (j : Nat) : ∀ l : List β, lsum w j l = ssum w j (tri l) + lsum w j (rem3 l)
  | [] => rfl
  | [_] => (Nat.zero_add _).symm
  | [_, _] => (Nat.zero_add _).symm
  | a :: b :: c :: l => by
    show w a j + (w b j + (w c j + lsum w j l)) = (w a j + (w b j + (w c j + 0))) + ssum w j (tri l) + lsum w j (rem3 l)
    rw [tri_sum w j l, Nat.add_zero]
    repeat rw [Nat.add_assoc]

theorem rem3_len : ∀ l : List β, len (rem3 l) ≤ 2
  | [] => Nat.zero_le 2
  | [_] => Nat.le_succ 1
  | [_, _] => Nat.le_refl 2
  | _ :: _ :: _ :: l => rem3_len l

theorem tri_mem (P : β → Prop) : ∀ l : List β, (∀ x, x ∈ l → P x) → ∀ B, B ∈ tri l →
    ∃ a b c, B = [a, b, c] ∧ P a ∧ P b ∧ P c
  | [], _, _, hB => by cases hB
  | [_], _, _, hB => by cases hB
  | [_, _], _, _, hB => by cases hB
  | a :: b :: c :: l, h, B, hB => by
    cases hB with
    | head => exact ⟨a, b, c, rfl, h a (List.Mem.head _), h b (List.Mem.tail _ (List.Mem.head _)),
        h c (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))⟩
    | tail _ hB' => exact tri_mem P l (fun x hx => h x (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ hx)))) B hB'

theorem ssumA (w : β → Nat → Nat) (j : Nat) (bs cs : List (List β)) : ssum w j (app bs cs) = ssum w j bs + ssum w j cs := by
  induction bs with
  | nil => exact (Nat.zero_add _).symm
  | cons B bs ih =>
    show lsum w j B + ssum w j (app bs cs) = lsum w j B + ssum w j bs + ssum w j cs
    rw [ih, Nat.add_assoc]

theorem mem_app_or {B : List β} : ∀ (bs cs : List (List β)), B ∈ app bs cs → B ∈ bs ∨ B ∈ cs
  | [], _, h => Or.inr h
  | C :: bs, cs, h => by
    cases h with
    | head => exact Or.inl (List.Mem.head _)
    | tail _ h' =>
      cases mem_app_or bs cs h' with
      | inl h1 => exact Or.inl (List.Mem.tail _ h1)
      | inr h2 => exact Or.inr h2

theorem beq_self : ∀ n : Nat, Nat.beq n n = true
  | 0 => rfl
  | n + 1 => beq_self n

def ic (col : β → Nat) (c : Nat) : β → Nat → Nat := fun e _ => cond (Nat.beq (col e) c) 1 0

theorem le_of_eq_add {a b c : Nat} (h : a = b + c) : c ≤ a := by
  rw [h]; exact Nat.le_add_left c b

theorem lsum_ic_le (col : β → Nat) (c : Nat) : ∀ l : List β, lsum (ic col c) 0 l ≤ len l
  | [] => Nat.le_refl 0
  | e :: l => by
    show ic col c e 0 + lsum (ic col c) 0 l ≤ len l + 1
    rw [Nat.add_comm]
    apply Nat.add_le_add (lsum_ic_le col c l)
    show cond (Nat.beq (col e) c) 1 0 ≤ 1
    cases Nat.beq (col e) c
    · exact Nat.zero_le 1
    · exact Nat.le_refl 1

/-- **Equal-column triples plus a remainder with at most two elements per column.** -/
theorem trip_split (col : β → Nat) (v : β → Nat → Nat) (hv : ∀ e e', col e = col e' → ∀ j, v e j = v e' j) :
    ∀ (fuel : Nat) (l : List β), len l ≤ fuel →
      ∃ (bs : List (List β)) (Q : List β), (∀ B, B ∈ bs → ∀ j, 3 ∣ lsum v j B) ∧
        (∀ c, lsum (ic col c) 0 Q ≤ 2) ∧ ∀ (w : β → Nat → Nat) j, lsum w j l = ssum w j bs + lsum w j Q
  | _, [], _ => ⟨[], [], (fun _ hB => by cases hB), (fun _ => Nat.zero_le 2), (fun _ _ => rfl)⟩
  | 0, _ :: _, h => absurd h (Nat.not_succ_le_zero _)
  | fuel + 1, e :: l', h => by
    let l := e :: l'
    let p : β → Bool := fun x => Nat.beq (col x) (col e)
    let S := filt p l
    let R := filt (fun x => !p x) l
    have hpe : p e = true := beq_self (col e)
    have hS1 : 1 ≤ len S := by
      show 1 ≤ len (cond (p e) (e :: filt p l') (filt p l'))
      rw [hpe]; exact Nat.le_add_left 1 _
    have hR : len R ≤ fuel := by
      have e1 : len l = len S + len R := len_filt p l
      have e2 : len l ≤ fuel + 1 := h
      rw [e1] at e2
      have e3 : 1 + len R ≤ fuel + 1 := Nat.le_trans (Nat.add_le_add_right hS1 _) e2
      rw [Nat.add_comm] at e3
      exact Nat.le_of_succ_le_succ e3
    obtain ⟨bs, Q, hbs, hQ, hs⟩ := trip_split col v hv fuel R hR
    have hSall : ∀ x, x ∈ S → col x = col e := fun x hx => Nat.eq_of_beq_eq_true (filt_all p l x hx)
    have hRall : ∀ x, x ∈ R → col x ≠ col e := fun x hx hc => by
      have a := filt_all (fun x => !p x) l x hx
      have b : p x = true := by show Nat.beq (col x) (col e) = true; rw [hc]; exact beq_self _
      rw [b] at a; exact Bool.noConfusion a
    refine ⟨app (tri S) bs, app (rem3 S) Q, ?_, ?_, ?_⟩
    · intro B hB j
      cases mem_app_or _ _ hB with
      | inl h1 =>
        obtain ⟨a, b, c, hB', ha, hb, hc⟩ := tri_mem (fun x => col x = col e) S hSall B h1
        rw [hB']
        show 3 ∣ v a j + (v b j + (v c j + 0))
        rw [hv b a (by rw [hb, ha]) j, hv c a (by rw [hc, ha]) j, Nat.add_zero]
        exact ⟨v a j, by show v a j + (v a j + v a j) = 3 * v a j; rw [Nat.succ_mul, Nat.succ_mul, Nat.one_mul, Nat.add_assoc]⟩
      | inr h2 => exact hbs B h2 j
    · intro c
      rw [lsum_app]
      have hsplitS := tri_sum (ic col c) 0 S
      match Nat.decEq c (col e) with
      | isTrue hc =>
        have hR0 : lsum (ic col c) 0 R = 0 := lsum_zero (ic col c) 0 (fun x => col x ≠ col e)
          (fun x hx => by
            show cond (Nat.beq (col x) c) 1 0 = 0
            rw [hc]
            cases hb : Nat.beq (col x) (col e)
            · rfl
            · exact absurd (Nat.eq_of_beq_eq_true hb) hx) R hRall
        have hQ0 : lsum (ic col c) 0 Q = 0 := by
          have a := hs (ic col c) 0
          rw [hR0] at a
          exact Nat.eq_zero_of_le_zero (le_of_eq_add a)
        rw [hQ0, Nat.add_zero]
        exact Nat.le_trans (lsum_ic_le col c (rem3 S)) (rem3_len S)
      | isFalse hc =>
        have hS0 : lsum (ic col c) 0 S = 0 := lsum_zero (ic col c) 0 (fun x => col x = col e)
          (fun x hx => by
            show cond (Nat.beq (col x) c) 1 0 = 0
            cases hb : Nat.beq (col x) c
            · rfl
            · exact absurd (hx ▸ Nat.eq_of_beq_eq_true hb).symm hc) S hSall
        have hr0 : lsum (ic col c) 0 (rem3 S) = 0 := by
          rw [hS0] at hsplitS
          exact Nat.eq_zero_of_le_zero (le_of_eq_add hsplitS)
        rw [hr0, Nat.zero_add]
        exact hQ c
    · intro w j
      rw [lsum_filt p w j l, tri_sum w j S, hs w j, ssumA, lsum_app]
      show ssum w j (tri S) + lsum w j (rem3 S) + (ssum w j bs + lsum w j Q) =
        ssum w j (tri S) + ssum w j bs + (lsum w j (rem3 S) + lsum w j Q)
      rw [Nat.add_assoc, Nat.add_assoc, Nat.add_left_comm (lsum w j (rem3 S))]

theorem pts_zq3 (val : β → Nat → Nat) (k : Nat) : ∀ bs : List (List β), (∀ B, B ∈ bs → ∀ j, 3 ∣ lsum (wt val) j B) →
    ∀ b, b ∈ mapL (ptL val) bs → ∀ i, i < k → zq (b i)
  | [], _, _, hb => by cases hb
  | B :: bs, h, b, hb => by
    cases hb with
    | head => intro i _; exact zq_pt val i B (h B (List.Mem.head bs) i)
    | tail _ hb' => exact pts_zq3 val k bs (fun C hC => h C (List.Mem.tail B hC)) b hb'

/-- **Cluster pair property with equal-column triples (reserve at most 2 per column, independent of k).** -/
theorem clu_trip (G : Nat → Nat → Bool) (hG : ∀ i, Per6 (G i)) (k : Nat) (val : β → Nat → Nat) (col : β → Nat)
    (hcol : ∀ e e', col e = col e' → ∀ j, wt val e j = wt val e' j) (l : List β)
    (x : Nat → C4) (hx : ∀ i, i < k → 2 ≤ nq (x i)) :
    ∃ (bs : List (List β)) (Q : List β), (∀ c, lsum (ic col c) 0 Q ≤ 2) ∧
      (∀ (w : β → Nat → Nat) j, lsum w j l = ssum w j bs + lsum w j Q) ∧
      (xk G k (padd x (sumL padd pzero (mapL (ptL val) bs))) = false →
        (∀ j, xk G k (padd x (sumL padd pzero (drop1 (mapL (ptL val) bs) j))) = false) → xk G k x = false) := by
  obtain ⟨bs, Q, hb, hQ, hs⟩ := trip_split col (wt val) hcol (len l) l (Nat.le_refl _)
  exact ⟨bs, Q, hQ, hs, fun h0 h1 => clu_vanish G hG k _ (pts_zq3 val k bs hb) x hx h0 h1⟩

end LibAccTripSplit

#print axioms LibAccTripSplit.filt
#print axioms LibAccTripSplit.lsum_filt
#print axioms LibAccTripSplit.len_filt
#print axioms LibAccTripSplit.filt_all
#print axioms LibAccTripSplit.lsum_zero
#print axioms LibAccTripSplit.tri
#print axioms LibAccTripSplit.rem3
#print axioms LibAccTripSplit.tri_sum
#print axioms LibAccTripSplit.rem3_len
#print axioms LibAccTripSplit.tri_mem
#print axioms LibAccTripSplit.ssumA
#print axioms LibAccTripSplit.mem_app_or
#print axioms LibAccTripSplit.lsum_ic_le
#print axioms LibAccTripSplit.beq_self
#print axioms LibAccTripSplit.trip_split
#print axioms LibAccTripSplit.pts_zq3
#print axioms LibAccTripSplit.clu_trip

#print axioms LibAccTripSplit.le_of_eq_add

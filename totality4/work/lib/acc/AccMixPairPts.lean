/-
  lib/acc/AccMixPairPts.lean — T46 shared library, P vs NP cell 5' (round 822, W65' step (ii)). **Points of
  concatenated lists and block counts.** trip_split3: AccTripSplit.trip_split with every block of length exactly 3.
  ptL_cat / ptL_app: the summed block points plus a base list's point is the point of the concatenated list (type counts
  add). map_drop1: dropping a block commutes with taking points. len_split: len l = 3 (number of blocks) + len Q.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccMixDLKap
namespace LibAccMixPairPts
set_option autoImplicit false
open LibAccAffineBlocks (sumL)
open LibAccAffVanish (drop1)
open LibAccMixCluVanish (C4 cadd padd pzero)
open LibAccZsList (len lsum lsum_app app len_app)
open LibAccZsSplit (ssum)
open LibAccMixCluSplit (ptL mapL)
open LibAccTripSplit (filt lsum_filt len_filt filt_all lsum_zero tri rem3 tri_sum rem3_len tri_mem ssumA mem_app_or ic
  beq_self le_of_eq_add lsum_ic_le)

variable {β : Type}

theorem trip_split3 (col : β → Nat) (v : β → Nat → Nat) (hv : ∀ e e', col e = col e' → ∀ j, v e j = v e' j) :
    ∀ (fuel : Nat) (l : List β), len l ≤ fuel →
      ∃ (bs : List (List β)) (Q : List β), (∀ B, B ∈ bs → len B = 3 ∧ ∀ j, 3 ∣ lsum v j B) ∧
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
    obtain ⟨bs, Q, hbs, hQ, hs⟩ := trip_split3 col v hv fuel R hR
    have hSall : ∀ x, x ∈ S → col x = col e := fun x hx => Nat.eq_of_beq_eq_true (filt_all p l x hx)
    have hRall : ∀ x, x ∈ R → col x ≠ col e := fun x hx hc => by
      have a := filt_all (fun x => !p x) l x hx
      have b : p x = true := by show Nat.beq (col x) (col e) = true; rw [hc]; exact beq_self _
      rw [b] at a; exact Bool.noConfusion a
    refine ⟨app (tri S) bs, app (rem3 S) Q, ?_, ?_, ?_⟩
    · intro B hB
      cases mem_app_or _ _ hB with
      | inl h1 =>
        obtain ⟨a, b, c, hB', ha, hb, hc⟩ := tri_mem (fun x => col x = col e) S hSall B h1
        rw [hB']
        refine ⟨rfl, fun j => ?_⟩
        show 3 ∣ v a j + (v b j + (v c j + 0))
        rw [hv b a (by rw [hb, ha]) j, hv c a (by rw [hc, ha]) j, Nat.add_zero]
        exact ⟨v a j, by show v a j + (v a j + v a j) = 3 * v a j; rw [Nat.succ_mul, Nat.succ_mul, Nat.one_mul, Nat.add_assoc]⟩
      | inr h2 => exact hbs B h2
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


def cat : List (List β) → List β
  | [] => []
  | B :: bs => app B (cat bs)

theorem ptL_app (val : β → Nat → Nat) (A B : List β) (i : Nat) :
    cadd (ptL val A i) (ptL val B i) = ptL val (app A B) i := by
  show C4.mk (lsum val (4 * i) A + lsum val (4 * i) B) (lsum val (4 * i + 1) A + lsum val (4 * i + 1) B)
    (lsum val (4 * i + 2) A + lsum val (4 * i + 2) B) (lsum val (4 * i + 3) A + lsum val (4 * i + 3) B) =
    C4.mk (lsum val (4 * i) (app A B)) (lsum val (4 * i + 1) (app A B)) (lsum val (4 * i + 2) (app A B))
      (lsum val (4 * i + 3) (app A B))
  rw [lsum_app, lsum_app, lsum_app, lsum_app]

theorem ptL_cat (val : β → Nat → Nat) : ∀ (bs : List (List β)) (i : Nat),
    sumL padd pzero (mapL (ptL val) bs) i = ptL val (cat bs) i
  | [], _ => rfl
  | B :: bs, i => by
    show cadd (ptL val B i) (sumL padd pzero (mapL (ptL val) bs) i) = ptL val (app B (cat bs)) i
    rw [ptL_cat val bs i, ptL_app]

theorem base_cat (val : β → Nat → Nat) (p : List β) (bs : List (List β)) (i : Nat) :
    padd (ptL val p) (sumL padd pzero (mapL (ptL val) bs)) i = ptL val (app p (cat bs)) i := by
  show cadd (ptL val p i) (sumL padd pzero (mapL (ptL val) bs) i) = _
  rw [ptL_cat, ptL_app]

theorem map_drop1 (f : List β → Nat → C4) : ∀ (bs : List (List β)) (j : Nat), mapL f (drop1 bs j) = drop1 (mapL f bs) j
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | B :: bs, j + 1 => by
    show f B :: mapL f (drop1 bs j) = f B :: drop1 (mapL f bs) j
    rw [map_drop1 f bs j]

def one : β → Nat → Nat := fun _ _ => 1

theorem lsum_one : ∀ l : List β, lsum one 0 l = len l
  | [] => rfl
  | _ :: l => by
    show 1 + lsum one 0 l = len l + 1
    rw [lsum_one l, Nat.add_comm]

theorem ssum_three : ∀ bs : List (List β), (∀ B, B ∈ bs → len B = 3) → ssum one 0 bs = 3 * len bs
  | [], _ => rfl
  | B :: bs, h => by
    show lsum one 0 B + ssum one 0 bs = 3 * (len bs + 1)
    rw [lsum_one, h B (List.Mem.head bs), ssum_three bs (fun C hC => h C (List.Mem.tail B hC)), Nat.mul_succ,
      Nat.add_comm]

/-- **Length bookkeeping of a triple split.** -/
theorem len_split (l Q : List β) (bs : List (List β)) (h3 : ∀ B, B ∈ bs → len B = 3)
    (hs : ∀ (w : β → Nat → Nat) j, lsum w j l = ssum w j bs + lsum w j Q) : len l = 3 * len bs + len Q := by
  rw [← lsum_one l, hs one 0, ssum_three bs h3, lsum_one]

end LibAccMixPairPts

#print axioms LibAccMixPairPts.trip_split3
#print axioms LibAccMixPairPts.cat
#print axioms LibAccMixPairPts.ptL_app
#print axioms LibAccMixPairPts.ptL_cat
#print axioms LibAccMixPairPts.base_cat
#print axioms LibAccMixPairPts.map_drop1
#print axioms LibAccMixPairPts.lsum_one
#print axioms LibAccMixPairPts.ssum_three
#print axioms LibAccMixPairPts.len_split

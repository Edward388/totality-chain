/-
  lib/acc/AccMixPairCap.lean — T46 shared library, P vs NP cell 5' (round 823, W65' step (iii), abstract form).
  **Pair cap.** Let c be a coefficient function on lists that agrees with the cluster value of the point of the list
  (xk G k (ptL val L)) on every list inside a set U (inU), vanishes on lists of length at least 3 inside U, and is
  true on a base list p (length 2, Nof >= 2 in every gate) inside U. If the column determines the weights in every gate,
  then the equal-column triple split of any list l inside U has at most one block (pair_cap): len l <= 3 + len Q with
  at most 2 elements of each column in Q. Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccMixPairPts
namespace LibAccMixPairCap
set_option autoImplicit false
open LibAccMixDiff (Per6)
open LibAccAffineBlocks (sumL)
open LibAccAffVanish (drop1)
open LibAccMixCluVanish (C4 padd pzero xk nq clu_vanish xk_congr)
open LibAccZsList (len lsum app len_app)
open LibAccZsSplit (ssum)
open LibAccMixCluSplit (wt ptL mapL)
open LibAccTripSplit (ic lsum_zero pts_zq3)
open LibAccMixPairPts (trip_split3 cat base_cat map_drop1)

variable {β : Type}

theorem mem_app2 {e : β} : ∀ (A B : List β), e ∈ app A B → e ∈ A ∨ e ∈ B
  | [], _, h => Or.inr h
  | a :: A, B, h => by
    cases h with
    | head => exact Or.inl (List.Mem.head _)
    | tail _ h' =>
      cases mem_app2 A B h' with
      | inl h1 => exact Or.inl (List.Mem.tail _ h1)
      | inr h2 => exact Or.inr h2

theorem mem_cat {e : β} : ∀ (bs : List (List β)), e ∈ cat bs → ∃ B, B ∈ bs ∧ e ∈ B
  | [], h => by cases h
  | B :: bs, h => by
    cases mem_app2 B (cat bs) h with
    | inl h1 => exact ⟨B, List.Mem.head _, h1⟩
    | inr h2 =>
      obtain ⟨C, hC, hc⟩ := mem_cat bs h2
      exact ⟨C, List.Mem.tail _ hC, hc⟩

theorem mem_drop1 {B : List β} : ∀ (bs : List (List β)) (j : Nat), B ∈ drop1 bs j → B ∈ bs
  | [], _, h => by cases h
  | _ :: _, 0, h => List.Mem.tail _ h
  | C :: bs, j + 1, h => by
    cases h with
    | head => exact List.Mem.head _
    | tail _ h' => exact List.Mem.tail _ (mem_drop1 bs j h')

theorem lsum_zero_mem (w : β → Nat → Nat) (j : Nat) : ∀ (L : List β), lsum w j L = 0 → ∀ e, e ∈ L → w e j = 0
  | [], _, _, he => by cases he
  | a :: L, h, e, he => by
    have h' : w a j + lsum w j L = 0 := h
    have ha : w a j = 0 := Nat.eq_zero_of_le_zero (h' ▸ Nat.le_add_right (w a j) (lsum w j L))
    have hL : lsum w j L = 0 := Nat.eq_zero_of_le_zero (h' ▸ Nat.le_add_left (lsum w j L) (w a j))
    cases he with
    | head => exact ha
    | tail _ he' => exact lsum_zero_mem w j L hL e he'

theorem ssum_zero_mem (w : β → Nat → Nat) (j : Nat) : ∀ (bs : List (List β)), ssum w j bs = 0 → ∀ B, B ∈ bs → lsum w j B = 0
  | [], _, _, hB => by cases hB
  | C :: bs, h, B, hB => by
    have h' : lsum w j C + ssum w j bs = 0 := h
    cases hB with
    | head => exact Nat.eq_zero_of_le_zero (h' ▸ Nat.le_add_right _ _)
    | tail _ hB' => exact ssum_zero_mem w j bs (Nat.eq_zero_of_le_zero (h' ▸ Nat.le_add_left _ _)) B hB'

theorem add_eq0 {x y : Nat} (h : x + y = 0) : x = 0 := Nat.eq_zero_of_le_zero (h ▸ Nat.le_add_right x y)

theorem len_cat_ge : ∀ (B : List β) (bs : List (List β)), len B = 3 → 3 ≤ len (cat (B :: bs))
  | B, bs, h => by
    show 3 ≤ len (app B (cat bs))
    rw [len_app, h]; exact Nat.le_add_right 3 _

/-- **Pair cap: at most one equal-column triple fits next to a pair with coefficient 1.** -/
theorem pair_cap (G : Nat → Nat → Bool) (hG : ∀ i, Per6 (G i)) (k : Nat) (val : β → Nat → Nat) (col : β → Nat)
    (hcol : ∀ e e', col e = col e' → ∀ j, wt val e j = wt val e' j) (inU : β → Bool) (c : List β → Bool)
    (hc : ∀ L : List β, (∀ e, e ∈ L → inU e = true) → c L = xk G k (fun i => ptL val L i))
    (hz : ∀ L : List β, (∀ e, e ∈ L → inU e = true) → 3 ≤ len L → c L = false)
    (p : List β) (hpU : ∀ e, e ∈ p → inU e = true) (hp : c p = true)
    (hx : ∀ i, i < k → 2 ≤ nq (ptL val p i)) (l : List β) (hlU : ∀ e, e ∈ l → inU e = true) :
    ∃ (bs : List (List β)) (Q : List β), (∀ cc, lsum (ic col cc) 0 Q ≤ 2) ∧ len l = 3 * len bs + len Q ∧ len bs ≤ 1 := by
  obtain ⟨bs, Q, hb, hQ, hs⟩ := trip_split3 col (wt val) hcol (len l) l (Nat.le_refl _)
  have hl3 := LibAccMixPairPts.len_split l Q bs (fun B hB => (hb B hB).1) hs
  refine ⟨bs, Q, hQ, hl3, ?_⟩
  -- every element of every block lies in U
  let w : β → Nat → Nat := fun e _ => cond (inU e) 0 1
  have hwl : lsum w 0 l = 0 := lsum_zero w 0 (fun e => inU e = true)
    (fun e he => by show cond (inU e) 0 1 = 0; rw [he]; rfl) l hlU
  have hsb : ssum w 0 bs = 0 := by
    have a := hs w 0; rw [hwl] at a
    exact add_eq0 a.symm
  have hBU : ∀ B, B ∈ bs → ∀ e, e ∈ B → inU e = true := fun B hB e he => by
    have z := lsum_zero_mem w 0 B (ssum_zero_mem w 0 bs hsb B hB) e he
    revert z; show cond (inU e) 0 1 = 0 → inU e = true
    cases inU e
    · intro z; exact Nat.noConfusion z
    · intro _; rfl
  have hcatU : ∀ cs : List (List β), (∀ B, B ∈ cs → B ∈ bs) → ∀ e, e ∈ app p (cat cs) → inU e = true :=
    fun cs hcs e he => by
      cases mem_app2 p (cat cs) he with
      | inl h1 => exact hpU e h1
      | inr h2 =>
        obtain ⟨B, hB, heB⟩ := mem_cat cs h2
        exact hBU B (hcs B hB) e heB
  match bs, hb, hcatU with
  | [], _, _ => exact Nat.zero_le 1
  | [_], _, _ => exact Nat.le_refl 1
  | B1 :: B2 :: rest, hb', hcatU' =>
    exfalso
    let bs' := B1 :: B2 :: rest
    have hlen : ∀ cs : List (List β), (∀ B, B ∈ cs → len B = 3) → (∃ B r, cs = B :: r) → 3 ≤ len (app p (cat cs)) :=
      fun cs h3 hne => by
        obtain ⟨B, r, hcs⟩ := hne
        rw [len_app]
        have := len_cat_ge B r (h3 B (by rw [hcs]; exact List.Mem.head _))
        rw [← hcs] at this
        exact Nat.le_trans this (Nat.le_add_left _ _)
    have h0 : xk G k (padd (ptL val p) (sumL padd pzero (mapL (ptL val) bs'))) = false := by
      rw [xk_congr G k _ (fun i => ptL val (app p (cat bs')) i) (fun i _ => base_cat val p bs' i)]
      rw [← hc _ (hcatU' bs' (fun B hB => hB))]
      exact hz _ (hcatU' bs' (fun B hB => hB)) (hlen bs' (fun B hB => (hb' B hB).1) ⟨B1, B2 :: rest, rfl⟩)
    have h1 : ∀ j, xk G k (padd (ptL val p) (sumL padd pzero (drop1 (mapL (ptL val) bs') j))) = false := by
      intro j
      rw [← map_drop1]
      have sub : ∀ B, B ∈ drop1 bs' j → B ∈ bs' := fun B hB => mem_drop1 bs' j hB
      rw [xk_congr G k _ (fun i => ptL val (app p (cat (drop1 bs' j))) i)
        (fun i _ => base_cat val p (drop1 bs' j) i)]
      rw [← hc _ (hcatU' _ sub)]
      refine hz _ (hcatU' _ sub) (hlen _ (fun B hB => (hb' B (sub B hB)).1) ?_)
      match j with
      | 0 => exact ⟨B2, rest, rfl⟩
      | _ + 1 => exact ⟨B1, _, rfl⟩
    have hv := clu_vanish G hG k (mapL (ptL val) bs') (pts_zq3 val k bs' (fun B hB => (hb' B hB).2))
      (ptL val p) hx h0 h1
    have hp' : xk G k (fun i => ptL val p i) = true := by rw [← hc p hpU]; exact hp
    rw [hv] at hp'
    exact Bool.noConfusion hp'

end LibAccMixPairCap

#print axioms LibAccMixPairCap.mem_app2
#print axioms LibAccMixPairCap.mem_cat
#print axioms LibAccMixPairCap.mem_drop1
#print axioms LibAccMixPairCap.lsum_zero_mem
#print axioms LibAccMixPairCap.ssum_zero_mem
#print axioms LibAccMixPairCap.add_eq0
#print axioms LibAccMixPairCap.len_cat_ge
#print axioms LibAccMixPairCap.pair_cap

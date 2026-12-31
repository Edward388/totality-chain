/-
  lib/acc/AccMixPairCap2.lean — T46 shared library, P vs NP cell 5' (round 826). **Pair cap for duplicate-free lists.**
  As AccMixPairCap.pair_cap, but the coefficient hypotheses are needed only on lists in which every key occurs at most
  once (counted by ic key q), provided the base pair followed by l has this property (pair_cap2). The lists used are
  the pair followed by the concatenation of all blocks or of all blocks but one; their key counts are bounded by those
  of the pair followed by l (lsum_cat, ssum_drop1). Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccMixCircCoef
namespace LibAccMixPairCap2
set_option autoImplicit false
open LibAccMixDiff (Per6)
open LibAccAffineBlocks (sumL)
open LibAccAffVanish (drop1)
open LibAccMixCluVanish (C4 padd pzero xk nq clu_vanish xk_congr)
open LibAccZsList (len lsum app len_app lsum_app)
open LibAccZsSplit (ssum)
open LibAccMixCluSplit (wt ptL mapL)
open LibAccTripSplit (ic lsum_zero pts_zq3)
open LibAccMixPairPts (trip_split3 cat base_cat map_drop1)
open LibAccMixPairCap (mem_app2 mem_cat mem_drop1 lsum_zero_mem ssum_zero_mem add_eq0 len_cat_ge)

variable {β : Type}

theorem lsum_cat (w : β → Nat → Nat) (j : Nat) : ∀ bs : List (List β), lsum w j (cat bs) = ssum w j bs
  | [] => rfl
  | B :: bs => by
    show lsum w j (app B (cat bs)) = lsum w j B + ssum w j bs
    rw [lsum_app, lsum_cat w j bs]

theorem ssum_drop1 (w : β → Nat → Nat) (j : Nat) : ∀ (bs : List (List β)) (i : Nat), ssum w j (drop1 bs i) ≤ ssum w j bs
  | [], _ => Nat.le_refl 0
  | _ :: _, 0 => Nat.le_add_left _ _
  | _ :: bs, i + 1 => Nat.add_le_add_left (ssum_drop1 w j bs i) _

theorem le_of_eq_add' {a b c : Nat} (h : a = b + c) : b ≤ a := by rw [h]; exact Nat.le_add_right b c

/-- **Pair cap needing the coefficient facts only on duplicate-free lists.** -/
theorem pair_cap2 (G : Nat → Nat → Bool) (hG : ∀ i, Per6 (G i)) (k : Nat) (val : β → Nat → Nat) (col : β → Nat)
    (hcol : ∀ e e', col e = col e' → ∀ j, wt val e j = wt val e' j) (inU : β → Bool) (c : List β → Bool)
    (key : β → Nat)
    (hc : ∀ L : List β, (∀ e, e ∈ L → inU e = true) → (∀ q, lsum (ic key q) 0 L ≤ 1) → c L = xk G k (fun i => ptL val L i))
    (hz : ∀ L : List β, (∀ e, e ∈ L → inU e = true) → (∀ q, lsum (ic key q) 0 L ≤ 1) → 3 ≤ len L → c L = false)
    (p : List β) (hpU : ∀ e, e ∈ p → inU e = true) (hp : c p = true)
    (hx : ∀ i, i < k → 2 ≤ nq (ptL val p i)) (l : List β) (hlU : ∀ e, e ∈ l → inU e = true)
    (hpl : ∀ q, lsum (ic key q) 0 (app p l) ≤ 1) :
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
  have hcnt : ∀ cs : List (List β), (∀ q, ssum (ic key q) 0 cs ≤ ssum (ic key q) 0 bs) →
      ∀ q, lsum (ic key q) 0 (app p (cat cs)) ≤ 1 := fun cs hcs q => by
    have e1 := hs (ic key q) 0
    rw [lsum_app, lsum_cat] at *
    have e2 := hpl q
    rw [lsum_app] at e2
    exact Nat.le_trans (Nat.add_le_add_left (Nat.le_trans (hcs q) (le_of_eq_add' e1)) _) e2
  match bs, hb, hcatU, hcnt with
  | [], _, _, _ => exact Nat.zero_le 1
  | [_], _, _, _ => exact Nat.le_refl 1
  | B1 :: B2 :: rest, hb', hcatU', hcnt' =>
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
      rw [← hc _ (hcatU' bs' (fun B hB => hB)) (hcnt' bs' (fun q => Nat.le_refl _))]
      exact hz _ (hcatU' bs' (fun B hB => hB)) (hcnt' bs' (fun q => Nat.le_refl _)) (hlen bs' (fun B hB => (hb' B hB).1) ⟨B1, B2 :: rest, rfl⟩)
    have h1 : ∀ j, xk G k (padd (ptL val p) (sumL padd pzero (drop1 (mapL (ptL val) bs') j))) = false := by
      intro j
      rw [← map_drop1]
      have sub : ∀ B, B ∈ drop1 bs' j → B ∈ bs' := fun B hB => mem_drop1 bs' j hB
      rw [xk_congr G k _ (fun i => ptL val (app p (cat (drop1 bs' j))) i)
        (fun i _ => base_cat val p (drop1 bs' j) i)]
      rw [← hc _ (hcatU' _ sub) (hcnt' _ (fun q => ssum_drop1 (ic key q) 0 bs' j))]
      refine hz _ (hcatU' _ sub) (hcnt' _ (fun q => ssum_drop1 (ic key q) 0 bs' j)) (hlen _ (fun B hB => (hb' B (sub B hB)).1) ?_)
      match j with
      | 0 => exact ⟨B2, rest, rfl⟩
      | _ + 1 => exact ⟨B1, _, rfl⟩
    have hv := clu_vanish G hG k (mapL (ptL val) bs') (pts_zq3 val k bs' (fun B hB => (hb' B hB).2))
      (ptL val p) hx h0 h1
    have hp' : xk G k (fun i => ptL val p i) = true := by
      rw [← hc p hpU (fun q => Nat.le_trans (by rw [lsum_app]; exact Nat.le_add_right _ _) (hpl q))]; exact hp
    rw [hv] at hp'
    exact Bool.noConfusion hp'

end LibAccMixPairCap2

#print axioms LibAccMixPairCap2.lsum_cat
#print axioms LibAccMixPairCap2.ssum_drop1
#print axioms LibAccMixPairCap2.le_of_eq_add'
#print axioms LibAccMixPairCap2.pair_cap2

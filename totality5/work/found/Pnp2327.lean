/-
  T330 piece 2327. found/Pnp2327 -- the network output is the level blocks, and keys decode back (cell 3, local check
  of a run record).

  A strictly increasing list has every value at most once (srt_cnt). So when the event keys of one register are
  padded by a strictly increasing list above all level blocks to length 2^k, the sorting network returns exactly the
  level blocks followed by the padding (sorted_blocks: sort_eq of Pnp2323 with gk_srt and cnt_gk of Pnp2326). A key
  decodes back by division with remainder done by counting (dm: dm B (q B + r) = (q, r) for r < B, dm_kb), so the
  verifier reads level, step and event kind from the sorted keys without a division primitive.
    * srt_cnt, sorted_blocks, dm, dm_inv, kb_inj, dm_kb.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2326

namespace Found.Pnp2327

set_option autoImplicit false

open Found.Pnp2303 (Op)
open Found.Pnp2305 (Ev)
open Found.Pnp2281 (beq_self)
open Found.Pnp2300 (beq_eq)
open Found.Pnp2310 (ltb ltb_lt cnt srt srt_tail cnt_below add_cancel_left)
open Found.Pnp2311 (srtB cnt_app)
open Found.Pnp2323 (kb kb_hi sort_eq)
open Found.Pnp2324 (evI)
open Found.Pnp2325 (AllGe)
open Found.Pnp2326 (kA gk LvLt srt_app gk_srt cnt_gk)

theorem srt_cnt (a : Nat) : forall l : List Nat, srt l = true -> cnt a l <= 1
  | [], _ => Nat.zero_le 1
  | b :: l, h => by
    show (match Nat.beq a b with | true => 1 | false => 0) + cnt a l <= 1
    cases hb : Nat.beq a b with
    | false =>
      show 0 + cnt a l <= 1
      rw [Nat.zero_add]
      exact srt_cnt a l (srt_tail b l h)
    | true =>
      have e : a = b := beq_eq a b hb
      cases l with
      | nil => exact Nat.le_refl 1
      | cons c l =>
        have h2 : (ltb b c && srt (c :: l)) = true := h
        cases hc : ltb b c with
        | false => rw [hc] at h2; cases h2
        | true =>
          rw [hc] at h2
          rw [cnt_below a l c h2 (by rw [e]; exact ltb_lt b c hc)]
          exact Nat.le_refl 1

/-- The sorting network on the padded event keys of one register returns the level blocks and the padding. -/
theorem sorted_blocks (k B L : Nat) (A : List (Op × Nat)) (pad : List Nat)
    (hlen : (kA B (evI 0 A) ++ pad).length = 2 ^ k) (hB : 0 + A.length <= B) (hL : LvLt L (evI 0 A))
    (hp : srt pad = true) (hg : AllGe (kb 4 (kb B L 0) 0) pad) :
    srtB k (kA B (evI 0 A) ++ pad) = gk B (evI 0 A) L ++ pad := by
  have g := gk_srt B A hB L
  have hm : srt (gk B (evI 0 A) L ++ pad) = true := srt_app _ _ _ g.1 hp g.2 hg
  have hc : forall a, cnt a (gk B (evI 0 A) L ++ pad) = cnt a (kA B (evI 0 A) ++ pad) := fun a => by
    rw [cnt_app, cnt_app, cnt_gk B L a _ hL]
  exact sort_eq k _ _ hlen (fun a => by rw [<- hc a]; exact srt_cnt a _ hm) hm hc

/-- Division with remainder by counting. -/
def dm (B : Nat) : Nat -> Nat × Nat
  | 0 => (0, 0)
  | n + 1 => match Nat.beq ((dm B n).2 + 1) B with
    | true => ((dm B n).1 + 1, 0)
    | false => ((dm B n).1, (dm B n).2 + 1)

theorem dm_inv (B : Nat) (hB : 0 < B) : forall n : Nat, kb B (dm B n).1 (dm B n).2 = n /\ (dm B n).2 < B
  | 0 => And.intro (Nat.zero_mul B) hB
  | n + 1 => by
    have ih := dm_inv B hB n
    show kb B (match Nat.beq ((dm B n).2 + 1) B with
        | true => ((dm B n).1 + 1, 0)
        | false => ((dm B n).1, (dm B n).2 + 1)).1
      (match Nat.beq ((dm B n).2 + 1) B with
        | true => ((dm B n).1 + 1, 0)
        | false => ((dm B n).1, (dm B n).2 + 1)).2 = n + 1 /\
      (match Nat.beq ((dm B n).2 + 1) B with
        | true => ((dm B n).1 + 1, 0)
        | false => ((dm B n).1, (dm B n).2 + 1)).2 < B
    cases h : Nat.beq ((dm B n).2 + 1) B with
    | true =>
      have e : (dm B n).2 + 1 = B := beq_eq _ _ h
      refine And.intro ?_ hB
      show ((dm B n).1 + 1) * B + 0 = n + 1
      have h1 : ((dm B n).1 + 1) * B + 0 = (dm B n).1 * B + ((dm B n).2 + 1) := by
        rw [Nat.add_zero, Nat.succ_mul, e]
      exact h1.trans (congrArg Nat.succ ih.1)
    | false =>
      refine And.intro ?_ ?_
      · show (dm B n).1 * B + ((dm B n).2 + 1) = n + 1
        exact congrArg Nat.succ ih.1
      · cases Nat.lt_or_ge ((dm B n).2 + 1) B with
        | inl hl => exact hl
        | inr hg =>
          have e : (dm B n).2 + 1 = B := Nat.le_antisymm ih.2 hg
          rw [e, beq_self] at h
          cases h

theorem kb_inj (B a a' t t' : Nat) (ht : t < B) (ht' : t' < B) (h : kb B a t = kb B a' t') : a = a' /\ t = t' := by
  have ea : a = a' := by
    cases Nat.lt_or_ge a a' with
    | inl hl => exact absurd h (Nat.ne_of_lt (kb_hi B a a' t t' hl ht))
    | inr hg =>
      cases Nat.lt_or_ge a' a with
      | inl hl => exact absurd h.symm (Nat.ne_of_lt (kb_hi B a' a t' t hl ht'))
      | inr hg' => exact Nat.le_antisymm hg' hg
  refine And.intro ea ?_
  rw [ea] at h
  exact add_cancel_left _ _ _ h

/-- Decoding a key: dm B (kb B q r) = (q, r) when r < B. -/
theorem dm_kb (B q r : Nat) (hr : r < B) : dm B (kb B q r) = (q, r) := by
  have hB : 0 < B := Nat.lt_of_le_of_lt (Nat.zero_le r) hr
  have d := dm_inv B hB (kb B q r)
  have e := kb_inj B _ _ _ _ d.2 hr d.1
  show dm B (kb B q r) = (q, r)
  cases hd : dm B (kb B q r) with
  | mk u v =>
    rw [hd] at e
    have e1 : u = q := e.1
    have e2 : v = r := e.2
    rw [e1, e2]

end Found.Pnp2327
#print axioms Found.Pnp2327.srt_cnt
#print axioms Found.Pnp2327.sorted_blocks
#print axioms Found.Pnp2327.dm
#print axioms Found.Pnp2327.dm_inv
#print axioms Found.Pnp2327.kb_inj
#print axioms Found.Pnp2327.dm_kb

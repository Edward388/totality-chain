/-
  T330 piece 373. found/Pnp373 -- counting the bad restrictions (route W, algorithmic side:
  thirty-sixth piece toward satisfiability of bounded-depth circuits; the counting half of the
  switching lemma).

  A restriction vector of length n with k + s stars is bad when the canonical decision tree of D
  under it has height at least s. Each bad vector v is related to the pair (code vector, flat side
  information) of the chain of a long path (Pnp370), the code has k stars (Pnp366), the flat side
  information is a sequence of s triples with positions below the width w (Pnp372), and the pair
  determines v (Pnp371.code_inj2). Counting through this relation (rel_le, no choice needed: the
  witnesses are only used inside proofs):
      #bad(n, k + s) <= cR n k * (4 w)^s.
    * rel_le, filtB, mem_filtB, nodup_filtB, add_cancel_r;
    * info2_pos, len_snds, good_info2, len_info2, BadRel, bad_rel;
    * eqBB, eqT, bad_count.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp372

namespace Found.Pnp373

open Found.Pnp337 (Term DNF)
open Found.Pnp339 (vs ct)
open Found.Pnp340 (ht)
open Found.Pnp341 (long_path)
open Found.Pnp343 (ct_good nf_free)
open Found.Pnp344 (updL)
open Found.Pnp350 (Cst)
open Found.Pnp356 (ct_blocksF)
open Found.Pnp362 (Blocks sigs pis allB mem_app_inv)
open Found.Pnp363 (ChainL)
open Found.Pnp364 (fsts fsts_len fsts_mem Sz)
open Found.Pnp365 (get vecFrom len_vec)
open Found.Pnp366 (stars code_stars)
open Found.Pnp367 (nf_dist)
open Found.Pnp368 (NodupB erase1 erase_len mem_erase eqL eqL_eq eqL_refl eqP eqP_eq eqP_refl prodL
  len_prodL mem_prodL len_app)
open Found.Pnp369 (eqOB eqOB_eq eqOB_refl VK cR len_vk vk_complete vk_sound vk_nodup)
open Found.Pnp370 (PB chain_of_blk3)
open Found.Pnp371 (snds info2 code_inj2)
open Found.Pnp372 (Tri fl unfl unfl_fl GoodI TL len_tl tl_complete len_fl mem_fl)
open Found.Pnp115 (mem_cons_cases)

/-- Counting through a relation: each element of a repetition-free L has a witness in M, and a
    witness determines the element. -/
theorem rel_le {α β : Type} (ea : α -> α -> Bool) (eb : β -> β -> Bool)
    (hreA : forall a, ea a a = true) (heqB : forall a b, eb a b = true -> a = b)
    (hreB : forall a, eb a a = true) (R : α -> β -> Prop) :
    forall (L : List α) (M : List β), NodupB ea L -> (forall a, a ∈ L -> Exists fun m => m ∈ M /\ R a m) ->
      (forall a b m, a ∈ L -> b ∈ L -> R a m -> R b m -> a = b) -> L.length <= M.length
  | [], _, _, _, _ => Nat.zero_le _
  | a :: L, M, hn, hm, hi => by
    have hn' : (forall b, b ∈ L -> ea b a = false) /\ NodupB ea L := hn
    obtain ⟨m, hmM, hRm⟩ := hm a (List.Mem.head L)
    have hM : forall b, b ∈ L -> Exists fun m' => m' ∈ erase1 eb m M /\ R b m' := fun b hb => by
      obtain ⟨m', hm', hR'⟩ := hm b (List.Mem.tail a hb)
      refine ⟨m', mem_erase eb m M m' hm' ?_, hR'⟩
      cases e : eb m' m with
      | false => rfl
      | true =>
        have e' : m' = m := heqB _ _ e
        rw [e'] at hR'
        have hab : b = a := hi b a m (List.Mem.tail a hb) (List.Mem.head L) hR' hRm
        have h1 := hn'.1 b hb
        rw [hab, hreA a] at h1; cases h1
    have ih := rel_le ea eb hreA heqB hreB R L (erase1 eb m M) hn'.2 hM
      (fun x y z hx hy => hi x y z (List.Mem.tail a hx) (List.Mem.tail a hy))
    have hl := erase_len eb hreB m M hmM
    show L.length + 1 <= M.length
    rw [← hl]
    exact Nat.succ_le_succ ih

/-- Keep the entries passing g. -/
def filtB {α : Type} (g : α -> Bool) : List α -> List α
  | [] => []
  | x :: l => match g x with
    | true => x :: filtB g l
    | false => filtB g l

theorem mem_filtB {α : Type} (g : α -> Bool) : forall (l : List α) (x : α), x ∈ filtB g l ->
    x ∈ l /\ g x = true
  | [], _, h => nomatch h
  | y :: l, x, h => by
    have h' : x ∈ (match g y with
      | true => y :: filtB g l
      | false => filtB g l) := h
    cases e : g y with
    | true =>
      rw [e] at h'
      cases mem_cons_cases h' with
      | inl ex => rw [ex]; exact And.intro (List.Mem.head l) e
      | inr h2 =>
        have ih := mem_filtB g l x h2
        exact And.intro (List.Mem.tail y ih.1) ih.2
    | false =>
      rw [e] at h'
      have ih := mem_filtB g l x h'
      exact And.intro (List.Mem.tail y ih.1) ih.2

theorem nodup_filtB {α : Type} (ea : α -> α -> Bool) (g : α -> Bool) :
    forall l : List α, NodupB ea l -> NodupB ea (filtB g l)
  | [], _ => True.intro
  | y :: l, h => by
    have h' : (forall b, b ∈ l -> ea b y = false) /\ NodupB ea l := h
    show NodupB ea (match g y with
      | true => y :: filtB g l
      | false => filtB g l)
    cases g y with
    | true => exact And.intro (fun b hb => h'.1 b (mem_filtB g l b hb).1) (nodup_filtB ea g l h'.2)
    | false => exact nodup_filtB ea g l h'.2

theorem add_cancel_r : forall (s a k : Nat), a + s = k + s -> a = k
  | 0, _, _, h => h
  | s + 1, a, k, h => add_cancel_r s a k (Nat.succ.inj h)

theorem info2_pos (D : DNF) (w : Nat) (hw : forall t, t ∈ D -> t.length <= w) :
    forall bs : Blocks, Sz D bs -> forall q, q ∈ info2 bs -> forall i, i ∈ q.1 -> i < w
  | [], _, _, h, _, _ => nomatch h
  | (t, S, pi) :: bs, hs, q, hq, i, hi => by
    cases mem_cons_cases hq with
    | inl e =>
      rw [e] at hi
      exact Nat.lt_of_lt_of_le (hs.2.2.1 i hi) (hw t hs.1)
    | inr hq' => exact info2_pos D w hw bs hs.2.2.2 q hq' i hi

theorem len_snds : forall p : List (Nat × Bool), (snds p).length = p.length
  | [] => rfl
  | _ :: p => congrArg Nat.succ (len_snds p)

theorem good_info2 (D : DNF) : forall bs : Blocks, Sz D bs -> PB bs -> GoodI (info2 bs)
  | [], _, _ => True.intro
  | (t, S, pi) :: bs, hs, hp => by
    refine ⟨by rw [len_snds]; exact hs.2.1, ?_, good_info2 D bs hs.2.2.2 hp.2.2⟩
    rw [hs.2.1]
    cases pi with
    | nil => exact False.elim (hp.2.1 rfl)
    | cons x q => exact Nat.succ_le_succ (Nat.zero_le _)

theorem len_info2 (D : DNF) : forall bs : Blocks, Sz D bs ->
    ((info2 bs).map (fun p => p.1.length)).foldr (fun a b => a + b) 0 = (pis bs).length
  | [], _ => rfl
  | (t, S, pi) :: bs, hs => by
    show S.length + ((info2 bs).map (fun p => p.1.length)).foldr (fun a b => a + b) 0 =
      (pi ++ pis bs).length
    rw [len_app, len_info2 D bs hs.2.2.2, hs.2.1]

/-- The relation between a bad vector and its (code vector, flat side information). -/
def BadRel (D : DNF) (n : Nat) (v : List (Option Bool)) (m : List Tri × List (Option Bool)) : Prop :=
  Exists fun bs : Blocks => ChainL D (get v) bs /\ PB bs /\ (forall u, u ∈ allB bs -> u < n) /\
    GoodI (info2 bs) /\ m = (fl (info2 bs), vecFrom (updL (get v) (sigs bs)) 0 n)

theorem bad_rel (D : DNF) (n k s w : Nat) (hcst : forall t, t ∈ D -> Cst t)
    (hn : forall t, t ∈ D -> forall u, u ∈ vs t -> u < n) (hw : forall t, t ∈ D -> t.length <= w)
    (v : List (Option Bool)) (hv : v ∈ VK n (k + s)) (hb : s <= ht (ct D (get v))) :
    Exists fun m => m ∈ prodL (VK n k) (TL w s) /\ BadRel D n v m := by
  have hsd := vk_sound n (k + s) v hv
  obtain ⟨p, hpl, T', hf⟩ := long_path s (ct D (get v)) hb
  have hblk := ct_blocksF D (get v) p T' hf
  have hnf := ct_good D (get v) p T' hf
  obtain ⟨bs, hc, hp, hs, ha, hvs, hpb⟩ := chain_of_blk3 D (get v) p hcst hblk hnf
  have hlt : forall u, u ∈ allB bs -> u < n := fun u hu => by
    obtain ⟨t, ht', hut⟩ := hvs u hu
    exact hn t ht' u hut
  have hfree : forall u, u ∈ allB bs -> get v u = none := fun u hu => by
    rw [ha] at hu
    obtain ⟨x, hx, ex⟩ := fsts_mem p u hu
    rw [← ex]; exact nf_free p (get v) hnf x hx
  have hst := code_stars v n hsd.1 bs (by rw [ha]; exact nf_dist p (get v) hnf) hfree hlt
  rw [ha, fsts_len, hpl, hsd.2] at hst
  have hk := add_cancel_r s _ k hst
  have hg := good_info2 D bs hs hpb
  have hfl : (fl (info2 bs)).length = s := by
    rw [len_fl (info2 bs) hg, len_info2 D bs hs, hp, hpl]
  refine ⟨(fl (info2 bs), vecFrom (updL (get v) (sigs bs)) 0 n), ?_, ⟨bs, hc, hpb, hlt, hg, rfl⟩⟩
  have hc1 : vecFrom (updL (get v) (sigs bs)) 0 n ∈ VK n k := by
    have h0 := vk_complete (vecFrom (updL (get v) (sigs bs)) 0 n)
    rw [len_vec, hk] at h0
    exact h0
  have hc2 : fl (info2 bs) ∈ TL w s := by
    have h0 := tl_complete w (fl (info2 bs)) (mem_fl w (info2 bs) (info2_pos D w hw bs hs))
    rw [hfl] at h0
    exact h0
  exact mem_prodL (VK n k) _ hc1 (TL w s) (fl (info2 bs)) hc2

/-- Equality tests on Bool and on triples. -/
def eqBB : Bool -> Bool -> Bool
  | false, false => true
  | false, true => false
  | true, false => false
  | true, true => true

theorem eqBB_eq : forall a b : Bool, eqBB a b = true -> a = b
  | false, false, _ => rfl
  | false, true, h => nomatch h
  | true, false, h => nomatch h
  | true, true, _ => rfl

theorem eqBB_refl : forall a : Bool, eqBB a a = true
  | false => rfl
  | true => rfl

def eqT : Tri -> Tri -> Bool := eqP (fun a b => Nat.beq a b) (eqP eqBB eqBB)

theorem eqT_eq : forall a b : Tri, eqT a b = true -> a = b :=
  eqP_eq _ _ (fun a b h => Found.Pnp329.beq_eq a b h) (eqP_eq eqBB eqBB eqBB_eq eqBB_eq)

theorem eqT_refl : forall a : Tri, eqT a a = true :=
  eqP_refl _ _ (fun a => Found.Pnp115.beq_self a) (eqP_refl eqBB eqBB eqBB_refl eqBB_refl)

/-- The counting half of the switching lemma. -/
theorem bad_count (D : DNF) (n k s w : Nat) (hcst : forall t, t ∈ D -> Cst t)
    (hn : forall t, t ∈ D -> forall u, u ∈ vs t -> u < n) (hw : forall t, t ∈ D -> t.length <= w) :
    (filtB (fun v => Nat.ble s (ht (ct D (get v)))) (VK n (k + s))).length <= cR n k * (w * 4) ^ s := by
  rw [← len_vk n k, ← len_tl w s, Nat.mul_comm, ← len_prodL (VK n k) (TL w s)]
  refine rel_le (eqL eqOB) (eqP (eqL eqT) (eqL eqOB))
    (eqL_refl eqOB eqOB_refl)
    (eqP_eq (eqL eqT) (eqL eqOB) (eqL_eq eqT eqT_eq) (eqL_eq eqOB eqOB_eq))
    (eqP_refl (eqL eqT) (eqL eqOB) (eqL_refl eqT eqT_refl) (eqL_refl eqOB eqOB_refl))
    (BadRel D n) _ _ (nodup_filtB _ _ _ (vk_nodup n (k + s))) (fun v hv => ?_) ?_
  · have hm := mem_filtB _ _ v hv
    exact bad_rel D n k s w hcst hn hw v hm.1 (Nat.le_of_ble_eq_true hm.2)
  · intro a b m ha hb hRa hRb
    obtain ⟨bs1, c1, p1, hB1, g1, e1⟩ := hRa
    obtain ⟨bs2, c2, p2, hB2, g2, e2⟩ := hRb
    have e := e1.symm.trans e2
    have hf : fl (info2 bs1) = fl (info2 bs2) := congrArg Prod.fst e
    have hc : vecFrom (updL (get a) (sigs bs1)) 0 n = vecFrom (updL (get b) (sigs bs2)) 0 n :=
      congrArg Prod.snd e
    have hi : info2 bs1 = info2 bs2 := by
      rw [← unfl_fl (info2 bs1) g1, ← unfl_fl (info2 bs2) g2, hf]
    have la := (vk_sound n (k + s) a (mem_filtB _ _ a ha).1).1
    have lb := (vk_sound n (k + s) b (mem_filtB _ _ b hb).1).1
    exact code_inj2 D n a b la lb bs1 bs2 c1 c2 p1 p2 hB1 hB2 hi hc

end Found.Pnp373

#print axioms Found.Pnp373.rel_le
#print axioms Found.Pnp373.mem_filtB
#print axioms Found.Pnp373.nodup_filtB
#print axioms Found.Pnp373.add_cancel_r
#print axioms Found.Pnp373.info2_pos
#print axioms Found.Pnp373.len_snds
#print axioms Found.Pnp373.good_info2
#print axioms Found.Pnp373.len_info2
#print axioms Found.Pnp373.bad_rel
#print axioms Found.Pnp373.eqT_eq
#print axioms Found.Pnp373.eqT_refl
#print axioms Found.Pnp373.bad_count
#print axioms Found.Pnp373.eqBB_eq
#print axioms Found.Pnp373.eqBB_refl

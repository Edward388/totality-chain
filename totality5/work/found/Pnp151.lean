/-
  T330 piece 151. found/Pnp151 -- enumerating the codes of the matching switching lemma
  (proof complexity ladder, step 3: bounded-depth Frege).

  lists E k enumerates the lists of length k over E (length |E|^k), upto E k the lists of
  length at most k (length at most (k+1)|E|^k when E is nonempty). The codes of Pnp150 live in
  codeM w s (at most s masks, each of length at most w with entries below 3) and codeA K s
  (exactly s answer indices below K): masks_mem, ans_mem, len_codeM, len_codeA. Two counting
  tools: lsum_ge_mem (a term is at most the sum) and lsum_witness (a Boolean count is at most a
  sum over witnesses).
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp150

namespace Found.Pnp151

open Found.Pnp65 (bv)
open Found.Pnp115 (lsum mem_cons_cases lsum_le lsum_const_le)
open Found.Pnp116 (len_app)
open Found.Pnp119 (cm mem_cm_of)
open Found.Pnp120 (mapL mem_mapL)
open Found.Pnp124 (rng mem_rng_of len_rng len_mapL lsum_const_eq)
open Found.Pnp145 (lsum_congr)

def lists {α : Type} (E : List α) : Nat -> List (List α)
  | 0 => [[]]
  | k + 1 => cm (fun a => mapL (fun t => a :: t) (lists E k)) E

theorem mem_lists {α : Type} (E : List α) : forall (l : List α), (forall a, a ∈ l -> a ∈ E) -> l ∈ lists E l.length
  | [], _ => List.Mem.head _
  | a :: l, h =>
    mem_cm_of (fun b => mapL (fun t => b :: t) (lists E l.length)) (a :: l) a
      (mem_mapL (fun t => a :: t) l (lists E l.length) (mem_lists E l (fun b hb => h b (List.Mem.tail a hb))))
      E (h a (List.Mem.head l))

theorem len_cm {α β : Type} (f : α -> List β) : forall L : List α, (cm f L).length = lsum (fun u => (f u).length) L
  | [] => rfl
  | u :: L => by
    show (f u ++ cm f L).length = (f u).length + lsum (fun u => (f u).length) L
    rw [len_app, len_cm f L]

theorem len_lists {α : Type} (E : List α) : forall k, (lists E k).length = E.length ^ k
  | 0 => rfl
  | k + 1 => by
    show (cm (fun a => mapL (fun t => a :: t) (lists E k)) E).length = E.length ^ k * E.length
    have e : lsum (fun a => (mapL (fun t => a :: t) (lists E k)).length) E = lsum (fun _ => E.length ^ k) E :=
      lsum_congr _ _ E (fun a _ => (len_mapL (fun t => a :: t) (lists E k)).trans (len_lists E k))
    rw [len_cm, e, lsum_const_eq]
    exact Nat.mul_comm _ _

def upto {α : Type} (E : List α) (k : Nat) : List (List α) := cm (fun j => lists E j) (rng (k + 1))

theorem mem_upto {α : Type} (E : List α) (k : Nat) (l : List α) (hl : l.length <= k) (h : forall a, a ∈ l -> a ∈ E) :
    l ∈ upto E k :=
  mem_cm_of (fun j => lists E j) l l.length (mem_lists E l h) (rng (k + 1))
    (mem_rng_of (k + 1) l.length (Nat.lt_succ_of_le hl))

theorem pow_le_pow' (c : Nat) (hc : 1 <= c) (j : Nat) : forall k, j <= k -> c ^ j <= c ^ k
  | 0, h => by
    have e := Nat.le_antisymm h (Nat.zero_le j)
    subst e
    exact Nat.le_refl _
  | k + 1, h => by
    cases Nat.lt_or_ge j (k + 1) with
    | inl hl =>
      have ih := pow_le_pow' c hc j k (Nat.le_of_lt_succ hl)
      have e : c ^ k * 1 <= c ^ k * c := Nat.mul_le_mul_left (c ^ k) hc
      exact Nat.le_trans ih (Nat.le_trans (Nat.le_of_eq (Nat.mul_one (c ^ k)).symm) e)
    | inr hg =>
      have e := Nat.le_antisymm h hg
      subst e
      exact Nat.le_refl _

theorem pow_le_base (a b : Nat) (h : a <= b) : forall s, a ^ s <= b ^ s
  | 0 => Nat.le_refl 1
  | s + 1 => Nat.mul_le_mul (pow_le_base a b h s) h

theorem len_upto {α : Type} (E : List α) (hE : 1 <= E.length) (k : Nat) :
    (upto E k).length <= (k + 1) * E.length ^ k := by
  show (cm (fun j => lists E j) (rng (k + 1))).length <= (k + 1) * E.length ^ k
  rw [len_cm]
  have h := lsum_const_le (fun j => (lists E j).length) (E.length ^ k) (rng (k + 1)) (fun j hj => by
    show (lists E j).length <= E.length ^ k
    rw [len_lists]
    exact pow_le_pow' E.length hE j k (Nat.le_of_lt_succ (Found.Pnp124.mem_rng (k + 1) j hj)))
  rw [len_rng] at h
  exact h

theorem one_le_len {α : Type} (a : α) : forall L : List α, a ∈ L -> 1 <= L.length
  | [], h => nomatch h
  | _ :: _, _ => Nat.succ_le_succ (Nat.zero_le _)

/-! The codes. -/

def maskE (w : Nat) : List (List Nat) := upto (rng 3) w
def codeM (w s : Nat) : List (List (List Nat)) := upto (maskE w) s
def codeA (K s : Nat) : List (List Nat) := lists (rng K) s

theorem masks_mem (w s : Nat) (masks : List (List Nat)) (h1 : masks.length <= s)
    (h2 : forall mk, mk ∈ masks -> mk.length <= w /\ forall c, c ∈ mk -> c < 3) : masks ∈ codeM w s :=
  mem_upto (maskE w) s masks h1 (fun mk hm =>
    mem_upto (rng 3) w mk (h2 mk hm).1 (fun c hc => mem_rng_of 3 c ((h2 mk hm).2 c hc)))

theorem ans_mem (K s : Nat) (ans : List Nat) (h1 : ans.length = s) (h2 : forall a, a ∈ ans -> a < K) :
    ans ∈ codeA K s := by
  rw [<- h1]
  exact mem_lists (rng K) ans (fun a ha => mem_rng_of K a (h2 a ha))

theorem len_codeA (K s : Nat) : (codeA K s).length = K ^ s := by
  show (lists (rng K) s).length = K ^ s
  rw [len_lists, len_rng]

theorem len_maskE (w : Nat) : (maskE w).length <= (w + 1) * 3 ^ w := by
  have h := len_upto (rng 3) (Nat.succ_le_succ (Nat.zero_le 2)) w
  rw [len_rng] at h
  exact h

theorem len_codeM (w s : Nat) : (codeM w s).length <= (s + 1) * ((w + 1) * 3 ^ w) ^ s := by
  have hE : 1 <= (maskE w).length :=
    one_le_len [] (maskE w) (mem_upto (rng 3) w [] (Nat.zero_le w) (fun _ h => nomatch h))
  exact Nat.le_trans (len_upto (maskE w) hE s)
    (Nat.mul_le_mul_left (s + 1) (pow_le_base _ _ (len_maskE w) s))

/-! Counting tools. -/

theorem lsum_ge_mem {α : Type} (h : α -> Nat) : forall (L : List α) (a : α), a ∈ L -> h a <= lsum h L
  | [], _, hm => nomatch hm
  | b :: L, a, hm => by
    show h a <= h b + lsum h L
    cases mem_cons_cases hm with
    | inl e =>
      rw [e]
      exact Nat.le_add_right _ _
    | inr h2 => exact Nat.le_trans (lsum_ge_mem h L a h2) (Nat.le_add_left _ _)

theorem lsum_witness {α β : Type} (P : α -> Bool) (Q : α -> β -> Nat) (L : List α) (B : List β)
    (h : forall a, a ∈ L -> P a = true -> Exists fun b => b ∈ B /\ 1 <= Q a b) :
    lsum (fun a => bv (P a)) L <= lsum (fun a => lsum (fun b => Q a b) B) L :=
  lsum_le _ _ L (fun a ha => by
    cases e : P a with
    | false => exact Nat.zero_le _
    | true =>
      have ⟨b, hb⟩ := h a ha e
      exact Nat.le_trans hb.2 (lsum_ge_mem (fun b => Q a b) B b hb.1))

end Found.Pnp151

#print axioms Found.Pnp151.mem_lists
#print axioms Found.Pnp151.len_cm
#print axioms Found.Pnp151.len_lists
#print axioms Found.Pnp151.mem_upto
#print axioms Found.Pnp151.pow_le_pow'
#print axioms Found.Pnp151.pow_le_base
#print axioms Found.Pnp151.len_upto
#print axioms Found.Pnp151.one_le_len
#print axioms Found.Pnp151.masks_mem
#print axioms Found.Pnp151.ans_mem
#print axioms Found.Pnp151.len_codeA
#print axioms Found.Pnp151.len_maskE
#print axioms Found.Pnp151.len_codeM
#print axioms Found.Pnp151.lsum_ge_mem
#print axioms Found.Pnp151.lsum_witness

/-
  lib/acc/AccNatListCnt.lean — T46 shared library, P vs NP cell 5' (round 828). **Position lists: counts, duplicates and
  membership.** For lists of positions: Nat.beq is symmetric (beq_symm); a position in the list has count at least 1
  (cnt_mem); a list in which every position occurs at most once is duplicate-free in the sense of AccFacetList.nd
  (nd_of_cnt); memB agrees with list membership (mem_of_memB, memB_of_mem); len is List.length (len_length); a bounded
  universal check over gates (allG, allG_get). Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccMixPairCap3
namespace LibAccNatListCnt
set_option autoImplicit false
open LibAccFacetList (memB nd)
open LibAccZsList (len lsum)
open LibAccTripSplit (ic)

theorem beq_symm : ∀ a b : Nat, Nat.beq a b = Nat.beq b a
  | 0, 0 => rfl
  | 0, _ + 1 => rfl
  | _ + 1, 0 => rfl
  | a + 1, b + 1 => beq_symm a b

def cnt (q : Nat) (L : List Nat) : Nat := lsum (ic (fun e => e) q) 0 L

theorem cnt_cons (q i : Nat) (L : List Nat) : cnt q (i :: L) = cond (Nat.beq i q) 1 0 + cnt q L := rfl

theorem cnt_mem (q : Nat) : ∀ L : List Nat, memB L q = true → 1 ≤ cnt q L
  | [], h => Bool.noConfusion h
  | i :: L, h => by
    rw [cnt_cons]
    have h' : (Nat.beq q i || memB L q) = true := h
    cases hb : Nat.beq q i
    · rw [hb] at h'
      exact Nat.le_trans (cnt_mem q L h') (Nat.le_add_left _ _)
    · rw [beq_symm i q, hb]
      exact Nat.le_add_right 1 _

theorem nd_of_cnt : ∀ L : List Nat, (∀ q, cnt q L ≤ 1) → nd L = true
  | [], _ => rfl
  | i :: L, h => by
    have ht : ∀ q, cnt q L ≤ 1 := fun q => Nat.le_trans (Nat.le_add_left _ _) (h q)
    show (!memB L i && nd L) = true
    rw [nd_of_cnt L ht]
    cases hm : memB L i
    · rfl
    · exfalso
      have a := h i
      rw [cnt_cons, LibMod.beq_self] at a
      have b := cnt_mem i L hm
      have c : 1 + 1 ≤ 1 := Nat.le_trans (Nat.add_le_add_left b 1) a
      exact Nat.lt_irrefl 1 c

theorem mem_of_memB (j : Nat) : ∀ L : List Nat, memB L j = true → j ∈ L
  | [], h => Bool.noConfusion h
  | i :: L, h => by
    have h' : (Nat.beq j i || memB L j) = true := h
    cases hb : Nat.beq j i
    · rw [hb] at h'; exact List.Mem.tail _ (mem_of_memB j L h')
    · rw [LibMod.beq_true hb]; exact List.Mem.head _

theorem memB_of_mem (j : Nat) : ∀ L : List Nat, j ∈ L → memB L j = true
  | [], h => by cases h
  | i :: L, h => by
    show (Nat.beq j i || memB L j) = true
    cases h with
    | head => rw [LibMod.beq_self]; rfl
    | tail _ h' => rw [memB_of_mem j L h']; cases Nat.beq j i <;> rfl

theorem len_length {β : Type} : ∀ L : List β, len L = L.length
  | [] => rfl
  | _ :: L => by show len L + 1 = L.length + 1; rw [len_length L]

def allG : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | r + 1, P => allG r P && P r

theorem allG_get (P : Nat → Bool) : ∀ r, allG r P = true → ∀ g, g < r → P g = true
  | 0, _, g, hg => absurd hg (Nat.not_lt_zero g)
  | r + 1, h, g, hg => by
    have h' : (allG r P && P r) = true := h
    cases ha : allG r P
    · rw [ha] at h'; exact Bool.noConfusion h'
    · rw [ha] at h'
      match Nat.lt_or_ge g r with
      | Or.inl hlt => exact allG_get P r ha g hlt
      | Or.inr hge =>
        have e : g = r := Nat.le_antisymm (Nat.le_of_lt_succ hg) hge
        rw [e]; exact h'

end LibAccNatListCnt

#print axioms LibAccNatListCnt.beq_symm
#print axioms LibAccNatListCnt.cnt
#print axioms LibAccNatListCnt.cnt_mem
#print axioms LibAccNatListCnt.nd_of_cnt
#print axioms LibAccNatListCnt.mem_of_memB
#print axioms LibAccNatListCnt.memB_of_mem
#print axioms LibAccNatListCnt.len_length
#print axioms LibAccNatListCnt.allG
#print axioms LibAccNatListCnt.allG_get

#print axioms LibAccNatListCnt.cnt_cons

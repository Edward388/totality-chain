/-
  lang/PairCommon — one constant for all pair relations of finitely many root sequences (LGL P2d-0, T4, K7c,
  MG9d-3c-3h, toward the hypotheses hlG, hlB of lang/RootIdx.pick_idx_int). lang/ConjPair.conj_pair gives, for each
  pair of distinct indices i ≠ i2 < n, its own d with b (x_i,N − x_i2,N) = ι(d + 1) + m_N E for every N; the
  root bound (lang/PairIdx) needs one D for all pairs. A relation with d gives one with D whenever d + 1 divides
  D + 1 (rel_mono: multiply b and E by the quotient), and over the finite list of index pairs (allP, mem_all)
  the constants combine as D″ + 1 = (D′ + 1)(d + 1) (common_list), so one D serves every pair (common_dep).
    mem_app_l, mem_app_r, rowP, allP, le_succ_of, mem_row, mem_all, common_list, rel_mono, common_dep
  Lean 4 core plus lang/RootFix, lib/Semi (lib_nat); proofs by hand (lib_ring), no axioms.
-/
import lang.RootFix
import lib.Semi
import lib.RingTac

namespace PairCommon

open DetChain LibRing
open LibInt (intR)
open PolQuotZ (QT qRing)
open AdjRootZ (iota)
open LocDich (intZT)
open RootFix (iota_nat_mul)

theorem mem_app_l {A : Type} (x : A) : ∀ l r : List A, x ∈ l → x ∈ l ++ r
  | [], _, h => nomatch h
  | a :: l, r, h => by
    cases h with
    | head => exact List.Mem.head (l ++ r)
    | tail _ h' => exact List.Mem.tail a (mem_app_l x l r h')

theorem mem_app_r {A : Type} (x : A) : ∀ l r : List A, x ∈ r → x ∈ l ++ r
  | [], _, h => h
  | a :: l, r, h => List.Mem.tail a (mem_app_r x l r h)

/-- the pairs (i, k), k < K. -/
def rowP (i : Nat) : Nat → List (Nat × Nat)
  | 0 => []
  | K + 1 => (i, K) :: rowP i K

/-- the pairs (i, k), i < n, k < m. -/
def allP (m : Nat) : Nat → List (Nat × Nat)
  | 0 => []
  | n + 1 => rowP n m ++ allP m n

/-- k ≤ m, k ≠ m give k + 1 ≤ m. -/
theorem le_succ_of (b m : Nat) (h : b ≤ m) (hne : b = m → False) : b + 1 ≤ m := by
  cases h with
  | refl => exact absurd rfl hne
  | step h' => exact Nat.succ_le_succ h'

theorem mem_row (i : Nat) : ∀ K k : Nat, k < K → (i, k) ∈ rowP i K
  | 0, _, h => nomatch h
  | K + 1, k, h => by
    cases Nat.decEq k K with
    | isTrue e =>
      rw [e]
      exact List.Mem.head (rowP i K)
    | isFalse ne => exact List.Mem.tail (i, K) (mem_row i K k (le_succ_of k K (Nat.le_of_lt_succ h) ne))

theorem mem_all (m : Nat) : ∀ n i k : Nat, i < n → k < m → (i, k) ∈ allP m n
  | 0, _, _, h, _ => nomatch h
  | n + 1, i, k, h, hk => by
    cases Nat.decEq i n with
    | isTrue e =>
      rw [e]
      exact mem_app_l _ (rowP n m) (allP m n) (mem_row n m k hk)
    | isFalse ne => exact mem_app_r _ (rowP n m) (allP m n) (mem_all m n i k (le_succ_of i n (Nat.le_of_lt_succ h) ne) hk)

/-- **one constant for finitely many relations that are stable under multiples.** -/
theorem common_list (Rel : Nat → Nat × Nat → Prop)
    (hmono : ∀ d D c p, D + 1 = (d + 1) * c → Rel d p → Rel D p) :
    ∀ L : List (Nat × Nat), (∀ p, p ∈ L → Exists fun d => Rel d p) → Exists fun D => ∀ p, p ∈ L → Rel D p
  | [], _ => ⟨0, fun _ h => nomatch h⟩
  | q :: L, h => by
    obtain ⟨d, hd⟩ := h q (List.Mem.head L)
    obtain ⟨D', hD'⟩ := common_list Rel hmono L (fun p hp => h p (List.Mem.tail q hp))
    refine ⟨D' * d + D' + d, fun p hp => ?_⟩
    cases hp with
    | head => exact hmono d _ (D' + 1) q (by lib_nat) hd
    | tail _ hp' => exact hmono D' _ (d + 1) p (by lib_nat) (hD' p hp')

/-- **a pair relation with constant d gives one with D when d + 1 divides D + 1.** -/
theorem rel_mono (g : List Int) (y m E b : QT intR intZT g) (d D c : Nat) (hD : D + 1 = (d + 1) * c)
    (h : (qRing intR intZT g).mul b y = (qRing intR intZT g).add ((iota intR intZT g).f (Int.ofNat (d + 1)))
      ((qRing intR intZT g).mul m E)) :
    (qRing intR intZT g).mul ((qRing intR intZT g).mul ((iota intR intZT g).f (Int.ofNat c)) b) y
      = (qRing intR intZT g).add ((iota intR intZT g).f (Int.ofNat (D + 1)))
        ((qRing intR intZT g).mul m ((qRing intR intZT g).mul ((iota intR intZT g).f (Int.ofNat c)) E)) := by
  rw [hD, iota_nat_mul,
    show (qRing intR intZT g).mul ((qRing intR intZT g).mul ((iota intR intZT g).f (Int.ofNat c)) b) y
      = (qRing intR intZT g).mul ((iota intR intZT g).f (Int.ofNat c)) ((qRing intR intZT g).mul b y) by lib_ring, h]
  lib_ring

/-- **one constant D for the pair relations of all distinct indices below n.** -/
theorem common_dep (g : List Int) (n : Nat) (x : (i : Nat) → i < n → Nat → QT intR intZT g)
    (m : Nat → QT intR intZT g)
    (h : ∀ i i2 : Nat, ∀ hi : i < n, ∀ hi2 : i2 < n, (i = i2 → False) → Exists fun d : Nat => ∀ N : Nat,
      Exists fun b : QT intR intZT g => Exists fun E : QT intR intZT g =>
        (qRing intR intZT g).mul b ((qRing intR intZT g).add (x i hi N) ((qRing intR intZT g).neg (x i2 hi2 N)))
          = (qRing intR intZT g).add ((iota intR intZT g).f (Int.ofNat (d + 1))) ((qRing intR intZT g).mul (m N) E)) :
    Exists fun D : Nat => ∀ i i2 : Nat, ∀ hi : i < n, ∀ hi2 : i2 < n, (i = i2 → False) → ∀ N : Nat,
      Exists fun b : QT intR intZT g => Exists fun E : QT intR intZT g =>
        (qRing intR intZT g).mul b ((qRing intR intZT g).add (x i hi N) ((qRing intR intZT g).neg (x i2 hi2 N)))
          = (qRing intR intZT g).add ((iota intR intZT g).f (Int.ofNat (D + 1))) ((qRing intR intZT g).mul (m N) E) := by
  obtain ⟨D, hD⟩ := common_list
    (fun d p => ∀ hi : p.1 < n, ∀ hi2 : p.2 < n, (p.1 = p.2 → False) → ∀ N : Nat,
      Exists fun b : QT intR intZT g => Exists fun E : QT intR intZT g =>
        (qRing intR intZT g).mul b ((qRing intR intZT g).add (x p.1 hi N) ((qRing intR intZT g).neg (x p.2 hi2 N)))
          = (qRing intR intZT g).add ((iota intR intZT g).f (Int.ofNat (d + 1))) ((qRing intR intZT g).mul (m N) E))
    (fun d D c p hc hr hi hi2 hne N => by
      obtain ⟨b, E, hb⟩ := hr hi hi2 hne N
      exact ⟨_, _, rel_mono g _ (m N) E b d D c hc hb⟩)
    (allP n n)
    (fun p _ => by
      cases Nat.decLt p.1 n with
      | isFalse h1 => exact ⟨0, fun hi _ _ => (h1 hi).elim⟩
      | isTrue h1 =>
        cases Nat.decLt p.2 n with
        | isFalse h2 => exact ⟨0, fun _ hi2 _ => (h2 hi2).elim⟩
        | isTrue h2 =>
          cases Nat.decEq p.1 p.2 with
          | isTrue e => exact ⟨0, fun _ _ hne => (hne e).elim⟩
          | isFalse ne =>
            obtain ⟨d, hd⟩ := h p.1 p.2 h1 h2 ne
            exact ⟨d, fun _ _ _ => hd⟩)
  exact ⟨D, fun i i2 hi hi2 hne N => hD (i, i2) (mem_all n n i i2 hi hi2) hi hi2 hne N⟩

end PairCommon

#print axioms PairCommon.mem_app_l
#print axioms PairCommon.mem_app_r
#print axioms PairCommon.rowP
#print axioms PairCommon.allP
#print axioms PairCommon.le_succ_of
#print axioms PairCommon.mem_row
#print axioms PairCommon.mem_all
#print axioms PairCommon.common_list
#print axioms PairCommon.rel_mono
#print axioms PairCommon.common_dep

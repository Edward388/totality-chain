/-
  lang/KronNodes — nodes where a nonzero integer polynomial does not vanish (Kronecker's factorisation, step K4):
  among 0, 1, …, |f| + d − 1 at least d + 1 are not roots of f, since f has fewer than |f| distinct roots
  (lib/Poly.roots_lt over ℤ). At such nodes f(x) ≠ 0, so the values of a factor range over finite divisor lists.
    pickT, pickF        Bool helpers (non-overlapping patterns)
    nz, rts             the non-roots and the roots among 0, …, M − 1 (zero test RatFieldT.isZI)
    len_split           |nz| + |rts| = M
    rts_root, rts_dist  the listed roots are distinct roots
    nz_val, nz_dist     the listed nodes are distinct and f does not vanish there
    many_nodes          f not all zero ⇒ d + 1 ≤ |nz f (|f| + d)|
  Lean 4 core plus lib/Poly, lib/IntRing and lang/RatFieldT; proofs by hand, no axioms.
-/
import lib.Poly
import lib.IntRing
import lang.RatFieldT
import lib.Semi

namespace KronNodes

open LibPoly (ev AllZ Dist roots_lt)
open LibInt (intR int_noZD)
open RatFieldT (isZI isZI_sound)

/-- x :: l if b = false. -/
def pickF (b : Bool) (x : Int) (l : List Int) : List Int :=
  match b with
  | true => l
  | false => x :: l

/-- x :: l if b = true. -/
def pickT (b : Bool) (x : Int) (l : List Int) : List Int :=
  match b with
  | true => x :: l
  | false => l

/-- the nodes among 0, …, M − 1 where f does not vanish. -/
def nz (f : List Int) : Nat → List Int
  | 0 => []
  | k + 1 => pickF (isZI (ev intR f (Int.ofNat k))) (Int.ofNat k) (nz f k)

/-- the roots of f among 0, …, M − 1. -/
def rts (f : List Int) : Nat → List Int
  | 0 => []
  | k + 1 => pickT (isZI (ev intR f (Int.ofNat k))) (Int.ofNat k) (rts f k)

theorem len_pick (b : Bool) (x : Int) (l l' : List Int) :
    (pickF b x l).length + (pickT b x l').length = l.length + l'.length + 1 :=
  match b with
  | true => (Nat.add_succ l.length l'.length)
  | false => (Nat.succ_add l.length l'.length)

theorem len_split (f : List Int) : ∀ M : Nat, (nz f M).length + (rts f M).length = M
  | 0 => rfl
  | k + 1 => (len_pick _ _ _ _).trans (congrArg Nat.succ (len_split f k))

/-- every listed node is below M. -/
def Below (M : Nat) (l : List Int) : Prop := ∀ y, y ∈ l → ∃ j, j < M ∧ y = Int.ofNat j

theorem below_pickT (k : Nat) (b : Bool) (l : List Int) (h : Below k l) : Below (k + 1) (pickT b (Int.ofNat k) l) :=
  match b with
  | true => fun y hy => by
    have hy' : List.Mem y (Int.ofNat k :: l) := hy
    cases hy' with
    | head => exact ⟨k, Nat.lt_succ_self k, rfl⟩
    | tail _ ht => match h y ht with
      | ⟨j, hj, e⟩ => exact ⟨j, Nat.lt_trans hj (Nat.lt_succ_self k), e⟩
  | false => fun y hy => match h y hy with
    | ⟨j, hj, e⟩ => ⟨j, Nat.lt_trans hj (Nat.lt_succ_self k), e⟩

theorem below_pickF (k : Nat) (b : Bool) (l : List Int) (h : Below k l) : Below (k + 1) (pickF b (Int.ofNat k) l) :=
  match b with
  | false => fun y hy => by
    have hy' : List.Mem y (Int.ofNat k :: l) := hy
    cases hy' with
    | head => exact ⟨k, Nat.lt_succ_self k, rfl⟩
    | tail _ ht => match h y ht with
      | ⟨j, hj, e⟩ => exact ⟨j, Nat.lt_trans hj (Nat.lt_succ_self k), e⟩
  | true => fun y hy => match h y hy with
    | ⟨j, hj, e⟩ => ⟨j, Nat.lt_trans hj (Nat.lt_succ_self k), e⟩

theorem rts_below (f : List Int) : ∀ M, Below M (rts f M)
  | 0 => fun _ hy => nomatch hy
  | k + 1 => below_pickT k _ _ (rts_below f k)

theorem nz_below (f : List Int) : ∀ M, Below M (nz f M)
  | 0 => fun _ hy => nomatch hy
  | k + 1 => below_pickF k _ _ (nz_below f k)

theorem new_ne (k : Nat) (l : List Int) (h : Below k l) : ∀ y, y ∈ l → y ≠ Int.ofNat k := fun y hy e =>
  match h y hy with
  | ⟨j, hj, ej⟩ => Nat.lt_irrefl k (by
      have e2 : Int.ofNat j = Int.ofNat k := ej.symm.trans e
      rw [Int.ofNat.inj e2] at hj
      exact hj)

theorem dist_pickT (k : Nat) (b : Bool) (l : List Int) (hb : Below k l) (hd : Dist l) : Dist (pickT b (Int.ofNat k) l) :=
  match b with
  | true => ⟨new_ne k l hb, hd⟩
  | false => hd

theorem dist_pickF (k : Nat) (b : Bool) (l : List Int) (hb : Below k l) (hd : Dist l) : Dist (pickF b (Int.ofNat k) l) :=
  match b with
  | false => ⟨new_ne k l hb, hd⟩
  | true => hd

theorem rts_dist (f : List Int) : ∀ M, Dist (rts f M)
  | 0 => True.intro
  | k + 1 => dist_pickT k _ _ (rts_below f k) (rts_dist f k)

theorem nz_dist (f : List Int) : ∀ M, Dist (nz f M)
  | 0 => True.intro
  | k + 1 => dist_pickF k _ _ (nz_below f k) (nz_dist f k)

theorem root_pickT (f : List Int) (k : Nat) (b : Bool) (hb : b = isZI (ev intR f (Int.ofNat k))) (l : List Int)
    (h : ∀ y, y ∈ l → ev intR f y = 0) : ∀ y, y ∈ pickT b (Int.ofNat k) l → ev intR f y = 0 :=
  match b, hb with
  | true, hb => fun y hy => by
    have hy' : List.Mem y (Int.ofNat k :: l) := hy
    cases hy' with
    | head => exact isZI_sound _ hb.symm
    | tail _ ht => exact h y ht
  | false, _ => h

theorem rts_root (f : List Int) : ∀ M y, y ∈ rts f M → ev intR f y = 0
  | 0, _, hy => nomatch hy
  | k + 1, y, hy => root_pickT f k _ rfl (rts f k) (rts_root f k) y hy

theorem val_pickF (f : List Int) (k : Nat) (b : Bool) (hb : b = isZI (ev intR f (Int.ofNat k))) (l : List Int)
    (h : ∀ y, y ∈ l → isZI (ev intR f y) = false) : ∀ y, y ∈ pickF b (Int.ofNat k) l → isZI (ev intR f y) = false :=
  match b, hb with
  | false, hb => fun y hy => by
    have hy' : List.Mem y (Int.ofNat k :: l) := hy
    cases hy' with
    | head => exact hb.symm
    | tail _ ht => exact h y ht
  | true, _ => h

/-- f does not vanish at the listed nodes. -/
theorem nz_val (f : List Int) : ∀ M y, y ∈ nz f M → isZI (ev intR f y) = false
  | 0, _, hy => nomatch hy
  | k + 1, y, hy => val_pickF f k _ rfl (nz f k) (nz_val f k) y hy

theorem cancel_r : ∀ m n k : Nat, n + m = k + m → n = k
  | 0, _, _, h => h
  | m + 1, n, k, h => cancel_r m n k (Nat.succ.inj h)

theorem arith (N R L d e : Nat) (hs : N + R = L + d) (he : R + 1 + e = L) : d + 1 ≤ N := by
  have h2 : N + R = (d + 1 + e) + R := by
    rw [hs, ← he]; lib_nat
  rw [cancel_r R N (d + 1 + e) h2]
  exact Nat.le_add_right (d + 1) e

/-- **enough nodes**: if f is not the zero list, at least d + 1 of 0, …, |f| + d − 1 are not roots. -/
theorem many_nodes (f : List Int) (hf : ¬ AllZ intR f) (d : Nat) : d + 1 ≤ (nz f (f.length + d)).length :=
  match Nat.le.dest (roots_lt intR int_noZD f _ hf (rts_dist f (f.length + d)) (rts_root f (f.length + d))) with
  | ⟨e, he⟩ => arith _ _ _ d e (len_split f (f.length + d)) he

end KronNodes

#print axioms KronNodes.len_pick
#print axioms KronNodes.len_split
#print axioms KronNodes.rts_below
#print axioms KronNodes.nz_below
#print axioms KronNodes.new_ne
#print axioms KronNodes.rts_dist
#print axioms KronNodes.nz_dist
#print axioms KronNodes.rts_root
#print axioms KronNodes.nz_val
#print axioms KronNodes.cancel_r
#print axioms KronNodes.arith
#print axioms KronNodes.many_nodes

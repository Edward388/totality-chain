/-
  lib/GoodShift.lean — T46 shared library: a nonzero polynomial does not vanish at one of |p| distinct candidates,
  found by search (agent1 Trager Tr17: a good shift c with nonzero discriminant / unit constant term exists among
  c = 0, 1, …, d).
    search             (∃ x ∈ l, p(x) ≠ 0) ∨ (∀ x ∈ l, p(x) = 0), for a decidable zero test
    good_pick          no zero divisors, Dist l, |p| ≤ |l|, p not all zero ⇒ ∃ x ∈ l, p(x) ≠ 0
    natList, mem_natList, dist_natList    the candidates castN 0, …, castN (n − 1) (distinct in characteristic 0)
    good_nat           ∃ k < |p|, p(castN k) ≠ 0
    good_int           over Int: ∃ k < |p|, p(k) ≠ 0
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.Poly
import lib.IntRing

namespace LibGoodShift
open DetChain LibRing LibPoly

variable {R : Type} (K : CRing R)

theorem search (dec : ∀ a : R, a = K.zero ∨ ¬ a = K.zero) (p : List R) : ∀ l : List R,
    (Exists fun x => x ∈ l ∧ ¬ ev K p x = K.zero) ∨ (∀ x, x ∈ l → ev K p x = K.zero)
  | [] => Or.inr (fun _ h => nomatch h)
  | a :: l => match dec (ev K p a), search dec p l with
    | Or.inr h, _ => Or.inl ⟨a, List.Mem.head l, h⟩
    | Or.inl _, Or.inl ⟨x, hx, hne⟩ => Or.inl ⟨x, List.Mem.tail a hx, hne⟩
    | Or.inl h0, Or.inr hall => Or.inr (fun x hx => match hx with
      | List.Mem.head _ => h0
      | List.Mem.tail _ hx' => hall x hx')

/-- **A nonzero polynomial is nonzero at one of |p| distinct points.** -/
theorem good_pick (hK : NoZD K) (dec : ∀ a : R, a = K.zero ∨ ¬ a = K.zero) (l p : List R) (hd : Dist l)
    (hl : p.length ≤ l.length) (hp : ¬ AllZ K p) : Exists fun x => x ∈ l ∧ ¬ ev K p x = K.zero :=
  match search K dec p l with
  | Or.inl h => h
  | Or.inr hall => absurd (allZ_of_roots K hK l p hd hl hall) hp

def natList : Nat → List R
  | 0 => []
  | n + 1 => castN K n :: natList n

theorem len_natList : ∀ n, (natList K n).length = n
  | 0 => rfl
  | n + 1 => by show (natList K n).length + 1 = n + 1; rw [len_natList n]

theorem mem_cons {α : Type} {a x : α} {l : List α} (h : x ∈ a :: l) : x = a ∨ x ∈ l :=
  match h with
  | List.Mem.head _ => Or.inl rfl
  | List.Mem.tail _ h' => Or.inr h'

theorem mem_natList : ∀ (n : Nat) (x : R), x ∈ natList K n → Exists fun k => k < n ∧ x = castN K k
  | 0, _, h => nomatch h
  | n + 1, x, h => match mem_cons (h : x ∈ castN K n :: natList K n) with
    | Or.inl e => ⟨n, Nat.lt_succ_self n, e⟩
    | Or.inr h' => match mem_natList n x h' with
      | ⟨k, hk, e⟩ => ⟨k, Nat.lt_succ_of_lt hk, e⟩

theorem dist_natList (hinj : ∀ i j, castN K i = castN K j → i = j) : ∀ n, Dist (natList K n)
  | 0 => trivial
  | n + 1 => ⟨fun b hb e => match mem_natList K n b hb with
      | ⟨k, hk, eb⟩ => absurd (hinj k n (eb.symm.trans e)) (Nat.ne_of_lt hk),
    dist_natList hinj n⟩

/-- **A good integer shift among 0, 1, …, |p| − 1** (characteristic 0). -/
theorem good_nat (hK : NoZD K) (dec : ∀ a : R, a = K.zero ∨ ¬ a = K.zero) (hinj : ∀ i j, castN K i = castN K j → i = j)
    (p : List R) (hp : ¬ AllZ K p) : Exists fun k => k < p.length ∧ ¬ ev K p (castN K k) = K.zero :=
  match good_pick K hK dec (natList K p.length) p (dist_natList K hinj p.length)
      (Nat.le_of_eq (len_natList K p.length).symm) hp with
  | ⟨x, hx, hne⟩ => match mem_natList K p.length x hx with
    | ⟨k, hk, e⟩ => ⟨k, hk, e ▸ hne⟩

theorem castN_int : ∀ k : Nat, castN LibInt.intR k = Int.ofNat k
  | 0 => rfl
  | k + 1 => by
    show Int.add 1 (castN LibInt.intR k) = Int.ofNat (k + 1)
    rw [castN_int k]
    show Int.ofNat (1 + k) = Int.ofNat (k + 1)
    rw [Nat.add_comm]

theorem int_dec (a : Int) : a = LibInt.intR.zero ∨ ¬ a = LibInt.intR.zero :=
  match (inferInstance : Decidable (a = 0)) with
  | isTrue h => Or.inl h
  | isFalse h => Or.inr h

/-- **Over Int: a nonzero polynomial is nonzero at some k < |p|.** -/
theorem good_int (p : List Int) (hp : ¬ AllZ LibInt.intR p) :
    Exists fun k : Nat => k < p.length ∧ ¬ ev LibInt.intR p (Int.ofNat k) = 0 :=
  match good_nat LibInt.intR LibInt.int_noZD int_dec
      (fun i j e => Int.ofNat.inj ((castN_int i).symm.trans (e.trans (castN_int j)))) p hp with
  | ⟨k, hk, hne⟩ => ⟨k, hk, by rw [← castN_int]; exact hne⟩

end LibGoodShift

#print axioms LibGoodShift.search
#print axioms LibGoodShift.good_pick
#print axioms LibGoodShift.len_natList
#print axioms LibGoodShift.mem_cons
#print axioms LibGoodShift.mem_natList
#print axioms LibGoodShift.dist_natList
#print axioms LibGoodShift.good_nat
#print axioms LibGoodShift.castN_int
#print axioms LibGoodShift.int_dec
#print axioms LibGoodShift.good_int

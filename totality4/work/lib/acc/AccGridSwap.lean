/-
  lib/acc/AccGridSwap.lean — T46 shared library, P vs NP cell 4 (A3-EW), PCP soundness algebra (P3 (A), core):
  the two finite facts behind self-correction. (1) Grid swap: with weights w1, w2 on the nodes and grid values
  z i j, if every row value A i is the w2-combination of its row and every column value B j is the w1-combination of
  its column, then the w1-combination of the A i equals the w2-combination of the B j (grid_swap, from swapping the
  two finite sums, lsum_swap). The interpolation corrV is such a combination (corrV_lsum). (2) Plurality from
  collisions: if V takes equal values on c ordered pairs from hs, then some element a of hs has
  c ≤ |hs| · #{b : V a = V b} (plural_of_coll, via an argmax, argmax_ex).
    lsum, lsum_congr, lsum_add, lsum_mul, lsum_zero, lsum_swap, grid_swap, corrV_lsum, argmax_ex, sumN_le_max, coll,
    coll_eq, plural_of_coll
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccIdTest

namespace LibAccGridSwap
open DetChain LibRing LibPoly LibKumTower LibAccMultiLine LibAccMPLin LibAccAxisPoly LibAccMajVote LibAccMarkov LibAccIdTest

section
variable {R : Type} (K : CRing R)

def lsum (l : List R) (g : R → R) : R := match l with
  | [] => K.zero
  | i :: l => K.add (g i) (lsum l g)

theorem lsum_congr (g g' : R → R) : ∀ l : List R, (∀ i, i ∈ l → g i = g' i) → lsum K l g = lsum K l g'
  | [], _ => rfl
  | i :: l, h => by
    show K.add (g i) (lsum K l g) = K.add (g' i) (lsum K l g')
    rw [h i (List.Mem.head _), lsum_congr g g' l (fun j hj => h j (List.Mem.tail _ hj))]

theorem lsum_add (g g' : R → R) : ∀ l : List R, lsum K l (fun i => K.add (g i) (g' i)) = K.add (lsum K l g) (lsum K l g')
  | [] => by show K.zero = K.add K.zero K.zero; lib_ring
  | i :: l => by
    show K.add (K.add (g i) (g' i)) (lsum K l (fun i => K.add (g i) (g' i))) =
      K.add (K.add (g i) (lsum K l g)) (K.add (g' i) (lsum K l g'))
    rw [lsum_add g g' l]
    generalize g i = a; generalize g' i = b; generalize lsum K l g = c; generalize lsum K l g' = d
    lib_ring

theorem lsum_mul (c : R) (g : R → R) : ∀ l : List R, lsum K l (fun i => K.mul c (g i)) = K.mul c (lsum K l g)
  | [] => by show K.zero = K.mul c K.zero; lib_ring
  | i :: l => by
    show K.add (K.mul c (g i)) (lsum K l (fun i => K.mul c (g i))) = K.mul c (K.add (g i) (lsum K l g))
    rw [lsum_mul c g l]
    generalize g i = a; generalize lsum K l g = b
    lib_ring

theorem lsum_zero : ∀ l : List R, lsum K l (fun _ => K.zero) = K.zero
  | [] => rfl
  | _ :: l => by
    show K.add K.zero (lsum K l (fun _ => K.zero)) = K.zero
    rw [lsum_zero l]; lib_ring

/-- **Swapping two finite sums.** -/
theorem lsum_swap (z : R → R → R) (l2 : List R) : ∀ l1 : List R,
    lsum K l1 (fun i => lsum K l2 (fun j => z i j)) = lsum K l2 (fun j => lsum K l1 (fun i => z i j))
  | [] => (lsum_zero K l2).symm
  | i :: l1 => by
    show K.add (lsum K l2 (fun j => z i j)) (lsum K l1 (fun i => lsum K l2 (fun j => z i j))) =
      lsum K l2 (fun j => K.add (z i j) (lsum K l1 (fun i => z i j)))
    rw [lsum_swap z l2 l1, lsum_add]

/-- **Grid swap.** -/
theorem grid_swap (ts : List R) (w1 w2 A B : R → R) (z : R → R → R)
    (hA : ∀ i, i ∈ ts → A i = lsum K ts (fun j => K.mul (w2 j) (z i j)))
    (hB : ∀ j, j ∈ ts → B j = lsum K ts (fun i => K.mul (w1 i) (z i j))) :
    lsum K ts (fun i => K.mul (w1 i) (A i)) = lsum K ts (fun j => K.mul (w2 j) (B j)) := by
  rw [lsum_congr K _ (fun i => lsum K ts (fun j => K.mul (w1 i) (K.mul (w2 j) (z i j)))) ts
    (fun i hi => by rw [hA i hi, lsum_mul]),
    lsum_congr K (fun j => K.mul (w2 j) (B j)) (fun j => lsum K ts (fun i => K.mul (w2 j) (K.mul (w1 i) (z i j)))) ts
    (fun j hj => by rw [hB j hj, lsum_mul]), lsum_swap]
  exact lsum_congr K _ _ ts (fun j _ => lsum_congr K _ _ ts (fun i _ => by
    generalize w1 i = a; generalize w2 j = b; generalize z i j = c; lib_ring))

end

theorem corrV_lsum {R : Type} (F : FFData R) (ts : List R) (v : R → R) (t0 : R) : ∀ l : List R,
    corrV F ts v t0 l = lsum F.K l (fun ti => F.K.mul (ev F.K (lagB F ts ti) t0) (v ti))
  | [] => rfl
  | ti :: l => by
    show F.K.add _ (corrV F ts v t0 l) = F.K.add _ _
    rw [corrV_lsum F ts v t0 l]

section
variable {X : Type}

theorem argmax_ex (f : X → Nat) : ∀ (a : X) (l : List X), ∃ b, (b = a ∨ b ∈ l) ∧ f a ≤ f b ∧ ∀ c, c ∈ l → f c ≤ f b
  | a, [] => ⟨a, Or.inl rfl, Nat.le_refl _, fun _ h => nomatch h⟩
  | a, x :: l => match argmax_ex f x l with
    | ⟨b, hb, hxb, hall⟩ =>
      match Nat.lt_or_ge (f b) (f a) with
      | Or.inl hlt => ⟨a, Or.inl rfl, Nat.le_refl _, fun c hc => by
          cases hc with
          | head => exact Nat.le_trans hxb (Nat.le_of_lt hlt)
          | tail _ h2 => exact Nat.le_trans (hall c h2) (Nat.le_of_lt hlt)⟩
      | Or.inr hge => ⟨b, Or.inr (match hb with
          | Or.inl e => by rw [e]; exact List.Mem.head _
          | Or.inr h => List.Mem.tail _ h), hge, fun c hc => by
          cases hc with
          | head => exact hxb
          | tail _ h2 => exact hall c h2⟩

theorem sumN_le_max (f : X → Nat) (M : Nat) : ∀ l : List X, (∀ c, c ∈ l → f c ≤ M) → sumN f l ≤ l.length * M
  | [], _ => Nat.zero_le _
  | x :: l, h => by
    show f x + sumN f l ≤ (l.length + 1) * M
    have h1 := Nat.add_le_add (h x (List.Mem.head _)) (sumN_le_max f M l (fun c hc => h c (List.Mem.tail _ hc)))
    refine Nat.le_trans h1 (Nat.le_of_eq ?_)
    generalize l.length = n; lib_nat

end

section
variable {X R : Type} [DecidableEq R]

/-- Ordered pairs from hs on which V agrees. -/
def coll (V : X → R) (hs : List X) : Nat := cntB (fun p : X × X => decide (V p.1 = V p.2)) (pairsL hs hs)

theorem coll_eq (V : X → R) (hs : List X) :
    coll V hs = sumN (fun a => cntB (fun b => decide (V a = V b)) hs) hs :=
  cnt_pairs (fun p : X × X => decide (V p.1 = V p.2)) hs hs

/-- **Plurality from collisions.** -/
theorem plural_of_coll (V : X → R) (a0 : X) (hs : List X) (h0 : a0 ∈ hs) :
    ∃ a, a ∈ hs ∧ coll V hs ≤ hs.length * cntB (fun b => decide (V a = V b)) hs := by
  match hs, h0 with
  | x :: l, _ =>
    match argmax_ex (fun a => cntB (fun b => decide (V a = V b)) (x :: l)) x l with
    | ⟨b, hb, hxb, hall⟩ =>
      refine ⟨b, match hb with
        | Or.inl e => by rw [e]; exact List.Mem.head _
        | Or.inr h => List.Mem.tail _ h, ?_⟩
      rw [coll_eq]
      exact sumN_le_max _ _ (x :: l) (fun c hc => by
        cases hc with
        | head => exact hxb
        | tail _ h2 => exact hall c h2)

end

end LibAccGridSwap

#print axioms LibAccGridSwap.lsum_congr
#print axioms LibAccGridSwap.lsum_add
#print axioms LibAccGridSwap.lsum_mul
#print axioms LibAccGridSwap.lsum_zero
#print axioms LibAccGridSwap.lsum_swap
#print axioms LibAccGridSwap.grid_swap
#print axioms LibAccGridSwap.corrV_lsum
#print axioms LibAccGridSwap.argmax_ex
#print axioms LibAccGridSwap.sumN_le_max
#print axioms LibAccGridSwap.coll_eq
#print axioms LibAccGridSwap.plural_of_coll

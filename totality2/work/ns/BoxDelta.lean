/-
  ns/BoxDelta.lean — T37 goal NS-CN1c-8c1 (iv-c) (energy orthogonality, the delta property of the box): the mode
  list box R of ns/GalerkinQ has the delta property TriZero.HD: for every x and g,
    sum over r in box R of [r = x] g(r) = [inBox R x] g(x),
  so ns/TriZero.tri_sum_zero applies to the Galerkin truncation itself.
  The grid behind box R is a product of three copies of rangeI R = (-R, ..., R); a sum over rangeI R of a function
  supported at one point y with |y| <= R is its value at y (one index of List.range hits y + R).
    lsumG, lsumG_append, lsumG_map, lsumG_lbind, lsumG_filter    generic right folds
    S, loop_sum, range_sum, S_zero, S_supp                       sums over List.range
    m_ex, range_supp                                             the one-point sum over rangeI R
    box_hd                                                       the statement
  Lean 4 core plus ns/TriZero, hodge/NegKernel. Proofs by hand.
-/
import ns.TriZero
import hodge.NegKernel

namespace BoxDelta
open LibRat LibRing LibInt GalerkinQ FlatV TriZero

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

/-- Generic right fold. -/
def lsumG {α : Type} (f : α → Q) : List α → Q
  | [] => ratR.zero
  | a :: l => A (f a) (lsumG f l)

theorem lsumK_eq (f : K3 → Q) : ∀ l : List K3, lsumK f l = lsumG f l
  | [] => rfl
  | k :: l => by
    show A (f k) (lsumK f l) = A (f k) (lsumG f l)
    rw [lsumK_eq f l]

theorem lsumG_congr {α : Type} (f g : α → Q) (h : ∀ a, f a = g a) : ∀ l : List α, lsumG f l = lsumG g l
  | [] => rfl
  | a :: l => by
    show A (f a) (lsumG f l) = A (g a) (lsumG g l)
    rw [h a, lsumG_congr f g h l]

theorem lsumG_zero {α : Type} (f : α → Q) (h : ∀ a, f a = ratR.zero) : ∀ l : List α, lsumG f l = ratR.zero
  | [] => rfl
  | a :: l => by
    show A (f a) (lsumG f l) = ratR.zero
    rw [h a, lsumG_zero f h l]
    lib_ring

theorem lsumG_append {α : Type} (f : α → Q) : ∀ l1 l2 : List α, lsumG f (l1 ++ l2) = A (lsumG f l1) (lsumG f l2)
  | [], l2 => by
    show lsumG f l2 = A ratR.zero (lsumG f l2)
    lib_ring
  | a :: l1, l2 => by
    show A (f a) (lsumG f (l1 ++ l2)) = A (A (f a) (lsumG f l1)) (lsumG f l2)
    rw [lsumG_append f l1 l2]
    lib_ring

theorem lsumG_map {α β : Type} (f : β → Q) (g : α → β) : ∀ l : List α, lsumG f (l.map g) = lsumG (fun a => f (g a)) l
  | [] => rfl
  | a :: l => by
    show A (f (g a)) (lsumG f (l.map g)) = A (f (g a)) (lsumG (fun a => f (g a)) l)
    rw [lsumG_map f g l]

theorem lsumG_lbind {α β : Type} (f : β → Q) (h : α → List β) :
    ∀ l : List α, lsumG f (lbind l h) = lsumG (fun a => lsumG f (h a)) l
  | [] => rfl
  | a :: l => by
    show lsumG f (h a ++ lbind l h) = A (lsumG f (h a)) (lsumG (fun a => lsumG f (h a)) l)
    rw [lsumG_append, lsumG_lbind f h l]

theorem lsumG_filter {α : Type} (f : α → Q) (p : α → Bool) :
    ∀ l : List α, lsumG f (l.filter p) = lsumG (fun a => if p a = true then f a else ratR.zero) l
  | [] => rfl
  | a :: l => by
    show lsumG f (match p a with | true => a :: l.filter p | false => l.filter p)
      = A (if p a = true then f a else ratR.zero) (lsumG (fun a => if p a = true then f a else ratR.zero) l)
    cases p a with
    | true =>
      show A (f a) (lsumG f (l.filter p)) = A (f a) (lsumG (fun a => if p a = true then f a else ratR.zero) l)
      rw [lsumG_filter f p l]
    | false =>
      show lsumG f (l.filter p) = A ratR.zero (lsumG (fun a => if p a = true then f a else ratR.zero) l)
      rw [lsumG_filter f p l]
      lib_ring

/-- The sum of H over 0, ..., n - 1. -/
def S (H : Nat → Q) : Nat → Q
  | 0 => ratR.zero
  | n + 1 => A (S H n) (H n)

theorem loop_sum (H : Nat → Q) : ∀ (n : Nat) (acc : List Nat),
    lsumG H (List.range.loop n acc) = A (S H n) (lsumG H acc)
  | 0, acc => by
    show lsumG H acc = A ratR.zero (lsumG H acc)
    lib_ring
  | n + 1, acc => by
    show lsumG H (List.range.loop n (n :: acc)) = A (A (S H n) (H n)) (lsumG H acc)
    rw [loop_sum H n (n :: acc)]
    show A (S H n) (A (H n) (lsumG H acc)) = A (A (S H n) (H n)) (lsumG H acc)
    lib_ring

theorem range_sum (H : Nat → Q) (n : Nat) : lsumG H (List.range n) = S H n := by
  show lsumG H (List.range.loop n []) = S H n
  rw [loop_sum]
  show A (S H n) ratR.zero = S H n
  lib_ring

theorem S_zero (H : Nat → Q) : ∀ n : Nat, (∀ i, i < n → H i = ratR.zero) → S H n = ratR.zero
  | 0, _ => rfl
  | n + 1, h => by
    show A (S H n) (H n) = ratR.zero
    rw [S_zero H n (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]
    lib_ring

theorem S_supp (H : Nat → Q) (m : Nat) (hz : ∀ i, i ≠ m → H i = ratR.zero) :
    ∀ n : Nat, m < n → S H n = H m
  | 0, h => absurd h (Nat.not_lt_zero m)
  | n + 1, h => by
    show A (S H n) (H n) = H m
    cases Nat.lt_or_ge m n with
    | inl hl =>
      rw [S_supp H m hz n hl, hz n (Nat.ne_of_gt hl)]
      lib_ring
    | inr hg =>
      have e : m = n := Nat.le_antisymm (Nat.le_of_lt_succ h) hg
      rw [e] at hz
      rw [S_zero H n (fun i hi => hz i (Nat.ne_of_lt hi)), e]
      lib_ring

theorem le_two (R : Nat) : R ≤ 2 * R := by
  induction R with
  | zero => exact Nat.le_refl 0
  | succ R ih =>
    show R + 1 ≤ 2 * R + 1 + 1
    exact Nat.succ_le_succ (Nat.le_succ_of_le ih)

/-- The index of y in rangeI R. -/
theorem two_mul' : ∀ R : Nat, 2 * R = R + R
  | 0 => rfl
  | R + 1 => by
    show 2 * R + 2 = R + 1 + (R + 1)
    rw [two_mul' R]
    lib_nat

/-- The index of y in rangeI R. -/
theorem m_ex (R : Nat) (y : Int) (h : y.natAbs ≤ R) : ∃ m, m < 2 * R + 1 ∧ Int.ofNat m - Int.ofNat R = y := by
  cases y with
  | ofNat k =>
    have hk : k ≤ R := h
    refine ⟨k + R, ?_, ?_⟩
    · have e1 : k + R ≤ R + R := Nat.add_le_add_right hk R
      rw [two_mul' R]
      exact Nat.lt_succ_of_le e1
    · show Int.ofNat k + Int.ofNat R - Int.ofNat R = Int.ofNat k
      lib_int
  | negSucc k =>
    have hk : k + 1 ≤ R := h
    obtain ⟨j, hj⟩ := NegKernel.le_ex hk
    refine ⟨j, ?_, ?_⟩
    · have e1 : j ≤ R := by
        rw [hj]
        exact Nat.le_add_left j (k + 1)
      exact Nat.lt_succ_of_le (Nat.le_trans e1 (le_two R))
    · rw [hj]
      show Int.ofNat j - (Int.ofNat k + 1 + Int.ofNat j) = Int.negSucc k
      have e : Int.negSucc k = -(Int.ofNat k + 1) := rfl
      rw [e]
      lib_int

theorem sub_inj (i m R : Nat) (h : Int.ofNat i - Int.ofNat R = Int.ofNat m - Int.ofNat R) : i = m := by
  have e : Int.ofNat i = Int.ofNat m := by
    have e1 : Int.ofNat i = (Int.ofNat i - Int.ofNat R) + Int.ofNat R := by lib_int
    have e2 : Int.ofNat m = (Int.ofNat m - Int.ofNat R) + Int.ofNat R := by lib_int
    rw [e1, e2, h]
  exact Int.ofNat.inj e

/-- **A sum over rangeI R of a function supported at y, |y| <= R.** -/
theorem range_supp (R : Nat) (y : Int) (hy : y.natAbs ≤ R) (F : Int → Q) (hF : ∀ a, a ≠ y → F a = ratR.zero) :
    lsumG F (rangeI R) = F y := by
  obtain ⟨m, hm, hmy⟩ := m_ex R y hy
  unfold rangeI
  rw [lsumG_map, range_sum]
  rw [S_supp (fun i => F (Int.ofNat i - Int.ofNat R)) m _ (2 * R + 1) hm]
  · show F (Int.ofNat m - Int.ofNat R) = F y
    rw [hmy]
  · intro i hi
    apply hF
    intro h
    exact hi (sub_inj i m R (h.trans hmy.symm))

/-- The grid behind box R. -/
def grid (R : Nat) : List K3 :=
  lbind (rangeI R) (fun a => lbind (rangeI R) (fun b => (rangeI R).map (fun c => (a, b, c))))

theorem and_t {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  cases a with
  | true =>
    cases b with
    | true => exact ⟨rfl, rfl⟩
    | false => exact Bool.noConfusion h
  | false => exact Bool.noConfusion h

theorem dec_t {p : Prop} [d : Decidable p] (h : decide p = true) : p := by
  cases d with
  | isTrue hp => exact hp
  | isFalse _ => exact Bool.noConfusion h

theorem box_abs (R : Nat) (x : K3) (h : inBox R x = true) :
    x.1.natAbs ≤ R ∧ x.2.1.natAbs ≤ R ∧ x.2.2.natAbs ≤ R := by
  have h1 := and_t h
  have h2 := and_t h1.1
  have h3 := and_t h2.1
  exact ⟨dec_t h3.1, dec_t h3.2, dec_t h2.2⟩

theorem dl_self (x : K3) (v : Q) : dl x x v = v := FlatU.ite_t _ _ rfl

theorem dl_ne (r x : K3) (v : Q) (h : ¬ r = x) : dl r x v = ratR.zero := FlatU.ite_f _ _ h

/-- **The grid sum of a delta at a point of the box.** -/
theorem grid_delta (R : Nat) (x : K3) (hx : x.1.natAbs ≤ R ∧ x.2.1.natAbs ≤ R ∧ x.2.2.natAbs ≤ R) (v : Q) :
    lsumG (fun r => dl r x v) (grid R) = v := by
  unfold grid
  rw [lsumG_lbind]
  rw [range_supp R x.1 hx.1 _ ?_]
  · rw [lsumG_lbind]
    rw [range_supp R x.2.1 hx.2.1 _ ?_]
    · rw [lsumG_map]
      rw [range_supp R x.2.2 hx.2.2 _ ?_]
      · exact dl_self x v
      · intro c hc
        apply dl_ne
        intro h
        exact hc (congrArg (fun r : K3 => r.2.2) h)
    · intro b hb
      show lsumG (fun r => dl r x v) ((rangeI R).map (fun c => (x.1, b, c))) = ratR.zero
      rw [lsumG_map]
      apply lsumG_zero
      intro c
      apply dl_ne
      intro h
      exact hb (congrArg (fun r : K3 => r.2.1) h)
  · intro a ha
    show lsumG (fun r => dl r x v) (lbind (rangeI R) (fun b => (rangeI R).map (fun c => (a, b, c)))) = ratR.zero
    rw [lsumG_lbind]
    apply lsumG_zero
    intro b
    show lsumG (fun r => dl r x v) ((rangeI R).map (fun c => (a, b, c))) = ratR.zero
    rw [lsumG_map]
    apply lsumG_zero
    intro c
    apply dl_ne
    intro h
    exact ha (congrArg (fun r : K3 => r.1) h)

theorem pt (R : Nat) (x : K3) (g : K3 → Q) (r : K3) :
    (if inBox R r = true then dl r x (g r) else ratR.zero) = dl r x (if inBox R x = true then g x else ratR.zero) := by
  cases (inferInstance : Decidable (r = x)) with
  | isTrue e =>
    rw [e, dl_self, dl_self]
  | isFalse e =>
    rw [dl_ne r x _ e, dl_ne r x _ e]
    cases inBox R r with
    | true => rfl
    | false => rfl

/-- **The box has the delta property.** -/
theorem box_hd (R : Nat) : HD R (box R) := by
  intro x g
  rw [lsumK_eq]
  unfold box
  rw [lsumG_filter]
  rw [lsumG_congr _ (fun r => dl r x (if inBox R x = true then g x else ratR.zero)) (pt R x g)]
  cases hb : inBox R x with
  | true =>
    exact grid_delta R x (box_abs R x hb) _
  | false =>
    show lsumG (fun r => dl r x (if false = true then g x else ratR.zero)) (grid R) = ratR.zero
    apply lsumG_zero
    intro r
    unfold dl
    cases (inferInstance : Decidable (r = x)) with
    | isTrue e => exact (FlatU.ite_t _ _ e).trans rfl
    | isFalse e => exact FlatU.ite_f _ _ e

end BoxDelta

#print axioms BoxDelta.lsumG
#print axioms BoxDelta.lsumK_eq
#print axioms BoxDelta.lsumG_congr
#print axioms BoxDelta.lsumG_zero
#print axioms BoxDelta.lsumG_append
#print axioms BoxDelta.lsumG_map
#print axioms BoxDelta.lsumG_lbind
#print axioms BoxDelta.lsumG_filter
#print axioms BoxDelta.S
#print axioms BoxDelta.loop_sum
#print axioms BoxDelta.range_sum
#print axioms BoxDelta.S_zero
#print axioms BoxDelta.S_supp
#print axioms BoxDelta.le_two
#print axioms BoxDelta.two_mul'
#print axioms BoxDelta.m_ex
#print axioms BoxDelta.sub_inj
#print axioms BoxDelta.range_supp
#print axioms BoxDelta.grid
#print axioms BoxDelta.and_t
#print axioms BoxDelta.dec_t
#print axioms BoxDelta.box_abs
#print axioms BoxDelta.dl_self
#print axioms BoxDelta.dl_ne
#print axioms BoxDelta.grid_delta
#print axioms BoxDelta.pt
#print axioms BoxDelta.box_hd

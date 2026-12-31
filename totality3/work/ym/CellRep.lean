/-
  ym/CellRep — T45, CL1-b3 (Band0, region of BandP, step 47m-15de): **the cells are chosen among the configurations themselves**.
  A configuration y with p y = true has a number key y < K.  For every number which occurs one configuration with this number is the centre of a cell, with the data of a relation R.
    find      a finite search
    pick      **a list of at most K centres, so that every y with p y = true has the number of a centre**
    loss      **the loss of ym/FunAve with these cells**: the hypotheses are now on one centre a and the configurations with the number of a only, and K stands for the number of cells
  The hypotheses for the lattice are not shown here; BandP, Band0 and T45 stay open.
  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.FunAve

namespace CellRep

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec (to_sub of_cert nn_add)
open YMChain (Pos)
open GaussSum (sm sm_nn)
open SU2Char (cN)
open CubeMono (I)
open GridAve (Sg)
open FunAve (cw)

/-! ## a finite search -/

/-- p holds and the number is n -/
def pk (p : Bool) (k n : Nat) : Bool := match Nat.decEq k n with
  | isTrue _ => p
  | isFalse _ => false
theorem pk_t (p : Bool) (k n : Nat) (h : pk p k n = true) : p = true ∧ k = n := by
  unfold pk at h
  cases q : Nat.decEq k n with
  | isTrue e =>
    rw [q] at h
    exact ⟨h, e⟩
  | isFalse e =>
    rw [q] at h
    exact Bool.noConfusion h
theorem pk_i (p : Bool) (k n : Nat) (hp : p = true) (e : k = n) : pk p k n = true := by
  unfold pk
  cases Nat.decEq k n with
  | isTrue _ => exact hp
  | isFalse h => exact absurd e h

theorem find {Y : Type} (q : Y → Bool) : ∀ l : List Y, (∃ y, y ∈ l ∧ q y = true) ∨ ∀ y, y ∈ l → q y = false
  | [] => Or.inr (fun _ h => nomatch h)
  | a :: l => by
    cases e : q a with
    | true => exact Or.inl ⟨a, List.Mem.head _, e⟩
    | false =>
      cases find q l with
      | inl h =>
        obtain ⟨y, hy, k⟩ := h
        exact Or.inl ⟨y, List.Mem.tail _ hy, k⟩
      | inr h =>
        refine Or.inr (fun y hy => ?_)
        cases hy with
        | head => exact e
        | tail _ m => exact h y m

section
variable {Y B : Type} (l : List Y) (p : Y → Bool) (key : Y → Nat) (R : Y → B → Prop)

/-- a centre with its data -/
def Ce : Type := { c : Y × B // c.1 ∈ l ∧ p c.1 = true ∧ R c.1 c.2 }

theorem pick_n (H : ∀ y, y ∈ l → p y = true → ∃ b, R y b) : ∀ n, ∃ C : List (Ce l p R), C.length ≤ n ∧ ∀ y, y ∈ l → p y = true → key y < n → ∃ c, c ∈ C ∧ key c.1.1 = key y
  | 0 => ⟨[], Nat.le_refl 0, fun _ _ _ h => absurd h (Nat.not_lt_zero _)⟩
  | n + 1 => by
    obtain ⟨C, hC, h⟩ := pick_n H n
    cases find (fun y => pk (p y) (key y) n) l with
    | inl e =>
      obtain ⟨a, ha, q⟩ := e
      obtain ⟨pa, ka⟩ := pk_t _ _ _ q
      obtain ⟨b, hb⟩ := H a ha pa
      refine ⟨⟨(a, b), ha, pa, hb⟩ :: C, Nat.succ_le_succ hC, fun y hy py ky => ?_⟩
      cases Nat.lt_or_ge (key y) n with
      | inl k =>
        obtain ⟨c, hc, e⟩ := h y hy py k
        exact ⟨c, List.Mem.tail _ hc, e⟩
      | inr k => exact ⟨_, List.Mem.head _, ka.trans (Nat.le_antisymm k (Nat.le_of_lt_succ ky))⟩
    | inr e =>
      refine ⟨C, Nat.le_succ_of_le hC, fun y hy py ky => ?_⟩
      cases Nat.lt_or_ge (key y) n with
      | inl k => exact h y hy py k
      | inr k =>
        have a : pk (p y) (key y) n = false := e y hy
        rw [pk_i _ _ _ py (Nat.le_antisymm (Nat.le_of_lt_succ ky) k)] at a
        exact Bool.noConfusion a

/-- **the centres** -/
theorem pick (K : Nat) (hk : ∀ y, key y < K) (H : ∀ y, y ∈ l → p y = true → ∃ b, R y b) :
    ∃ C : List (Ce l p R), C.length ≤ K ∧ ∀ y, y ∈ l → p y = true → ∃ c, c ∈ C ∧ key c.1.1 = key y := by
  obtain ⟨C, hC, h⟩ := pick_n l p key R H K
  exact ⟨C, hC, fun y hy py => h y hy py (hk y)⟩
end

/-! ## one term of a sum -/

theorem sm_1 {A : Type} (F : A → Q) (F0 : ∀ a, ratO.le ratR.zero (F a)) : ∀ (C : List A) (a : A), a ∈ C → ratO.le (F a) (sm ratR F C)
  | b :: C, a, h => by
    have k : a = b ∨ a ∈ C := by
      cases h with
      | head => exact Or.inl rfl
      | tail _ m => exact Or.inr m
    cases k with
    | inl e =>
      rw [e]
      refine of_cert ratR ratO _ _ _ (sm_nn ratR ratO F C (fun a _ => F0 a)) ?_
      show ratR.add (ratR.add (F b) (sm ratR F C)) (ratR.neg (F b)) = sm ratR F C
      generalize sm ratR F C = x
      generalize F b = y
      lib_ring
    | inr m =>
      refine ratO.le_trans _ _ _ (sm_1 F F0 C a m) (of_cert ratR ratO _ _ _ (F0 b) ?_)
      show ratR.add (ratR.add (F b) (sm ratR F C)) (ratR.neg (sm ratR F C)) = F b
      generalize sm ratR F C = x
      generalize F b = y
      lib_ring

theorem cn (n : Nat) : ratO.le ratR.zero (cN ratR n) := SU2CharExp.cN_nn ratR ratO RootLow.o1 n
theorem cn_mo (n m : Nat) (h : n ≤ m) : ratO.le (cN ratR n) (cN ratR m) := by
  have e := LibNatSub.add_sub_of_le h
  rw [← e, SU2Char.cN_add]
  refine of_cert ratR ratO _ _ _ (cn (m - n)) ?_
  generalize cN ratR (m - n) = x
  generalize cN ratR n = y
  lib_ring
theorem sq_mo (a b : Q) (a0 : ratO.le ratR.zero a) (h : ratO.le a b) : ratO.le (ratR.mul a a) (ratR.mul b b) := by
  have d := to_sub ratR ratO _ _ h
  refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ d d) (nn_add ratR ratO _ _ (ratO.mul_nonneg _ _ a0 d) (ratO.mul_nonneg _ _ a0 d))) ?_
  lib_ring

/-! ## the loss -/

/-- the data of the centre a: M, m, the centre of the cell of the doubled box and the bounds -/
def Da {Y Y' T T' P : Type} (l : List Y) (l' : List Y') (tr : T → Y → Y) (tr' : T' → Y' → Y') (f : Y → Q) (f' : Y' → Q) (X : List T) (X' : List T') (p : Y → Bool) (key : Y → Nat)
    (g : Y → Y → Q) (g' : P → Y' → Q) (r m0 lc V V' δ : Q) (a : Y) (b : Q × Q × P) : Prop :=
  ratO.le ratR.zero b.1 ∧ ratO.le ratR.zero b.2.1 ∧
  (∀ y, y ∈ l → p y = true → key a = key y → ratO.le (Sg tr f X y) (ratR.add (ratR.mul b.1 (g a y)) r)) ∧
  (∀ y, y ∈ l' → ratO.le (ratR.mul b.2.1 (g' b.2.2 y)) (ratR.add (Sg tr' f' X' y) (ratR.mul b.2.1 δ))) ∧
  ratO.le (ratR.mul m0 (ratR.mul (ratR.mul V b.1) (ratR.mul V b.1))) (ratR.mul lc (ratR.mul V' b.2.1))

/-- **the loss with the cells round the configurations** -/
theorem loss {Y Y' T T' P : Type} (w : Y → Q) (l : List Y) (w0 : ∀ y, ratO.le ratR.zero (w y)) (w' : Y' → Q) (l' : List Y') (w0' : ∀ y, ratO.le ratR.zero (w' y)) (tr : T → Y → Y) (tr' : T' → Y' → Y')
    (f : Y → Q) (f' : Y' → Q) (X : List T) (X' : List T') (inv : ∀ t, t ∈ X → I ratR w l (fun y => f (tr t y)) = I ratR w l f) (inv' : ∀ t, t ∈ X' → I ratR w' l' (fun y => f' (tr' t y)) = I ratR w' l' f')
    (f0 : ∀ y, ratO.le ratR.zero (f y)) (f0' : ∀ y, ratO.le ratR.zero (f' y)) (p : Y → Bool) (key : Y → Nat) (K : Nat) (hk : ∀ y, key y < K)
    (g : Y → Y → Q) (g' : P → Y' → Q) (g0 : ∀ a y, ratO.le ratR.zero (g a y)) (r m0 lc V V' δ : Q) (hm : Pos ratR ratO m0) (l0 : ratO.le ratR.zero lc)
    (v1 : ∀ a, ratO.le (I ratR w l (g a)) V) (v2 : ∀ a, ratO.le V' (I ratR w' l' (g' a)))
    (hδ : ratO.le (ratR.add (ratR.mul δ (I ratR w' l' (fun _ => ratR.one))) (ratR.mul δ (I ratR w' l' (fun _ => ratR.one)))) V')
    (hr : ratO.le (ratR.add (ratR.mul r (I ratR w l (fun _ => ratR.one))) (ratR.mul r (I ratR w l (fun _ => ratR.one)))) (ratR.mul (cN ratR X.length) (I ratR w l f)))
    (far : ∀ y, y ∈ l → p y = false → ratO.le (Sg tr f X y) r)
    (H : ∀ a, a ∈ l → p a = true → ∃ b, Da l l' tr tr' f f' X X' p key g g' r m0 lc V V' δ a b) :
    ratO.le (ratR.mul m0 (ratR.mul (ratR.mul (cN ratR X.length) (I ratR w l f)) (ratR.mul (cN ratR X.length) (I ratR w l f))))
      (ratR.mul (ratR.mul (ratR.mul (ratR.mul (ratR.add ratR.one ratR.one) (ratR.add ratR.one ratR.one)) (ratR.mul lc (ratR.add ratR.one ratR.one))) (ratR.mul (cN ratR K) (cN ratR K))) (ratR.mul (cN ratR X'.length) (I ratR w' l' f'))) := by
  obtain ⟨C, hC, cov⟩ := pick l p key (Da l l' tr tr' f f' X X' p key g g' r m0 lc V V' δ) K hk H
  have a := FunAve.loss w l w0 w' l' w0' tr tr' f f' X X' inv inv' f0 (fun c : Ce l p (Da l l' tr tr' f f' X X' p key g g' r m0 lc V V' δ) => g c.1.1) (fun c => g' c.1.2.2.2) (fun c => c.1.2.1) (fun c => c.1.2.2.1) C
    r m0 lc V V' δ hm l0 (fun c => c.2.2.2.1) (fun c => c.2.2.2.2.1) (fun c _ => v1 c.1.1) (fun c _ => v2 c.1.2.2.2) hδ (fun y hy => ?_) hr (fun c _ y hy => c.2.2.2.2.2.2.1 y hy) (fun c _ => c.2.2.2.2.2.2.2)
  · refine ratO.le_trans _ _ _ a ?_
    have o := nn_add ratR ratO _ _ RootLow.o1 RootLow.o1
    have n1 := ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ o o) (ratO.mul_nonneg _ _ l0 o)
    have n2 := ratO.mul_nonneg _ _ (cn X'.length) (GridAve.I_nn w' l' w0' f' (fun y _ => f0' y))
    have q := sq_mo _ _ (cn C.length) (cn_mo _ _ hC)
    refine of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ n1 n2) (to_sub ratR ratO _ _ q)) ?_
    generalize ratR.mul (cN ratR X'.length) (I ratR w' l' f') = z
    generalize ratR.mul (cN ratR C.length) (cN ratR C.length) = c1
    generalize ratR.mul (cN ratR K) (cN ratR K) = c2
    lib_ring
  · have t0 : ∀ c : Ce l p (Da l l' tr tr' f f' X X' p key g g' r m0 lc V V' δ), ratO.le ratR.zero (ratR.mul c.1.2.1 (g c.1.1 y)) := fun c => ratO.mul_nonneg _ _ c.2.2.2.1 (g0 _ _)
    cases e : p y with
    | false =>
      refine ratO.le_trans _ _ _ (far y hy e) (of_cert ratR ratO _ _ _ (sm_nn ratR ratO _ C (fun a _ => t0 a)) ?_)
      show ratR.add (ratR.add (sm ratR (fun c : Ce l p (Da l l' tr tr' f f' X X' p key g g' r m0 lc V V' δ) => ratR.mul c.1.2.1 (g c.1.1 y)) C) r) (ratR.neg r) = _
      generalize sm ratR (fun c : Ce l p (Da l l' tr tr' f f' X X' p key g g' r m0 lc V V' δ) => ratR.mul c.1.2.1 (g c.1.1 y)) C = x
      lib_ring
    | true =>
      obtain ⟨c, hc, k⟩ := cov y hy e
      have s := sm_1 _ t0 C c hc
      refine ratO.le_trans _ _ _ (c.2.2.2.2.2.1 y hy e k) (of_cert ratR ratO _ _ _ (to_sub ratR ratO _ _ s) ?_)
      show ratR.add (ratR.add (sm ratR (fun c : Ce l p (Da l l' tr tr' f f' X X' p key g g' r m0 lc V V' δ) => ratR.mul c.1.2.1 (g c.1.1 y)) C) r) (ratR.neg (ratR.add (ratR.mul c.1.2.1 (g c.1.1 y)) r)) = _
      generalize sm ratR (fun c : Ce l p (Da l l' tr tr' f f' X X' p key g g' r m0 lc V V' δ) => ratR.mul c.1.2.1 (g c.1.1 y)) C = x
      generalize ratR.mul c.1.2.1 (g c.1.1 y) = z
      lib_ring

end CellRep
#print axioms CellRep.pk_t
#print axioms CellRep.pk_i
#print axioms CellRep.find
#print axioms CellRep.pick_n
#print axioms CellRep.pick
#print axioms CellRep.sm_1
#print axioms CellRep.cn
#print axioms CellRep.cn_mo
#print axioms CellRep.sq_mo
#print axioms CellRep.loss

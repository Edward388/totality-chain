/-
  ym/RingShift — T45, CL1-b3 (Band0, region of BandP, step 47m-15av): the shift by one site on a ring with a twist.
  The ring has the 2^j points Pt j in the order of ym/RingForm; a complex field is a pair of real ones, and at the end of the ring it is turned by c + i s.
    sum_sc, sum_pr  sums over the points and their successors or predecessors
    ob              **the twisted shift Us and its inverse Rs form a system Ob with the factor 1** if c² + s² = 1
    form            **Σ |Us f − f|² is the form En of the ring in ym/RingForm**
  This is one of the maps U_i asked for by ym/OpHodge; the other directions and the numbering are not treated here.  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.RingForm

namespace RingShift

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open OrthSys HalfOb RingForm

/-- the value on an optional point -/
def el {α β : Type} (d : β) (f : α → β) : Option α → β
  | none => d
  | some x => f x

/-- the successor -/
def sc : (j : Nat) → Pt j → Option (Pt j)
  | 0, _ => none
  | j + 1, Sum.inl x => el (some (Sum.inr (p0 j))) (fun y => some (Sum.inl y)) (sc j x)
  | j + 1, Sum.inr x => el none (fun y => some (Sum.inr y)) (sc j x)

/-- the predecessor -/
def pr : (j : Nat) → Pt j → Option (Pt j)
  | 0, _ => none
  | j + 1, Sum.inl x => el none (fun y => some (Sum.inl y)) (pr j x)
  | j + 1, Sum.inr x => el (some (Sum.inl (p1 j))) (fun y => some (Sum.inr y)) (pr j x)

theorem sc_p1 : ∀ j, sc j (p1 j) = none
  | 0 => rfl
  | j + 1 => by
    show el none (fun y => some (Sum.inr y)) (sc j (p1 j)) = none
    rw [sc_p1 j]
    rfl

theorem pr_p0 : ∀ j, pr j (p0 j) = none
  | 0 => rfl
  | j + 1 => by
    show el none (fun y => some (Sum.inl y)) (pr j (p0 j)) = none
    rw [pr_p0 j]
    rfl

/-- the predecessor of the successor -/
theorem sc_c : ∀ j x, (sc j x = none ∧ x = p1 j) ∨ ∃ y, sc j x = some y ∧ pr j y = some x
  | 0, _ => Or.inl ⟨rfl, rfl⟩
  | j + 1, Sum.inl x => by
    cases sc_c j x with
    | inl h =>
      refine Or.inr ⟨Sum.inr (p0 j), ?_, ?_⟩
      · show el (some (Sum.inr (p0 j))) (fun y => some (Sum.inl y)) (sc j x) = _
        rw [h.1]
        rfl
      · show el (some (Sum.inl (p1 j))) (fun y => some (Sum.inr y)) (pr j (p0 j)) = _
        rw [pr_p0 j, h.2]
        rfl
    | inr h =>
      obtain ⟨y, h1, h2⟩ := h
      refine Or.inr ⟨Sum.inl y, ?_, ?_⟩
      · show el (some (Sum.inr (p0 j))) (fun y => some (Sum.inl y)) (sc j x) = _
        rw [h1]
        rfl
      · show el none (fun y => some (Sum.inl y)) (pr j y) = _
        rw [h2]
        rfl
  | j + 1, Sum.inr x => by
    cases sc_c j x with
    | inl h =>
      refine Or.inl ⟨?_, congrArg Sum.inr h.2⟩
      show el none (fun y => some (Sum.inr y)) (sc j x) = _
      rw [h.1]
      rfl
    | inr h =>
      obtain ⟨y, h1, h2⟩ := h
      refine Or.inr ⟨Sum.inr y, ?_, ?_⟩
      · show el none (fun y => some (Sum.inr y)) (sc j x) = _
        rw [h1]
        rfl
      · show el (some (Sum.inl (p1 j))) (fun y => some (Sum.inr y)) (pr j y) = _
        rw [h2]
        rfl

/-- the successor of the predecessor -/
theorem pr_c : ∀ j x, (pr j x = none ∧ x = p0 j) ∨ ∃ y, pr j x = some y ∧ sc j y = some x
  | 0, _ => Or.inl ⟨rfl, rfl⟩
  | j + 1, Sum.inr x => by
    cases pr_c j x with
    | inl h =>
      refine Or.inr ⟨Sum.inl (p1 j), ?_, ?_⟩
      · show el (some (Sum.inl (p1 j))) (fun y => some (Sum.inr y)) (pr j x) = _
        rw [h.1]
        rfl
      · show el (some (Sum.inr (p0 j))) (fun y => some (Sum.inl y)) (sc j (p1 j)) = _
        rw [sc_p1 j, h.2]
        rfl
    | inr h =>
      obtain ⟨y, h1, h2⟩ := h
      refine Or.inr ⟨Sum.inr y, ?_, ?_⟩
      · show el (some (Sum.inl (p1 j))) (fun y => some (Sum.inr y)) (pr j x) = _
        rw [h1]
        rfl
      · show el none (fun y => some (Sum.inr y)) (sc j y) = _
        rw [h2]
        rfl
  | j + 1, Sum.inl x => by
    cases pr_c j x with
    | inl h =>
      refine Or.inl ⟨?_, congrArg Sum.inl h.2⟩
      show el none (fun y => some (Sum.inl y)) (pr j x) = _
      rw [h.1]
      rfl
    | inr h =>
      obtain ⟨y, h1, h2⟩ := h
      refine Or.inr ⟨Sum.inl y, ?_, ?_⟩
      · show el none (fun y => some (Sum.inl y)) (pr j x) = _
        rw [h1]
        rfl
      · show el (some (Sum.inr (p0 j))) (fun y => some (Sum.inl y)) (sc j y) = _
        rw [h2]
        rfl

/-! ## sums -/

/-- the sum of F over the points and their successors -/
def ch : (j : Nat) → (Pt j → Pt j → Q) → Q
  | 0, _ => ratR.zero
  | j + 1, F => ratR.add (ratR.add (ch j (fun x y => F (Sum.inl x) (Sum.inl y))) (F (Sum.inl (p1 j)) (Sum.inr (p0 j)))) (ch j (fun x y => F (Sum.inr x) (Sum.inr y)))

theorem el_el {α β γ : Type} (d : γ) (f : β → γ) (e : Option β) (g : α → β) (o : Option α) : el d f (el e (fun y => some (g y)) o) = el (el d f e) (fun y => f (g y)) o := by
  cases o with
  | none => rfl
  | some _ => rfl

theorem sum_sc : ∀ (j : Nat) (F : Pt j → Pt j → Q) (Z : Pt j → Q), ps j (fun x => el (Z x) (F x) (sc j x)) = ratR.add (ch j F) (Z (p1 j))
  | 0, F, Z => by
    show Z () = ratR.add ratR.zero (Z ())
    generalize Z () = z
    lib_ring
  | j + 1, F, Z => by
    show ratR.add (ps j (fun x => el (Z (Sum.inl x)) (F (Sum.inl x)) (el (some (Sum.inr (p0 j))) (fun y => some (Sum.inl y)) (sc j x)))) (ps j (fun x => el (Z (Sum.inr x)) (F (Sum.inr x)) (el none (fun y => some (Sum.inr y)) (sc j x)))) =
      ratR.add (ratR.add (ratR.add (ch j (fun x y => F (Sum.inl x) (Sum.inl y))) (F (Sum.inl (p1 j)) (Sum.inr (p0 j)))) (ch j (fun x y => F (Sum.inr x) (Sum.inr y)))) (Z (Sum.inr (p1 j)))
    have e1 : ps j (fun x => el (Z (Sum.inl x)) (F (Sum.inl x)) (el (some (Sum.inr (p0 j))) (fun y => some (Sum.inl y)) (sc j x))) = ps j (fun x => el (F (Sum.inl x) (Sum.inr (p0 j))) (fun y => F (Sum.inl x) (Sum.inl y)) (sc j x)) :=
      (ps_sm j).ex _ _ (fun x => el_el (Z (Sum.inl x)) (F (Sum.inl x)) (some (Sum.inr (p0 j))) Sum.inl (sc j x))
    have e2 : ps j (fun x => el (Z (Sum.inr x)) (F (Sum.inr x)) (el none (fun y => some (Sum.inr y)) (sc j x))) = ps j (fun x => el (Z (Sum.inr x)) (fun y => F (Sum.inr x) (Sum.inr y)) (sc j x)) :=
      (ps_sm j).ex _ _ (fun x => el_el (Z (Sum.inr x)) (F (Sum.inr x)) none Sum.inr (sc j x))
    rw [e1, e2,
      sum_sc j (fun x y => F (Sum.inl x) (Sum.inl y)) (fun x => F (Sum.inl x) (Sum.inr (p0 j))), sum_sc j (fun x y => F (Sum.inr x) (Sum.inr y)) (fun x => Z (Sum.inr x))]
    exact (ratR.add_assoc _ _ _).symm

theorem sum_pr : ∀ (j : Nat) (F : Pt j → Pt j → Q) (Z : Pt j → Q), ps j (fun x => el (Z x) (fun y => F y x) (pr j x)) = ratR.add (ch j F) (Z (p0 j))
  | 0, F, Z => by
    show Z () = ratR.add ratR.zero (Z ())
    generalize Z () = z
    lib_ring
  | j + 1, F, Z => by
    show ratR.add (ps j (fun x => el (Z (Sum.inl x)) (fun y => F y (Sum.inl x)) (el none (fun y => some (Sum.inl y)) (pr j x)))) (ps j (fun x => el (Z (Sum.inr x)) (fun y => F y (Sum.inr x)) (el (some (Sum.inl (p1 j))) (fun y => some (Sum.inr y)) (pr j x)))) =
      ratR.add (ratR.add (ratR.add (ch j (fun x y => F (Sum.inl x) (Sum.inl y))) (F (Sum.inl (p1 j)) (Sum.inr (p0 j)))) (ch j (fun x y => F (Sum.inr x) (Sum.inr y)))) (Z (Sum.inl (p0 j)))
    have e1 : ps j (fun x => el (Z (Sum.inl x)) (fun y => F y (Sum.inl x)) (el none (fun y => some (Sum.inl y)) (pr j x))) = ps j (fun x => el (Z (Sum.inl x)) (fun y => F (Sum.inl y) (Sum.inl x)) (pr j x)) :=
      (ps_sm j).ex _ _ (fun x => el_el (Z (Sum.inl x)) (fun y => F y (Sum.inl x)) none Sum.inl (pr j x))
    have e2 : ps j (fun x => el (Z (Sum.inr x)) (fun y => F y (Sum.inr x)) (el (some (Sum.inl (p1 j))) (fun y => some (Sum.inr y)) (pr j x))) = ps j (fun x => el (F (Sum.inl (p1 j)) (Sum.inr x)) (fun y => F (Sum.inr y) (Sum.inr x)) (pr j x)) :=
      (ps_sm j).ex _ _ (fun x => el_el (Z (Sum.inr x)) (fun y => F y (Sum.inr x)) (some (Sum.inl (p1 j))) Sum.inr (pr j x))
    rw [e1, e2,
      sum_pr j (fun x y => F (Sum.inl x) (Sum.inl y)) (fun x => Z (Sum.inl x)), sum_pr j (fun x y => F (Sum.inr x) (Sum.inr y)) (fun x => F (Sum.inl (p1 j)) (Sum.inr x))]
    generalize ch j (fun x y => F (Sum.inl x) (Sum.inl y)) = x1
    generalize ch j (fun x y => F (Sum.inr x) (Sum.inr y)) = x2
    lib_ring

/-! ## the shift -/

section
variable (j : Nat) (c s : Q)

/-- the shift with the twist at the end -/
def Us (f : Sum (Pt j) (Pt j) → Q) : Sum (Pt j) (Pt j) → Q
  | Sum.inl x => el (ratR.add (ratR.mul c (f (Sum.inl (p0 j)))) (ratR.neg (ratR.mul s (f (Sum.inr (p0 j)))))) (fun y => f (Sum.inl y)) (sc j x)
  | Sum.inr x => el (ratR.add (ratR.mul c (f (Sum.inr (p0 j)))) (ratR.mul s (f (Sum.inl (p0 j))))) (fun y => f (Sum.inr y)) (sc j x)

/-- the shift back -/
def Rs (f : Sum (Pt j) (Pt j) → Q) : Sum (Pt j) (Pt j) → Q
  | Sum.inl x => el (ratR.add (ratR.mul c (f (Sum.inl (p1 j)))) (ratR.mul s (f (Sum.inr (p1 j))))) (fun y => f (Sum.inl y)) (pr j x)
  | Sum.inr x => el (ratR.add (ratR.mul c (f (Sum.inr (p1 j)))) (ratR.neg (ratR.mul s (f (Sum.inl (p1 j)))))) (fun y => f (Sum.inr y)) (pr j x)

theorem el_ln (k a b : Q) (f g : Pt j → Q) (o : Option (Pt j)) : el (ratR.add (ratR.mul k a) b) (fun y => ratR.add (ratR.mul k (f y)) (g y)) o = ratR.add (ratR.mul k (el a f o)) (el b g o) := by
  cases o with
  | none => rfl
  | some _ => rfl

theorem el_ex {α β : Type} (d d' : β) (f f' : α → β) (h : d = d') (h' : ∀ y, f y = f' y) (o : Option α) : el d f o = el d' f' o := by
  cases o with
  | none => exact h
  | some y => exact h' y

theorem us_ln : Ln (Us j c s) := by
  refine ⟨fun f g h k => ?_, fun k f g x => ?_⟩
  · cases k with
    | inl x => exact el_ex _ _ _ _ (by rw [h, h]) (fun y => h _) _
    | inr x => exact el_ex _ _ _ _ (by rw [h, h]) (fun y => h _) _
  · cases x with
    | inl x => exact (el_ex _ _ _ _ (by dsimp only; lib_ring) (fun _ => rfl) _).trans (el_ln j k _ _ (fun y => f (Sum.inl y)) (fun y => g (Sum.inl y)) (sc j x))
    | inr x => exact (el_ex _ _ _ _ (by dsimp only; lib_ring) (fun _ => rfl) _).trans (el_ln j k _ _ (fun y => f (Sum.inr y)) (fun y => g (Sum.inr y)) (sc j x))

theorem rs_ln : Ln (Rs j c s) := by
  refine ⟨fun f g h k => ?_, fun k f g x => ?_⟩
  · cases k with
    | inl x => exact el_ex _ _ _ _ (by rw [h, h]) (fun y => h _) _
    | inr x => exact el_ex _ _ _ _ (by rw [h, h]) (fun y => h _) _
  · cases x with
    | inl x => exact (el_ex _ _ _ _ (by dsimp only; lib_ring) (fun _ => rfl) _).trans (el_ln j k _ _ (fun y => f (Sum.inl y)) (fun y => g (Sum.inl y)) (pr j x))
    | inr x => exact (el_ex _ _ _ _ (by dsimp only; lib_ring) (fun _ => rfl) _).trans (el_ln j k _ _ (fun y => f (Sum.inr y)) (fun y => g (Sum.inr y)) (pr j x))

variable (h1 : ratR.add (ratR.mul c c) (ratR.mul s s) = ratR.one)

include h1 in
theorem turn (x y : Q) : ratR.add (ratR.mul c (ratR.add (ratR.mul c x) (ratR.mul s y))) (ratR.neg (ratR.mul s (ratR.add (ratR.mul c y) (ratR.neg (ratR.mul s x))))) = x := by
  refine Eq.trans (b := ratR.mul (ratR.add (ratR.mul c c) (ratR.mul s s)) x) (by lib_ring) ?_
  rw [h1]
  exact ratR.one_mul x

include h1 in
theorem turn' (x y : Q) : ratR.add (ratR.mul c (ratR.add (ratR.mul c y) (ratR.neg (ratR.mul s x)))) (ratR.mul s (ratR.add (ratR.mul c x) (ratR.mul s y))) = y := by
  refine Eq.trans (b := ratR.mul (ratR.add (ratR.mul c c) (ratR.mul s s)) y) (by lib_ring) ?_
  rw [h1]
  exact ratR.one_mul y

include h1 in
theorem us_rs (f : Sum (Pt j) (Pt j) → Q) (k : Sum (Pt j) (Pt j)) : Us j c s (Rs j c s f) k = f k := by
  cases k with
  | inl x =>
    show el (ratR.add (ratR.mul c (el _ _ (pr j (p0 j)))) (ratR.neg (ratR.mul s (el _ _ (pr j (p0 j)))))) (fun y => Rs j c s f (Sum.inl y)) (sc j x) = f (Sum.inl x)
    rw [pr_p0]
    cases sc_c j x with
    | inl h =>
      rw [h.1, h.2]
      exact turn c s h1 _ _
    | inr h =>
      obtain ⟨y, a, b⟩ := h
      rw [a]
      show el _ _ (pr j y) = _
      rw [b]
      rfl
  | inr x =>
    show el (ratR.add (ratR.mul c (el _ _ (pr j (p0 j)))) (ratR.mul s (el _ _ (pr j (p0 j))))) (fun y => Rs j c s f (Sum.inr y)) (sc j x) = f (Sum.inr x)
    rw [pr_p0]
    cases sc_c j x with
    | inl h =>
      rw [h.1, h.2]
      exact turn' c s h1 _ _
    | inr h =>
      obtain ⟨y, a, b⟩ := h
      rw [a]
      show el _ _ (pr j y) = _
      rw [b]
      rfl

include h1 in
theorem rs_us (f : Sum (Pt j) (Pt j) → Q) (k : Sum (Pt j) (Pt j)) : Rs j c s (Us j c s f) k = f k := by
  cases k with
  | inl x =>
    show el (ratR.add (ratR.mul c (el _ _ (sc j (p1 j)))) (ratR.mul s (el _ _ (sc j (p1 j))))) (fun y => Us j c s f (Sum.inl y)) (pr j x) = f (Sum.inl x)
    rw [sc_p1]
    cases pr_c j x with
    | inl h =>
      rw [h.1, h.2]
      show ratR.add (ratR.mul c (ratR.add (ratR.mul c (f (Sum.inl (p0 j)))) (ratR.neg (ratR.mul s (f (Sum.inr (p0 j))))))) (ratR.mul s (ratR.add (ratR.mul c (f (Sum.inr (p0 j)))) (ratR.mul s (f (Sum.inl (p0 j)))))) = _
      refine Eq.trans (b := ratR.mul (ratR.add (ratR.mul c c) (ratR.mul s s)) (f (Sum.inl (p0 j)))) (by lib_ring) ?_
      rw [h1]
      exact ratR.one_mul _
    | inr h =>
      obtain ⟨y, a, b⟩ := h
      rw [a]
      show el _ _ (sc j y) = _
      rw [b]
      rfl
  | inr x =>
    show el (ratR.add (ratR.mul c (el _ _ (sc j (p1 j)))) (ratR.neg (ratR.mul s (el _ _ (sc j (p1 j)))))) (fun y => Us j c s f (Sum.inr y)) (pr j x) = f (Sum.inr x)
    rw [sc_p1]
    cases pr_c j x with
    | inl h =>
      rw [h.1, h.2]
      show ratR.add (ratR.mul c (ratR.add (ratR.mul c (f (Sum.inr (p0 j)))) (ratR.mul s (f (Sum.inl (p0 j)))))) (ratR.neg (ratR.mul s (ratR.add (ratR.mul c (f (Sum.inl (p0 j)))) (ratR.neg (ratR.mul s (f (Sum.inr (p0 j)))))))) = _
      refine Eq.trans (b := ratR.mul (ratR.add (ratR.mul c c) (ratR.mul s s)) (f (Sum.inr (p0 j)))) (by lib_ring) ?_
      rw [h1]
      exact ratR.one_mul _
    | inr h =>
      obtain ⟨y, a, b⟩ := h
      rw [a]
      show el _ _ (sc j y) = _
      rw [b]
      rfl

theorem el_r (d : Q) (f : Pt j → Q) (z : Q) (o : Option (Pt j)) : ratR.mul (el d f o) z = el (ratR.mul d z) (fun y => ratR.mul (f y) z) o := by
  cases o with
  | none => rfl
  | some _ => rfl

theorem el_l (d : Q) (f : Pt j → Q) (z : Q) (o : Option (Pt j)) : ratR.mul z (el d f o) = el (ratR.mul z d) (fun y => ratR.mul z (f y)) o := by
  cases o with
  | none => rfl
  | some _ => rfl

/-- the adjoint -/
theorem us_dl (g k : Sum (Pt j) (Pt j) → Q) : sd (ps j) (ps j) (fun x => ratR.mul (Us j c s g x) (k x)) = sd (ps j) (ps j) (fun x => ratR.mul (g x) (Rs j c s k x)) := by
  show ratR.add (ps j (fun x => ratR.mul (el _ (fun y => g (Sum.inl y)) (sc j x)) (k (Sum.inl x)))) (ps j (fun x => ratR.mul (el _ (fun y => g (Sum.inr y)) (sc j x)) (k (Sum.inr x)))) =
    ratR.add (ps j (fun x => ratR.mul (g (Sum.inl x)) (el _ (fun y => k (Sum.inl y)) (pr j x)))) (ps j (fun x => ratR.mul (g (Sum.inr x)) (el _ (fun y => k (Sum.inr y)) (pr j x))))
  rw [(ps_sm j).ex _ _ (fun x => el_r j _ (fun y => g (Sum.inl y)) (k (Sum.inl x)) (sc j x)), (ps_sm j).ex _ _ (fun x => el_r j _ (fun y => g (Sum.inr y)) (k (Sum.inr x)) (sc j x)),
    (ps_sm j).ex _ _ (fun x => el_l j _ (fun y => k (Sum.inl y)) (g (Sum.inl x)) (pr j x)), (ps_sm j).ex _ _ (fun x => el_l j _ (fun y => k (Sum.inr y)) (g (Sum.inr x)) (pr j x)),
    sum_sc j (fun x y => ratR.mul (g (Sum.inl y)) (k (Sum.inl x))) (fun x => ratR.mul _ (k (Sum.inl x))), sum_sc j (fun x y => ratR.mul (g (Sum.inr y)) (k (Sum.inr x))) (fun x => ratR.mul _ (k (Sum.inr x))),
    sum_pr j (fun y x => ratR.mul (g (Sum.inl x)) (k (Sum.inl y))) (fun x => ratR.mul (g (Sum.inl x)) _), sum_pr j (fun y x => ratR.mul (g (Sum.inr x)) (k (Sum.inr y))) (fun x => ratR.mul (g (Sum.inr x)) _)]
  generalize ch j (fun x y => ratR.mul (g (Sum.inl y)) (k (Sum.inl x))) = x1
  generalize ch j (fun x y => ratR.mul (g (Sum.inr y)) (k (Sum.inr x))) = x2
  lib_ring

include h1 in
/-- **the twisted shift keeps the length** -/
theorem ob : Ob (sd (ps j) (ps j)) (sd (ps j) (ps j)) (Us j c s) (Rs j c s) ratR.one :=
  ⟨us_ln j c s, rs_ln j c s, us_rs j c s h1, rs_us j c s h1, fun g k => (us_dl j c s g k).trans (ratR.one_mul _).symm⟩
end

/-! ## the form -/

theorem op_ch : ∀ (j : Nat) (a b : Pt j → Q), op j a b = ratR.add (ch j (fun x y => ratR.mul (ratR.add (a y) (ratR.neg (a x))) (ratR.add (a y) (ratR.neg (a x))))) (ch j (fun x y => ratR.mul (ratR.add (b y) (ratR.neg (b x))) (ratR.add (b y) (ratR.neg (b x)))))
  | 0, _, _ => by
    show ratR.zero = ratR.add ratR.zero ratR.zero
    lib_ring
  | j + 1, a, b => by
    unfold op ch
    rw [op_ch j (fun x => a (Sum.inl x)) (fun x => b (Sum.inl x)), op_ch j (fun x => a (Sum.inr x)) (fun x => b (Sum.inr x))]
    unfold TwCirc.n2
    dsimp only
    generalize ch j (fun x y => ratR.mul (ratR.add (a (Sum.inl y)) (ratR.neg (a (Sum.inl x)))) (ratR.add (a (Sum.inl y)) (ratR.neg (a (Sum.inl x))))) = x1
    generalize ch j (fun x y => ratR.mul (ratR.add (b (Sum.inl y)) (ratR.neg (b (Sum.inl x)))) (ratR.add (b (Sum.inl y)) (ratR.neg (b (Sum.inl x))))) = x2
    generalize ch j (fun x y => ratR.mul (ratR.add (a (Sum.inr y)) (ratR.neg (a (Sum.inr x)))) (ratR.add (a (Sum.inr y)) (ratR.neg (a (Sum.inr x))))) = x3
    generalize ch j (fun x y => ratR.mul (ratR.add (b (Sum.inr y)) (ratR.neg (b (Sum.inr x)))) (ratR.add (b (Sum.inr y)) (ratR.neg (b (Sum.inr x))))) = x4
    lib_ring

theorem el_q {j : Nat} (d : Q) (f : Pt j → Q) (z : Q) (o : Option (Pt j)) : ratR.mul (ratR.add (el d f o) (ratR.neg z)) (ratR.add (el d f o) (ratR.neg z)) =
    el (ratR.mul (ratR.add d (ratR.neg z)) (ratR.add d (ratR.neg z))) (fun y => ratR.mul (ratR.add (f y) (ratR.neg z)) (ratR.add (f y) (ratR.neg z))) o := by
  cases o with
  | none => rfl
  | some _ => rfl

/-- **the form of the ring** -/
theorem form (j : Nat) (c s : Q) (f : Sum (Pt j) (Pt j) → Q) : sd (ps j) (ps j) (fun x => ratR.mul (ratR.add (Us j c s f x) (ratR.neg (f x))) (ratR.add (Us j c s f x) (ratR.neg (f x)))) = En j c s f := by
  show ratR.add (ps j (fun x => ratR.mul (ratR.add (el _ (fun y => f (Sum.inl y)) (sc j x)) (ratR.neg (f (Sum.inl x)))) (ratR.add (el _ (fun y => f (Sum.inl y)) (sc j x)) (ratR.neg (f (Sum.inl x))))))
    (ps j (fun x => ratR.mul (ratR.add (el _ (fun y => f (Sum.inr y)) (sc j x)) (ratR.neg (f (Sum.inr x)))) (ratR.add (el _ (fun y => f (Sum.inr y)) (sc j x)) (ratR.neg (f (Sum.inr x)))))) = _
  rw [(ps_sm j).ex _ _ (fun x => el_q _ (fun y => f (Sum.inl y)) (f (Sum.inl x)) (sc j x)), (ps_sm j).ex _ _ (fun x => el_q _ (fun y => f (Sum.inr y)) (f (Sum.inr x)) (sc j x)),
    sum_sc j (fun x y => ratR.mul (ratR.add (f (Sum.inl y)) (ratR.neg (f (Sum.inl x)))) (ratR.add (f (Sum.inl y)) (ratR.neg (f (Sum.inl x))))) (fun x => ratR.mul (ratR.add _ (ratR.neg (f (Sum.inl x)))) (ratR.add _ (ratR.neg (f (Sum.inl x))))),
    sum_sc j (fun x y => ratR.mul (ratR.add (f (Sum.inr y)) (ratR.neg (f (Sum.inr x)))) (ratR.add (f (Sum.inr y)) (ratR.neg (f (Sum.inr x))))) (fun x => ratR.mul (ratR.add _ (ratR.neg (f (Sum.inr x)))) (ratR.add _ (ratR.neg (f (Sum.inr x)))))]
  unfold En
  rw [op_ch]
  unfold cl TwCirc.n2
  generalize ch j (fun x y => ratR.mul (ratR.add (f (Sum.inl y)) (ratR.neg (f (Sum.inl x)))) (ratR.add (f (Sum.inl y)) (ratR.neg (f (Sum.inl x))))) = x1
  generalize ch j (fun x y => ratR.mul (ratR.add (f (Sum.inr y)) (ratR.neg (f (Sum.inr x)))) (ratR.add (f (Sum.inr y)) (ratR.neg (f (Sum.inr x))))) = x2
  lib_ring

end RingShift
#print axioms RingShift.sc_p1
#print axioms RingShift.pr_p0
#print axioms RingShift.sc_c
#print axioms RingShift.pr_c
#print axioms RingShift.el_el
#print axioms RingShift.sum_sc
#print axioms RingShift.sum_pr
#print axioms RingShift.el_ln
#print axioms RingShift.el_ex
#print axioms RingShift.us_ln
#print axioms RingShift.rs_ln
#print axioms RingShift.turn
#print axioms RingShift.turn'
#print axioms RingShift.us_rs
#print axioms RingShift.rs_us
#print axioms RingShift.el_r
#print axioms RingShift.el_l
#print axioms RingShift.us_dl
#print axioms RingShift.ob
#print axioms RingShift.op_ch
#print axioms RingShift.el_q
#print axioms RingShift.form

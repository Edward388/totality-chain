/-
  ym/BoxShift — T45, CL1-b3 (Band0, region of BandP, step 47m-15aw): the shifts of a box in all its directions.
  A box is built from rings, one direction at a time; U_0 is the twisted shift of ym/RingShift in the new direction and U_(i+1) the old U_i.
    Gm       a family of maps which keep the length, commute with the complex structure and with each other
    ring     the family of one ring
    cons     **a ring with any twist, times a box with such a family, has such a family**
    en_cons  Σ_i |U_i f − f|² of the product is the sum FF of the two forms, as in ym/AddRing
    slice    for three rings the form is the slice form Sl of ym/AddRing, and the family is there
    box      the same with a fourth ring, the time
  The numbering and the tree are not treated here.  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.RingShift
import ym.NumSys
import ym.PowTree

namespace BoxShift

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open OrthSys HalfOb RingForm RingMode AddRing RingShift
open PivFun (su)

structure Gm {Y : Type} (s : (Y → Q) → Q) (U R : Nat → (Sum Y Y → Q) → Sum Y Y → Q) : Prop where
  ob : ∀ i, Ob (sd s s) (sd s s) (U i) (R i) ratR.one
  ji : ∀ i f k, U i (Ji f) k = Ji (U i f) k
  cm : ∀ i j f k, U i (U j f) k = U j (U i f) k

/-! ## one ring -/

theorem ji_ex {X : Type} (f g : Sum X X → Q) (h : ∀ x, f x = g x) : ∀ k, Ji f k = Ji g k
  | Sum.inl x => congrArg ratR.neg (h (Sum.inr x))
  | Sum.inr x => h (Sum.inl x)

theorem us_j (j : Nat) (c s : Q) (f : Sum (Pt j) (Pt j) → Q) : ∀ k, Us j c s (Ji f) k = Ji (Us j c s f) k
  | Sum.inl x => by
    show el (ratR.add (ratR.mul c (ratR.neg (f (Sum.inr (p0 j))))) (ratR.neg (ratR.mul s (f (Sum.inl (p0 j)))))) (fun y => ratR.neg (f (Sum.inr y))) (sc j x) =
      ratR.neg (el (ratR.add (ratR.mul c (f (Sum.inr (p0 j)))) (ratR.mul s (f (Sum.inl (p0 j))))) (fun y => f (Sum.inr y)) (sc j x))
    cases sc j x with
    | none =>
      show ratR.add (ratR.mul c (ratR.neg (f (Sum.inr (p0 j))))) (ratR.neg (ratR.mul s (f (Sum.inl (p0 j))))) = ratR.neg (ratR.add (ratR.mul c (f (Sum.inr (p0 j)))) (ratR.mul s (f (Sum.inl (p0 j)))))
      lib_ring
    | some _ => rfl
  | Sum.inr x => by
    show el (ratR.add (ratR.mul c (f (Sum.inl (p0 j)))) (ratR.mul s (ratR.neg (f (Sum.inr (p0 j)))))) (fun y => f (Sum.inl y)) (sc j x) =
      el (ratR.add (ratR.mul c (f (Sum.inl (p0 j)))) (ratR.neg (ratR.mul s (f (Sum.inr (p0 j)))))) (fun y => f (Sum.inl y)) (sc j x)
    cases sc j x with
    | none =>
      show ratR.add (ratR.mul c (f (Sum.inl (p0 j)))) (ratR.mul s (ratR.neg (f (Sum.inr (p0 j))))) = ratR.add (ratR.mul c (f (Sum.inl (p0 j)))) (ratR.neg (ratR.mul s (f (Sum.inr (p0 j)))))
      lib_ring
    | some _ => rfl

/-- the family of one ring -/
def rU (j : Nat) (c s : Q) : Nat → (Sum (Pt j) (Pt j) → Q) → Sum (Pt j) (Pt j) → Q
  | 0 => Us j c s
  | _ + 1 => fun f => f

def rR (j : Nat) (c s : Q) : Nat → (Sum (Pt j) (Pt j) → Q) → Sum (Pt j) (Pt j) → Q
  | 0 => Rs j c s
  | _ + 1 => fun f => f

theorem ring (j : Nat) (c s : Q) (h1 : ratR.add (ratR.mul c c) (ratR.mul s s) = ratR.one) : Gm (ps j) (rU j c s) (rR j c s) := by
  refine ⟨fun i => ?_, fun i f k => ?_, fun i i' f k => ?_⟩
  · cases i with
    | zero => exact ob j c s h1
    | succ _ => exact idn
  · cases i with
    | zero => exact us_j j c s f k
    | succ _ => rfl
  · cases i with
    | zero =>
      cases i' with
      | zero => rfl
      | succ _ => rfl
    | succ _ =>
      cases i' with
      | zero => rfl
      | succ _ => rfl

/-! ## one more direction -/

section
variable {X Y : Type}

/-- two maps in the direction Y -/
theorem cm_AA (T T' : (Sum Y Y → Q) → Sum Y Y → Q) (hT : Ln T) (hT' : Ln T') (h : ∀ g k, T (T' g) k = T' (T g) k) (f : Sum (X × Y) (X × Y) → Q) (z : Sum (X × Y) (X × Y)) :
    tA T (tA T' f) z = tA T' (tA T f) z := by
  have q : ∀ (x : X) (k : Sum Y Y), tA T (tA T' f) (k1 (x, k)) = tA T' (tA T f) (k1 (x, k)) := fun x k =>
    (tA_a1 T (tA T' f) x k).trans ((hT.ex _ _ (fun k => tA_a1 T' f x k) k).trans ((h _ k).trans ((hT'.ex _ _ (fun k => (tA_a1 T f x k).symm) k).trans (tA_a1 T' (tA T f) x k).symm)))
  have e := q (k1' z).1 (k1' z).2
  have r : k1 ((k1' z).1, (k1' z).2) = z := k1a z
  rw [r] at e
  exact e

theorem t_ml {T : (Sum Y Y → Q) → Sum Y Y → Q} (h : Ln T) (c : Q) (f : Sum Y Y → Q) (k : Sum Y Y) : T (fun x => ratR.mul c (f x)) k = ratR.mul c (T f k) := by
  have a := h.ln c f (fun _ => ratR.zero) k
  rw [NumSys.t_zero h k] at a
  refine (h.ex _ _ (fun x => ?_) k).trans (a.trans ?_)
  · generalize f x = y
    lib_ring
  · generalize T f k = y
    lib_ring

/-- the shift in the new direction, seen at a point of the ring -/
theorem cb (j : Nat) (c s : Q) (f : Sum (Pt j × Y) (Pt j × Y) → Q) (x : Pt j) : ∀ k : Sum Y Y, a1 (tB (Us j c s) f) x k = el (ratR.add (ratR.mul c (a1 f (p0 j) k)) (ratR.mul s (Ji (a1 f (p0 j)) k))) (fun y => a1 f y k) (sc j x)
  | Sum.inl y => by
    show el (ratR.add (ratR.mul c (f (Sum.inl (p0 j, y)))) (ratR.neg (ratR.mul s (f (Sum.inr (p0 j, y)))))) (fun x => f (Sum.inl (x, y))) (sc j x) =
      el (ratR.add (ratR.mul c (f (Sum.inl (p0 j, y)))) (ratR.mul s (ratR.neg (f (Sum.inr (p0 j, y)))))) (fun x => f (Sum.inl (x, y))) (sc j x)
    refine el_ex _ _ _ _ ?_ (fun _ => rfl) _
    lib_ring
  | Sum.inr _ => rfl

/-- the new direction and an old one -/
theorem cm_AB (j : Nat) (c s : Q) (T : (Sum Y Y → Q) → Sum Y Y → Q) (hT : Ln T) (ji : ∀ f k, T (Ji f) k = Ji (T f) k) (f : Sum (Pt j × Y) (Pt j × Y) → Q) (z : Sum (Pt j × Y) (Pt j × Y)) :
    tB (Us j c s) (tA T f) z = tA T (tB (Us j c s) f) z := by
  have q : ∀ (x : Pt j) (k : Sum Y Y), a1 (tB (Us j c s) (tA T f)) x k = a1 (tA T (tB (Us j c s) f)) x k := fun x k => by
    rw [cb j c s (tA T f) x k, tA_a1 T (tB (Us j c s) f) x k, hT.ex _ _ (cb j c s f x) k]
    cases sc j x with
    | none =>
      show ratR.add (ratR.mul c (a1 (tA T f) (p0 j) k)) (ratR.mul s (Ji (a1 (tA T f) (p0 j)) k)) = T (fun k => ratR.add (ratR.mul c (a1 f (p0 j) k)) (ratR.mul s (Ji (a1 f (p0 j)) k))) k
      rw [hT.ln c (a1 f (p0 j)) (fun k => ratR.mul s (Ji (a1 f (p0 j)) k)) k, t_ml hT s (Ji (a1 f (p0 j))) k, ji, tA_a1, ji_ex _ _ (tA_a1 T f (p0 j)) k]
    | some y => exact tA_a1 T f y k
  have e := q (k1' z).1 (k1' z).2
  have r : k1 ((k1' z).1, (k1' z).2) = z := k1a z
  unfold a1 at e
  rw [r] at e
  exact e

/-- the family with one more direction -/
def cU (j : Nat) (c s : Q) (U : Nat → (Sum Y Y → Q) → Sum Y Y → Q) : Nat → (Sum (Pt j × Y) (Pt j × Y) → Q) → Sum (Pt j × Y) (Pt j × Y) → Q
  | 0 => tB (Us j c s)
  | i + 1 => tA (U i)

def cR (j : Nat) (c s : Q) (R : Nat → (Sum Y Y → Q) → Sum Y Y → Q) : Nat → (Sum (Pt j × Y) (Pt j × Y) → Q) → Sum (Pt j × Y) (Pt j × Y) → Q
  | 0 => tB (Rs j c s)
  | i + 1 => tA (R i)

variable {t : (Y → Q) → Q}

/-- **one more direction** -/
theorem cons (ht : Sm t) (U R : Nat → (Sum Y Y → Q) → Sum Y Y → Q) (g : Gm t U R) (j : Nat) (c s : Q) (h1 : ratR.add (ratR.mul c c) (ratR.mul s s) = ratR.one) : Gm (sp (ps j) t) (cU j c s U) (cR j c s R) := by
  have hr := ps_sm j
  refine ⟨fun i => ?_, fun i f k => ?_, fun i i' f k => ?_⟩
  · cases i with
    | zero => exact fam ht (sm_d hr hr) (ob j c s h1) k2 k2' k2a k2b (w2 ht (sw_ps j ht))
    | succ i => exact fam hr (sm_d ht ht) (g.ob i) k1 k1' k1a k1b (w1 hr)
  · cases i with
    | zero => exact tB_j (Us j c s) (us_ln j c s) (us_j j c s) f k
    | succ i => exact tA_j (U i) (g.ob i).lT (g.ji i) f k
  · cases i with
    | zero =>
      cases i' with
      | zero => rfl
      | succ i' => exact cm_AB j c s (U i') (g.ob i').lT (g.ji i') f k
    | succ i =>
      cases i' with
      | zero => exact (cm_AB j c s (U i) (g.ob i).lT (g.ji i) f k).symm
      | succ i' => exact cm_AA (U i) (U i') (g.ob i).lT (g.ob i').lT (g.cm i i') f k
end

/-! ## the forms -/

/-- |T f − f|² -/
def Fd {Y : Type} (s : (Y → Q) → Q) (T : (Sum Y Y → Q) → Sum Y Y → Q) (f : Sum Y Y → Q) : Q :=
  sd s s (fun k => ratR.mul (ratR.add (T f k) (ratR.neg (f k))) (ratR.add (T f k) (ratR.neg (f k))))

def en {Y : Type} (s : (Y → Q) → Q) (U : Nat → (Sum Y Y → Q) → Sum Y Y → Q) (n : Nat) (f : Sum Y Y → Q) : Q := su n (fun i => Fd s (U i) f)

theorem su_0 (g : Nat → Q) : ∀ n, su (n + 1) g = ratR.add (su n (fun i => g (i + 1))) (g 0)
  | 0 => by
    show ratR.add (g 0) ratR.zero = ratR.add ratR.zero (g 0)
    lib_ring
  | n + 1 => by
    show ratR.add (g (n + 1)) (su (n + 1) g) = ratR.add (ratR.add (g (n + 1)) (su n (fun i => g (i + 1)))) (g 0)
    rw [su_0 g n]
    exact (ratR.add_assoc _ _ _).symm

theorem s_su {X : Type} {r : (X → Q) → Q} (hr : Sm r) (g : X → Nat → Q) : ∀ n, r (fun x => su n (g x)) = su n (fun i => r (fun x => g x i))
  | 0 => by
    have a := hr.ml ratR.zero (fun _ => ratR.zero)
    refine (hr.ex _ _ (fun _ => ?_)).trans (a.trans ?_)
    · show ratR.zero = ratR.mul ratR.zero ratR.zero
      lib_ring
    · show ratR.mul ratR.zero (r (fun _ => ratR.zero)) = ratR.zero
      generalize r (fun _ => ratR.zero) = z
      lib_ring
  | n + 1 => (hr.ad (fun x => g x n) (fun x => su n (g x))).trans (congrArg (ratR.add (r (fun x => g x n))) (s_su hr g n))

section
variable {Y : Type} {t : (Y → Q) → Q}

theorem fd_A {X : Type} {r : (X → Q) → Q} (hr : Sm r) (ht : Sm t) (T : (Sum Y Y → Q) → Sum Y Y → Q) (f : Sum (X × Y) (X × Y) → Q) : Fd (sp r t) (tA T) f = r (fun x => Fd t T (a1 f x)) := by
  unfold Fd
  rw [w1 hr]
  exact hr.ex _ _ (fun x => (sm_d ht ht).ex _ _ (fun k => congrArg (fun z => ratR.mul (ratR.add z (ratR.neg (a1 f x k))) (ratR.add z (ratR.neg (a1 f x k)))) (tA_a1 T f x k)))

theorem fd_B {X : Type} {r : (X → Q) → Q} (hr : Sm r) (ht : Sm t) (hw : Sw r t) (T : (Sum X X → Q) → Sum X X → Q) (f : Sum (X × Y) (X × Y) → Q) : Fd (sp r t) (tB T) f = t (fun y => Fd r T (a2 f y)) := by
  unfold Fd
  rw [w2 ht hw]
  exact ht.ex _ _ (fun y => (sm_d hr hr).ex _ _ (fun k => congrArg (fun z => ratR.mul (ratR.add z (ratR.neg (a2 f y k))) (ratR.add z (ratR.neg (a2 f y k)))) (tB_a2 T f y k)))

/-- **the form with one more direction** -/
theorem en_cons (ht : Sm t) (U : Nat → (Sum Y Y → Q) → Sum Y Y → Q) (j : Nat) (c s : Q) (n : Nat) (f : Sum (Pt j × Y) (Pt j × Y) → Q) : en (sp (ps j) t) (cU j c s U) (n + 1) f = FF (ps j) t (En j c s) (en t U n) f := by
  have hr := ps_sm j
  unfold en FF
  rw [su_0, s_su hr (fun x i => Fd t (U i) (a1 f x)) n]
  refine congr (congrArg ratR.add (ModeSum.su_ext n _ _ (fun i _ => fd_A hr ht (U i) f))) ?_
  exact (fd_B hr ht (sw_ps j ht) (Us j c s) f).trans (ht.ex _ _ (fun y => form j c s (a2 f y)))
end

theorem en_ring (j : Nat) (c s : Q) (f : Sum (Pt j) (Pt j) → Q) : en (ps j) (rU j c s) 1 f = En j c s f := by
  show ratR.add (Fd (ps j) (Us j c s) f) ratR.zero = _
  have e : Fd (ps j) (Us j c s) f = En j c s f := form j c s f
  rw [e]
  generalize En j c s f = z
  lib_ring

theorem ff_ex {X Y : Type} {r : (X → Q) → Q} (hr : Sm r) (t : (Y → Q) → Q) (E : (Sum X X → Q) → Q) (F G : (Sum Y Y → Q) → Q) (h : ∀ g, F g = G g) (f : Sum (X × Y) (X × Y) → Q) : FF r t E F f = FF r t E G f :=
  congrArg (fun z => ratR.add z (t (fun y => E (a2 f y)))) (hr.ex _ _ (fun x => h (a1 f x)))

/-! ## three and four rings -/

/-- the shifts of a slice -/
def sU (j : Nat) (w1 w2 w3 : Q × Q) := cU j w1.1 w1.2 (cU j w2.1 w2.2 (rU j w3.1 w3.2))
def sR (j : Nat) (w1 w2 w3 : Q × Q) := cR j w1.1 w1.2 (cR j w2.1 w2.2 (rR j w3.1 w3.2))

/-- **the slice** -/
theorem slice (j : Nat) (w1 w2 w3 : Q × Q) (h1 : PowTree.C1 w1) (h2 : PowTree.C1 w2) (h3 : PowTree.C1 w3) :
    Gm (sp (ps j) (sp (ps j) (ps j))) (sU j w1 w2 w3) (sR j w1 w2 w3) ∧ ∀ f, en (sp (ps j) (sp (ps j) (ps j))) (sU j w1 w2 w3) 3 f = Sl j w1 w2 w3 f := by
  have a := ps_sm j
  have b := sm_p a a
  refine ⟨cons b _ _ (cons a _ _ (ring j w3.1 w3.2 h3) j w2.1 w2.2 h2) j w1.1 w1.2 h1, fun f => ?_⟩
  refine (en_cons b _ j w1.1 w1.2 2 f).trans (ff_ex a _ _ _ _ (fun g => ?_) f)
  exact (en_cons a _ j w2.1 w2.2 1 g).trans (ff_ex a _ _ _ _ (en_ring j w3.1 w3.2) g)

/-- the shifts of a box, the time first -/
def bU (i : Nat) (w0 : Q × Q) (j : Nat) (w1 w2 w3 : Q × Q) := cU i w0.1 w0.2 (sU j w1 w2 w3)
def bR (i : Nat) (w0 : Q × Q) (j : Nat) (w1 w2 w3 : Q × Q) := cR i w0.1 w0.2 (sR j w1 w2 w3)

/-- **the box** -/
theorem box (i j : Nat) (w0 w1 w2 w3 : Q × Q) (h0 : PowTree.C1 w0) (h1 : PowTree.C1 w1) (h2 : PowTree.C1 w2) (h3 : PowTree.C1 w3) :
    Gm (sp (ps i) (sp (ps j) (sp (ps j) (ps j)))) (bU i w0 j w1 w2 w3) (bR i w0 j w1 w2 w3) ∧
    ∀ f, en (sp (ps i) (sp (ps j) (sp (ps j) (ps j)))) (bU i w0 j w1 w2 w3) 4 f = FF (ps i) (sp (ps j) (sp (ps j) (ps j))) (En i w0.1 w0.2) (Sl j w1 w2 w3) f := by
  have a := ps_sm j
  have b := sm_p a (sm_p a a)
  obtain ⟨g, e⟩ := slice j w1 w2 w3 h1 h2 h3
  exact ⟨cons b _ _ g i w0.1 w0.2 h0, fun f => (en_cons b _ i w0.1 w0.2 3 f).trans (ff_ex (ps_sm i) _ _ _ _ e f)⟩

end BoxShift
#print axioms BoxShift.ji_ex
#print axioms BoxShift.us_j
#print axioms BoxShift.ring
#print axioms BoxShift.cm_AA
#print axioms BoxShift.t_ml
#print axioms BoxShift.cb
#print axioms BoxShift.cm_AB
#print axioms BoxShift.cons
#print axioms BoxShift.su_0
#print axioms BoxShift.s_su
#print axioms BoxShift.fd_A
#print axioms BoxShift.fd_B
#print axioms BoxShift.en_cons
#print axioms BoxShift.en_ring
#print axioms BoxShift.ff_ex
#print axioms BoxShift.slice
#print axioms BoxShift.box

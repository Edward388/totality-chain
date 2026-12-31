/-
  ym/BoxAt — T45, CL1-b3 (Band0, region of BandP, step 47m-15bs): the covariant shifts of a box at a point, and the curl as in ym/TorCurl.
  A field of the box is a pair pv f z of numbers at each site z.  ym/BoxShift has the shifts U_i of the box as maps of such fields.
    At       pv (U_i f) z = r_i(z) pv f (z + i): z + i the next site, r_i(z) the twist at the end of the ring and 1 elsewhere
    at_r at_c box   the shifts of a ring, of one more direction, and **of the box** have this form
    cm fl    the steps commute, and the twists are flat: r_i(z) r_j(z + i) = r_j(z) r_i(z + j)
    sqr      the twists of the squares are the squares of the twists
    cu_at    **the curl at z is A_i(z) + r_i(z) A_j(z + i) − r_j(z) A_i(z + j) − A_j(z)**, the covariant curl of ym/TorCurl around the plaquette
    nm_at    the square of the length is the sum of the squares of the pairs
  The numbers of the sites in the lattice action are not treated here.  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.TorCurl
import ym.BoxShift
import ym.OpHodge

namespace BoxAt

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open OrthSys HalfOb RingForm RingMode AddRing RingShift BoxShift
open TorCurl (pm pa pn n2)

/-- the pair at a point -/
def pv {Z : Type} (f : Sum Z Z → Q) (z : Z) : Q × Q := (f (Sum.inl z), f (Sum.inr z))

def u1 : Q × Q := (ratR.one, ratR.zero)

theorem pm_u (a : Q × Q) : pm ratR u1 a = a := by
  apply Prod.ext <;> (dsimp only [pm, u1]; lib_ring)

theorem pm_cm (a b : Q × Q) : pm ratR a b = pm ratR b a := by
  apply Prod.ext <;> (dsimp only [pm]; lib_ring)

/-- the maps U_i are shifts with twists -/
def At {Z : Type} (U : Nat → (Sum Z Z → Q) → Sum Z Z → Q) (nx : Nat → Z → Z) (rt : Nat → Z → Q × Q) : Prop :=
  ∀ i f z, pv (U i f) z = pm ratR (rt i z) (pv f (nx i z))

/-! ## one ring -/

def ns (j : Nat) (x : Pt j) : Pt j := el (p0 j) (fun y => y) (sc j x)
def rs (j : Nat) (w : Q × Q) (x : Pt j) : Q × Q := el w (fun _ => u1) (sc j x)

def rn (j : Nat) : Nat → Pt j → Pt j
  | 0 => ns j
  | _ + 1 => fun x => x
def rr (j : Nat) (w : Q × Q) : Nat → Pt j → Q × Q
  | 0 => rs j w
  | _ + 1 => fun _ => u1

theorem us_at (j : Nat) (w : Q × Q) (f : Sum (Pt j) (Pt j) → Q) (x : Pt j) : pv (Us j w.1 w.2 f) x = pm ratR (rs j w x) (pv f (ns j x)) := by
  show ((el (ratR.add (ratR.mul w.1 (f (Sum.inl (p0 j)))) (ratR.neg (ratR.mul w.2 (f (Sum.inr (p0 j)))))) (fun y => f (Sum.inl y)) (sc j x)),
    (el (ratR.add (ratR.mul w.1 (f (Sum.inr (p0 j)))) (ratR.mul w.2 (f (Sum.inl (p0 j))))) (fun y => f (Sum.inr y)) (sc j x))) = pm ratR (el w (fun _ => u1) (sc j x)) (pv f (el (p0 j) (fun y => y) (sc j x)))
  cases sc j x with
  | none => rfl
  | some y => exact (pm_u (pv f y)).symm

theorem at_r (j : Nat) (w : Q × Q) : At (rU j w.1 w.2) (rn j) (rr j w) := fun i f x => by
  cases i with
  | zero => exact us_at j w f x
  | succ _ => exact (pm_u _).symm

/-! ## one more direction -/

section
variable {Y : Type}

def cn (j : Nat) (nx : Nat → Y → Y) : Nat → Pt j × Y → Pt j × Y
  | 0 => fun z => (ns j z.1, z.2)
  | i + 1 => fun z => (z.1, nx i z.2)
def cr (j : Nat) (w : Q × Q) (rt : Nat → Y → Q × Q) : Nat → Pt j × Y → Q × Q
  | 0 => fun z => rs j w z.1
  | i + 1 => fun z => rt i z.2

theorem at_c (j : Nat) (w : Q × Q) (U : Nat → (Sum Y Y → Q) → Sum Y Y → Q) (nx : Nat → Y → Y) (rt : Nat → Y → Q × Q) (h : At U nx rt) : At (cU j w.1 w.2 U) (cn j nx) (cr j w rt) := fun i f z => by
  obtain ⟨x, y⟩ := z
  cases i with
  | zero => exact us_at j w (a2 f y) x
  | succ i => exact h i (a1 f x) y

/-- the steps commute and the twists are flat -/
def Fl {Z : Type} (nx : Nat → Z → Z) (rt : Nat → Z → Q × Q) : Prop :=
  ∀ i j z, nx i (nx j z) = nx j (nx i z) ∧ pm ratR (rt i z) (rt j (nx i z)) = pm ratR (rt j z) (rt i (nx j z))

theorem fl_r (j : Nat) (w : Q × Q) : Fl (rn j) (rr j w) := fun a b x => by
  cases a with
  | zero =>
    cases b with
    | zero => exact ⟨rfl, rfl⟩
    | succ _ => exact ⟨rfl, pm_cm _ _⟩
  | succ _ =>
    cases b with
    | zero => exact ⟨rfl, pm_cm _ _⟩
    | succ _ => exact ⟨rfl, rfl⟩

theorem fl_c (j : Nat) (w : Q × Q) (nx : Nat → Y → Y) (rt : Nat → Y → Q × Q) (h : Fl nx rt) : Fl (cn j nx) (cr j w rt) := fun a b z => by
  cases a with
  | zero =>
    cases b with
    | zero => exact ⟨rfl, rfl⟩
    | succ _ => exact ⟨rfl, pm_cm _ _⟩
  | succ a =>
    cases b with
    | zero => exact ⟨rfl, pm_cm _ _⟩
    | succ b => exact ⟨congrArg (fun y => (z.1, y)) (h a b z.2).1, (h a b z.2).2⟩
end

theorem rs_sq (j : Nat) (v : Q × Q) (x : Pt j) : rs j (pm ratR v v) x = pm ratR (rs j v x) (rs j v x) := by
  unfold rs
  cases sc j x with
  | none => rfl
  | some _ => exact (pm_u u1).symm

theorem rr_sq (j : Nat) (v : Q × Q) (i : Nat) (x : Pt j) : rr j (pm ratR v v) i x = pm ratR (rr j v i x) (rr j v i x) := by
  cases i with
  | zero => exact rs_sq j v x
  | succ _ => exact (pm_u u1).symm

theorem cr_sq {Y : Type} (j : Nat) (v : Q × Q) (rt rt' : Nat → Y → Q × Q) (h : ∀ i y, rt' i y = pm ratR (rt i y) (rt i y)) (i : Nat) (z : Pt j × Y) :
    cr j (pm ratR v v) rt' i z = pm ratR (cr j v rt i z) (cr j v rt i z) := by
  cases i with
  | zero => exact rs_sq j v z.1
  | succ i => exact h i z.2

/-- the twists have the length 1 -/
theorem rs_1 (j : Nat) (v : Q × Q) (h : n2 ratR v = ratR.one) (x : Pt j) : n2 ratR (rs j v x) = ratR.one := by
  unfold rs
  cases sc j x with
  | none => exact h
  | some _ =>
    show ratR.add (ratR.mul ratR.one ratR.one) (ratR.mul ratR.zero ratR.zero) = ratR.one
    lib_ring

theorem rr_1 (j : Nat) (v : Q × Q) (h : n2 ratR v = ratR.one) (i : Nat) (x : Pt j) : n2 ratR (rr j v i x) = ratR.one := by
  cases i with
  | zero => exact rs_1 j v h x
  | succ _ =>
    show ratR.add (ratR.mul ratR.one ratR.one) (ratR.mul ratR.zero ratR.zero) = ratR.one
    lib_ring

theorem cr_1 {Y : Type} (j : Nat) (v : Q × Q) (h : n2 ratR v = ratR.one) (rt : Nat → Y → Q × Q) (h' : ∀ i y, n2 ratR (rt i y) = ratR.one) (i : Nat) (z : Pt j × Y) : n2 ratR (cr j v rt i z) = ratR.one := by
  cases i with
  | zero => exact rs_1 j v h z.1
  | succ i => exact h' i z.2

/-! ## the box -/

/-- the next site of the box, the time first -/
def nB (i j : Nat) : Nat → Pt i × (Pt j × (Pt j × Pt j)) → Pt i × (Pt j × (Pt j × Pt j)) := cn i (cn j (cn j (rn j)))
/-- the twists of the box -/
def tB' (i : Nat) (w0 : Q × Q) (j : Nat) (w1 w2 w3 : Q × Q) : Nat → Pt i × (Pt j × (Pt j × Pt j)) → Q × Q := cr i w0 (cr j w1 (cr j w2 (rr j w3)))

/-- **the shifts of the box** -/
theorem box (i : Nat) (w0 : Q × Q) (j : Nat) (w1 w2 w3 : Q × Q) : At (bU i w0 j w1 w2 w3) (nB i j) (tB' i w0 j w1 w2 w3) :=
  at_c i w0 _ _ _ (at_c j w1 _ _ _ (at_c j w2 _ _ _ (at_r j w3)))

theorem flat (i : Nat) (w0 : Q × Q) (j : Nat) (w1 w2 w3 : Q × Q) : Fl (nB i j) (tB' i w0 j w1 w2 w3) :=
  fl_c i w0 _ _ (fl_c j w1 _ _ (fl_c j w2 _ _ (fl_r j w3)))

theorem sqr (i : Nat) (v0 : Q × Q) (j : Nat) (v1 v2 v3 : Q × Q) : ∀ d z,
    tB' i (pm ratR v0 v0) j (pm ratR v1 v1) (pm ratR v2 v2) (pm ratR v3 v3) d z = pm ratR (tB' i v0 j v1 v2 v3 d z) (tB' i v0 j v1 v2 v3 d z) :=
  cr_sq i v0 _ _ (cr_sq j v1 _ _ (cr_sq j v2 _ _ (rr_sq j v3)))

theorem one (i : Nat) (v0 : Q × Q) (j : Nat) (v1 v2 v3 : Q × Q) (h0 : n2 ratR v0 = ratR.one) (h1 : n2 ratR v1 = ratR.one) (h2 : n2 ratR v2 = ratR.one) (h3 : n2 ratR v3 = ratR.one) :
    ∀ d z, n2 ratR (tB' i v0 j v1 v2 v3 d z) = ratR.one :=
  cr_1 i v0 h0 _ (cr_1 j v1 h1 _ (cr_1 j v2 h2 _ (rr_1 j v3 h3)))

/-! ## the curl -/

section
variable {Z : Type} (U : Nat → (Sum Z Z → Q) → Sum Z Z → Q) (nx : Nat → Z → Z) (rt : Nat → Z → Q × Q) (h : At U nx rt)

include h in
/-- **the curl at a point** -/
theorem cu_at (A : Nat → Sum Z Z → Q) (i j : Nat) (z : Z) : pv (OpHodge.cu U A i j) z =
    pa ratR (pa ratR (pv (A i) z) (pm ratR (rt i z) (pv (A j) (nx i z)))) (pn ratR (pa ratR (pm ratR (rt j z) (pv (A i) (nx j z))) (pv (A j) z))) := by
  have a := h i (A j) z
  have b := h j (A i) z
  rw [← a, ← b]
  apply Prod.ext
  · show ratR.add (ratR.add (U i (A j) (Sum.inl z)) (ratR.neg (A j (Sum.inl z)))) (ratR.neg (ratR.add (U j (A i) (Sum.inl z)) (ratR.neg (A i (Sum.inl z))))) =
      ratR.add (ratR.add (A i (Sum.inl z)) (U i (A j) (Sum.inl z))) (ratR.neg (ratR.add (U j (A i) (Sum.inl z)) (A j (Sum.inl z))))
    generalize U i (A j) (Sum.inl z) = x1
    generalize U j (A i) (Sum.inl z) = x2
    lib_ring
  · show ratR.add (ratR.add (U i (A j) (Sum.inr z)) (ratR.neg (A j (Sum.inr z)))) (ratR.neg (ratR.add (U j (A i) (Sum.inr z)) (ratR.neg (A i (Sum.inr z))))) =
      ratR.add (ratR.add (A i (Sum.inr z)) (U i (A j) (Sum.inr z))) (ratR.neg (ratR.add (U j (A i) (Sum.inr z)) (A j (Sum.inr z))))
    generalize U i (A j) (Sum.inr z) = x1
    generalize U j (A i) (Sum.inr z) = x2
    lib_ring
end

/-- **the square of the length** -/
theorem nm_at {Z : Type} {s : (Z → Q) → Q} (hs : Sm s) (f : Sum Z Z → Q) : OpHodge.nm (s := sd s s) f = s (fun z => n2 ratR (pv f z)) := (hs.ad _ _).symm

end BoxAt
#print axioms BoxAt.pm_u
#print axioms BoxAt.pm_cm
#print axioms BoxAt.us_at
#print axioms BoxAt.at_r
#print axioms BoxAt.at_c
#print axioms BoxAt.fl_r
#print axioms BoxAt.fl_c
#print axioms BoxAt.rs_sq
#print axioms BoxAt.rr_sq
#print axioms BoxAt.cr_sq
#print axioms BoxAt.rs_1
#print axioms BoxAt.rr_1
#print axioms BoxAt.cr_1
#print axioms BoxAt.box
#print axioms BoxAt.flat
#print axioms BoxAt.sqr
#print axioms BoxAt.one
#print axioms BoxAt.cu_at
#print axioms BoxAt.nm_at

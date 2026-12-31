/-
  T193 (topological), part 24. found/Top24 — midpoints and the one-layer
  step of the canonical x-data: given strictly increasing x-values f in
  (0, 1) on the positions of a level a + d + r (wires left of a box, its
  inputs, wires right of it), the next level a + c + r keeps the left and
  right values and places the c outputs by repeated midpoints between
  b (the last input, or the last left wire / a given value when there are
  no inputs) and the first right wire (or 1). The box bar runs from the
  first input (or the first midpoint) to the last output (or the last
  input). Everything stays strictly increasing in (0, 1), and the bar lies
  strictly between the left and right wires and contains the ports.

  Lean 4 core only, hand-written proofs (lib_ring for ring identities), no axioms.
-/
import found.Top23

namespace Found

namespace TP

open DetChain LibRing SD

variable {F : OF}

def two (F : OF) : F.K := F.R.add F.R.one F.R.one

theorem two_pos : F.lt F.R.zero (two F) := add_pos F F.zero_lt_one F.zero_lt_one

def mid (a b : F.K) : F.K := F.R.mul (F.R.add a b) (F.inv (two F))

theorem half_l (a b I : F.K) (h : F.R.mul (two F) I = F.R.one) :
    sub F.R (F.R.mul (F.R.add a b) I) a = F.R.mul (sub F.R b a) I :=
  calc sub F.R (F.R.mul (F.R.add a b) I) a = sub F.R (F.R.mul (F.R.add a b) I) (F.R.mul a (F.R.mul (two F) I)) := by
        rw [h]; lib_ring
    _ = F.R.mul (sub F.R b a) I := by unfold two; lib_ring

theorem half_r (a b I : F.K) (h : F.R.mul (two F) I = F.R.one) :
    sub F.R b (F.R.mul (F.R.add a b) I) = F.R.mul (sub F.R b a) I :=
  calc sub F.R b (F.R.mul (F.R.add a b) I) = sub F.R (F.R.mul b (F.R.mul (two F) I)) (F.R.mul (F.R.add a b) I) := by
        rw [h]; lib_ring
    _ = F.R.mul (sub F.R b a) I := by unfold two; lib_ring

theorem mid_in {a b : F.K} (h : F.lt a b) : F.lt a (mid a b) ∧ F.lt (mid a b) b := by
  have hi : F.R.mul (two F) (F.inv (two F)) = F.R.one := F.mul_inv _ (fun e => lt_ne F two_pos e.symm)
  have ip := inv_pos F two_pos
  have d := sub_pos F h
  exact ⟨pos_sub F (by unfold mid; rw [half_l a b _ hi]; exact F.mul_pos _ _ d ip),
    pos_sub F (by unfold mid; rw [half_r a b _ hi]; exact F.mul_pos _ _ d ip)⟩

/-- repeated midpoints from x towards y -/
def chain (x y : F.K) : Nat → F.K
  | 0 => mid x y
  | q + 1 => mid (chain x y q) y

theorem chain_in {x y : F.K} (h : F.lt x y) : (q : Nat) → F.lt x (chain x y q) ∧ F.lt (chain x y q) y
  | 0 => mid_in h
  | q + 1 => have ih := chain_in h q
    ⟨F.trans _ _ _ ih.1 (mid_in ih.2).1, (mid_in ih.2).2⟩

theorem chain_step {x y : F.K} (h : F.lt x y) (q : Nat) : F.lt (chain x y q) (chain x y (q + 1)) :=
  (mid_in (chain_in h q).2).1

theorem chain_mono {x y : F.K} (h : F.lt x y) : (q q' : Nat) → q < q' → F.lt (chain x y q) (chain x y q')
  | _, 0, h' => absurd h' (Nat.not_lt_zero _)
  | q, q' + 1, h' => match Nat.lt_or_ge q q' with
    | .inl l => F.trans _ _ _ (chain_mono h q q' l) (chain_step h q')
    | .inr g => by rw [Nat.le_antisymm (Nat.le_of_lt_succ h') g]; exact chain_step h q'

theorem chain_le {x y : F.K} (h : F.lt x y) {q q' : Nat} (hq : q ≤ q') : le F (chain x y q) (chain x y q') :=
  match Nat.lt_or_ge q q' with
  | .inl l => .inl (chain_mono h q q' l)
  | .inr g => .inr (by rw [Nat.le_antisymm hq g])

/-! ## the one-layer step -/

def lvF (f : Nat → F.K) : Nat → F.K
  | 0 => F.R.zero
  | a + 1 => f a

def rvF (f : Nat → F.K) (a d : Nat) : Nat → F.K
  | 0 => F.R.one
  | _ + 1 => f (a + d)

def bvF (f : Nat → F.K) (o : Option F.K) (a : Nat) : Nat → F.K
  | 0 => match o with
    | some v => v
    | none => lvF f a
  | d + 1 => f (a + d)

def loB (f : Nat → F.K) (o : Option F.K) (a d r : Nat) : F.K :=
  match d with
  | 0 => mid (bvF f o a 0) (rvF f a 0 r)
  | _ + 1 => f a

def hiB (f : Nat → F.K) (o : Option F.K) (a d c r : Nat) : F.K :=
  match c with
  | 0 => match d with
    | 0 => mid (bvF f o a 0) (rvF f a 0 r)
    | _ + 1 => bvF f o a d
  | c + 1 => chain (bvF f o a d) (rvF f a d r) c

def nextF (f : Nat → F.K) (o : Option F.K) (a d c r : Nat) (p : Nat) : F.K :=
  match Nat.decLt p a with
  | isTrue _ => f p
  | isFalse _ => match Nat.decLt p (a + c) with
    | isTrue _ => chain (bvF f o a d) (rvF f a d r) (p - a)
    | isFalse _ => f (p - (a + c) + (a + d))

/-- strictly increasing in (0, 1) on the first n positions -/
structure Inc (f : Nat → F.K) (n : Nat) : Prop where
  mono : ∀ p p', p < p' → p' < n → F.lt (f p) (f p')
  pos : ∀ p, p < n → F.lt F.R.zero (f p)
  lt1 : ∀ p, p < n → F.lt (f p) F.R.one

/-- the condition on a given value for a box without inputs -/
def OvOK (f : Nat → F.K) (o : Option F.K) (a d r : Nat) : Prop :=
  d = 0 → ∀ v, o = some v → le F (lvF f a) v ∧ F.lt v (rvF f a d r)

section S

variable {f : Nat → F.K} {o : Option F.K} {a d c r : Nat} (hf : Inc f (a + d + r)) (ho : OvOK f o a d r)
include hf

omit hf in
theorem nextF_L {p : Nat} (hp : p < a) : nextF f o a d c r p = f p := by
  unfold nextF
  match Nat.decLt p a with
  | isTrue _ => rfl
  | isFalse h => exact absurd hp h

omit hf in
theorem nextF_O {q : Nat} (hq : q < c) : nextF f o a d c r (a + q) = chain (bvF f o a d) (rvF f a d r) q := by
  unfold nextF
  match Nat.decLt (a + q) a with
  | isTrue h => exact absurd h (Nat.not_lt_of_le (Nat.le_add_right _ _))
  | isFalse _ =>
    match Nat.decLt (a + q) (a + c) with
    | isTrue _ => show chain _ _ (a + q - a) = _; rw [asub]
    | isFalse h => exact absurd (Nat.add_lt_add_left hq _) h

omit hf in
theorem nextF_R (r' : Nat) : nextF f o a d c r (a + c + r') = f (a + d + r') := by
  unfold nextF
  match Nat.decLt (a + c + r') a with
  | isTrue h => exact absurd h nlt3
  | isFalse _ =>
    match Nat.decLt (a + c + r') (a + c) with
    | isTrue h => exact absurd h (Nat.not_lt_of_le (Nat.le_add_right _ _))
    | isFalse _ => show f (a + c + r' - (a + c) + (a + d)) = _; rw [asub, Nat.add_comm r']

theorem le_of_mono {p p' : Nat} (hpp : p ≤ p') (hp' : p' < a + d + r) : le F (f p) (f p') :=
  match Nat.lt_or_ge p p' with
  | .inl l => .inl (hf.mono p p' l hp')
  | .inr g => .inr (by rw [Nat.le_antisymm hpp g])

/-- the left wires are at most lv -/
theorem lv_ge {p : Nat} (hp : p < a) : le F (f p) (lvF f a) :=
  match a, hp, hf with
  | a + 1, hp, hf => le_of_mono hf (Nat.le_of_lt_succ hp) (lt3 (Nat.lt_succ_self a))

theorem lv_nn : le F F.R.zero (lvF f a) :=
  match a, hf with
  | 0, _ => .inr rfl
  | a + 1, hf => .inl (hf.pos a (lt3 (Nat.lt_succ_self a)))

/-- the right wires are at least rv -/
theorem rv_le {r' : Nat} (hr : r' < r) : le F (rvF f a d r) (f (a + d + r')) :=
  match r, hr, hf with
  | _ + 1, _, hf => le_of_mono hf (Nat.le_add_right _ _) (Nat.add_lt_add_left ‹_› _)

theorem rv_le1 : le F (rvF f a d r) F.R.one :=
  match r, hf with
  | 0, _ => .inr rfl
  | _ + 1, hf => .inl (hf.lt1 _ (Nat.add_lt_add_left (Nat.zero_lt_succ _) _))

/-- the inputs are at most bv -/
theorem bv_ge {q : Nat} (hq : q < d) : le F (f (a + q)) (bvF f o a d) :=
  match d, hq, hf with
  | d + 1, hq, hf => le_of_mono hf (Nat.add_le_add_left (Nat.le_of_lt_succ hq) _)
      (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.lt_succ_self d) _) (Nat.le_add_right _ _))

include ho

theorem lv_le_bv : le F (lvF f a) (bvF f o a d) :=
  match d, ho, hf with
  | 0, ho, _ => match o, ho with
    | some v, ho => (ho rfl v rfl).1
    | none, _ => .inr rfl
  | d + 1, _, hf => match a, hf with
    | 0, hf => .inl (hf.pos _ (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_add_right _ _)))
    | a + 1, hf => .inl (hf.mono _ _ (Nat.lt_of_lt_of_le (Nat.lt_succ_self a) (Nat.le_add_right _ _))
        (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.lt_succ_self d) _) (Nat.le_add_right _ _)))

theorem bv_lt_rv : F.lt (bvF f o a d) (rvF f a d r) :=
  match d, ho, hf with
  | 0, ho, hf => match o, ho with
    | some v, ho => (ho rfl v rfl).2
    | none, _ => match a, r, hf with
      | 0, 0, _ => F.zero_lt_one
      | 0, _ + 1, hf => hf.pos _ (Nat.add_lt_add_left (Nat.zero_lt_succ _) _)
      | _ + 1, 0, hf => hf.lt1 _ (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_add_right _ _))
      | a + 1, _ + 1, hf => hf.mono _ _ (Nat.lt_succ_self a) (Nat.add_lt_add_left (Nat.zero_lt_succ _) _)
  | d + 1, _, hf => match r, hf with
    | 0, hf => hf.lt1 _ (by rw [Nat.add_zero]; exact Nat.add_lt_add_left (Nat.lt_succ_self d) _)
    | _ + 1, hf => hf.mono _ _ (Nat.add_lt_add_left (Nat.lt_succ_self d) _) (Nat.add_lt_add_left (Nat.zero_lt_succ _) _)

theorem bv_nn : le F F.R.zero (bvF f o a d) := le_trans' (lv_nn hf) (lv_le_bv hf ho)

/-- the next level is again strictly increasing in (0, 1) -/
theorem next_inc : Inc (nextF f o a d c r) (a + c + r) := by
  have blt := bv_lt_rv hf ho
  have ch := chain_in blt
  have lvb := lv_le_bv hf ho
  have r1 := rv_le1 hf
  have b0 := bv_nn hf ho
  have val : ∀ p, p < a + c + r → (p < a ∧ nextF f o a d c r p = f p) ∨
      (∃ q, q < c ∧ p = a + q ∧ nextF f o a d c r p = chain (bvF f o a d) (rvF f a d r) q) ∨
      (∃ r', r' < r ∧ p = a + c + r' ∧ nextF f o a d c r p = f (a + d + r')) := fun p hp =>
    match split3 p a c with
    | .inl h => .inl ⟨h, nextF_L h⟩
    | .inr (.inl ⟨q, hq, e⟩) => .inr (.inl ⟨q, hq, e, by rw [e]; exact nextF_O hq⟩)
    | .inr (.inr ⟨r', e⟩) => .inr (.inr ⟨r', lt_R (by rw [← e]; exact hp), e, by rw [e]; exact nextF_R r'⟩)
  refine ⟨fun p p' hpp hp' => ?_, fun p hp => ?_, fun p hp => ?_⟩
  · match val p (Nat.lt_trans hpp hp'), val p' hp' with
    | .inl ⟨h1, e1⟩, .inl ⟨h2, e2⟩ => rw [e1, e2]; exact hf.mono p p' hpp (lt3 h2)
    | .inl ⟨h1, e1⟩, .inr (.inl ⟨q, _, _, e2⟩) =>
      rw [e1, e2]; exact lt_of_le_of_lt F (le_trans' (lv_ge hf h1) lvb) (ch q).1
    | .inl ⟨h1, e1⟩, .inr (.inr ⟨r', hr, _, e2⟩) =>
      rw [e1, e2]; exact hf.mono _ _ (Nat.lt_of_lt_of_le h1 (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))
        (Nat.add_lt_add_left hr _)
    | .inr (.inl ⟨q, _, e, _⟩), .inl ⟨h2, _⟩ =>
      rw [e] at hpp; exact absurd (Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hpp) h2) (Nat.lt_irrefl _)
    | .inr (.inl ⟨q, _, e1, f1⟩), .inr (.inl ⟨q', _, e2, f2⟩) =>
      rw [f1, f2]; rw [e1, e2] at hpp; exact chain_mono blt q q' (Nat.lt_of_add_lt_add_left hpp)
    | .inr (.inl ⟨q, _, _, f1⟩), .inr (.inr ⟨r', hr, _, f2⟩) =>
      rw [f1, f2]; exact lt_of_lt_of_le F (ch q).2 (rv_le hf hr)
    | .inr (.inr ⟨r', _, e, _⟩), .inl ⟨h2, _⟩ =>
      rw [e] at hpp; exact absurd (Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)) hpp) h2) (Nat.lt_irrefl _)
    | .inr (.inr ⟨r', _, e, _⟩), .inr (.inl ⟨q, hq, e2, _⟩) =>
      rw [e, e2] at hpp
      exact absurd (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (Nat.lt_of_lt_of_le hpp (Nat.le_of_lt (Nat.add_lt_add_left hq _)))) (Nat.lt_irrefl _)
    | .inr (.inr ⟨r', _, e1, f1⟩), .inr (.inr ⟨r'', hr'', e2, f2⟩) =>
      rw [f1, f2]; rw [e1, e2] at hpp; exact hf.mono _ _ (Nat.add_lt_add_left (Nat.lt_of_add_lt_add_left hpp) _) (Nat.add_lt_add_left hr'' _)
  · match val p hp with
    | .inl ⟨h1, e1⟩ => rw [e1]; exact hf.pos p (lt3 h1)
    | .inr (.inl ⟨q, _, _, e1⟩) => rw [e1]; exact lt_of_le_of_lt F b0 (ch q).1
    | .inr (.inr ⟨r', hr, _, e1⟩) => rw [e1]; exact hf.pos _ (Nat.add_lt_add_left hr _)
  · match val p hp with
    | .inl ⟨h1, e1⟩ => rw [e1]; exact hf.lt1 p (lt3 h1)
    | .inr (.inl ⟨q, _, _, e1⟩) => rw [e1]; exact lt_of_lt_of_le F (ch q).2 r1
    | .inr (.inr ⟨r', hr, _, e1⟩) => rw [e1]; exact hf.lt1 _ (Nat.add_lt_add_left hr _)

/-! ## the bar -/

theorem bar_L {p : Nat} (hp : p < a) : F.lt (f p) (loB f o a d r) := by
  have blt := bv_lt_rv hf ho
  unfold loB
  match d, hf, blt with
  | 0, hf, blt => exact lt_of_le_of_lt F (le_trans' (lv_ge hf hp) (lv_le_bv hf ho)) (mid_in blt).1
  | _ + 1, hf, _ => exact hf.mono _ _ hp (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.succ_pos _)) (Nat.le_add_right _ _))

theorem bar_R {r' : Nat} (hr : r' < r) : F.lt (hiB f o a d c r) (f (a + d + r')) := by
  have blt := bv_lt_rv hf ho
  have rl := rv_le hf hr
  unfold hiB
  match c with
  | 0 => match d, hf, blt, rl with
    | 0, _, blt, rl => exact lt_of_lt_of_le F (mid_in blt).2 rl
    | _ + 1, _, blt, rl => exact lt_of_lt_of_le F blt rl
  | c + 1 => exact lt_of_lt_of_le F (chain_in blt c).2 rl

theorem bar_in {q : Nat} (hq : q < d) : le F (loB f o a d r) (f (a + q)) ∧ le F (f (a + q)) (hiB f o a d c r) := by
  have blt := bv_lt_rv hf ho
  have bg := bv_ge (o := o) hf hq
  refine ⟨?_, ?_⟩
  · unfold loB
    match d, hq, hf with
    | _ + 1, hq, hf =>
      show le F (f a) (f (a + q))
      exact le_of_mono hf (Nat.le_add_right _ _) (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hq _) (Nat.le_add_right _ _))
  · unfold hiB
    match c with
    | 0 => match d, hq, bg with
      | _ + 1, _, bg => exact bg
    | c + 1 => exact le_trans' bg (.inl (chain_in blt c).1)

theorem bar_out {q : Nat} (hq : q < c) :
    le F (loB f o a d r) (chain (bvF f o a d) (rvF f a d r) q) ∧ le F (chain (bvF f o a d) (rvF f a d r) q) (hiB f o a d c r) := by
  have blt := bv_lt_rv hf ho
  refine ⟨?_, ?_⟩
  · unfold loB
    match d, hf, blt with
    | 0, _, blt => exact chain_le blt (Nat.zero_le q)
    | _ + 1, hf, blt =>
      exact .inl (lt_of_le_of_lt F (bv_ge (o := o) hf (Nat.zero_lt_succ _) |> fun h => by rw [Nat.add_zero] at h; exact h) (chain_in blt q).1)
  · unfold hiB
    match c, hq with
    | c + 1, hq => exact chain_le blt (Nat.le_of_lt_succ hq)

theorem bar_lh : le F (loB f o a d r) (hiB f o a d c r) := by
  have blt := bv_lt_rv hf ho
  unfold loB hiB
  match d, c, hf, blt with
  | 0, 0, _, _ => exact .inr rfl
  | 0, c + 1, _, blt => exact chain_le blt (Nat.zero_le c)
  | d + 1, 0, hf, _ =>
    have := bv_ge (o := o) hf (Nat.zero_lt_succ d); rw [Nat.add_zero] at this; exact this
  | d + 1, c + 1, hf, blt =>
    have := bv_ge (o := o) hf (Nat.zero_lt_succ d); rw [Nat.add_zero] at this
    exact le_trans' this (.inl (chain_in blt c).1)

end S

end TP

end Found

#print axioms Found.TP.mid_in
#print axioms Found.TP.chain_mono
#print axioms Found.TP.next_inc
#print axioms Found.TP.bar_L
#print axioms Found.TP.bar_R
#print axioms Found.TP.bar_in
#print axioms Found.TP.bar_out
#print axioms Found.TP.bar_lh
#print axioms Found.TP.two_pos
#print axioms Found.TP.half_l
#print axioms Found.TP.half_r
#print axioms Found.TP.chain_in
#print axioms Found.TP.chain_step
#print axioms Found.TP.chain_le
#print axioms Found.TP.nextF_L
#print axioms Found.TP.nextF_O
#print axioms Found.TP.nextF_R
#print axioms Found.TP.le_of_mono
#print axioms Found.TP.lv_ge
#print axioms Found.TP.lv_nn
#print axioms Found.TP.rv_le
#print axioms Found.TP.rv_le1
#print axioms Found.TP.bv_ge
#print axioms Found.TP.lv_le_bv
#print axioms Found.TP.bv_lt_rv
#print axioms Found.TP.bv_nn

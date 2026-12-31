/-
  lib/acc/AccCubePoly.lean — T46 shared library (P vs NP cell 5' round 1694, route (u1') step 2). A polynomial in
  term-list form (AccCWDeg.evalP) restricted to Boolean points (b ↦ 1 or 0) has cube degree at most its total degree:
  splitting off the head variable, terms with head exponent 0 give the part Q and terms with head exponent e + 1 give
  the part R (b^(e+1) = b on {0,1}), so DegLe P n t ⇒ CDeg n t (gP P) (cube_deg). With AccCubeAF.af_cube: a
  polynomial of total degree ≤ t over any commutative ring that is nonzero at one Boolean point is nonzero at
  ≥ 2^(n − t) Boolean points (af_poly).
    bR, gP, tQ, tR, splitQ, splitR, pw_bR, term_split, gP_split, deg_splitQ, deg_splitR, splitR_zero, cube_deg, af_poly
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccCWMul
import lib.acc.AccCubeAF

namespace LibAccCubePoly
open DetChain LibRing LibAccCWMulti LibAccCWDeg LibAccCWMul LibAccCubeAF

variable {R : Type} [DecidableEq R] (K : CRing R)

def bR (b : Bool) : R := cond b K.one K.zero

/-- the polynomial at a Boolean point. -/
def gP (P : List (R × List Nat)) (xs : List Bool) : R := evalP K P (xs.map (bR K))

def tQ (t : R × List Nat) : List (R × List Nat) :=
  match t.2 with
  | [] => []
  | 0 :: es => [(t.1, es)]
  | (_ + 1) :: _ => []

def tR (t : R × List Nat) : List (R × List Nat) :=
  match t.2 with
  | [] => []
  | 0 :: _ => []
  | (_ + 1) :: es => [(t.1, es)]

def splitQ : List (R × List Nat) → List (R × List Nat)
  | [] => []
  | t :: Ps => tQ t ++ splitQ Ps

def splitR : List (R × List Nat) → List (R × List Nat)
  | [] => []
  | t :: Ps => tR t ++ splitR Ps

omit [DecidableEq R] in
theorem pw_bR (b : Bool) : ∀ e, pw K (bR K b) (e + 1) = bR K b
  | 0 => by show K.mul K.one (bR K b) = bR K b; lib_ring
  | e + 1 => by
    show K.mul (pw K (bR K b) (e + 1)) (bR K b) = bR K b
    rw [pw_bR b e]
    cases b
    · show K.mul K.zero K.zero = K.zero; lib_ring
    · show K.mul K.one K.one = K.one; lib_ring

omit [DecidableEq R] in
theorem term_split (t : R × List Nat) (b : Bool) (xs : List R) (hl : t.2 ≠ []) :
    K.mul t.1 (mono K t.2 (bR K b :: xs)) = K.add (evalP K (tQ t) xs) (K.mul (bR K b) (evalP K (tR t) xs)) := by
  obtain ⟨c, es⟩ := t
  cases es with
  | nil => exact absurd rfl hl
  | cons e es =>
    cases e with
    | zero =>
      show K.mul c (K.mul (pw K (bR K b) 0) (mono K es xs)) =
        K.add (K.add (K.mul c (mono K es xs)) K.zero) (K.mul (bR K b) K.zero)
      show K.mul c (K.mul K.one (mono K es xs)) = _
      generalize mono K es xs = m; generalize bR K b = y; lib_ring
    | succ e' =>
      show K.mul c (K.mul (pw K (bR K b) (e' + 1)) (mono K es xs)) =
        K.add K.zero (K.mul (bR K b) (K.add (K.mul c (mono K es xs)) K.zero))
      rw [pw_bR]
      generalize mono K es xs = m; generalize bR K b = y; lib_ring

omit [DecidableEq R] in
theorem evalP_split (b : Bool) (xs : List R) : ∀ P : List (R × List Nat), (∀ t, t ∈ P → t.2 ≠ []) →
    evalP K P (bR K b :: xs) = K.add (evalP K (splitQ P) xs) (K.mul (bR K b) (evalP K (splitR P) xs))
  | [], _ => by show K.zero = K.add K.zero (K.mul (bR K b) K.zero); lib_ring
  | t :: Ps, h => by
    show K.add (K.mul t.1 (mono K t.2 (bR K b :: xs))) (evalP K Ps (bR K b :: xs)) =
      K.add (evalP K (tQ t ++ splitQ Ps) xs) (K.mul (bR K b) (evalP K (tR t ++ splitR Ps) xs))
    rw [term_split K t b xs (h t (List.Mem.head _)), evalP_split b xs Ps (fun u hu => h u (List.Mem.tail _ hu)),
      evalP_app, evalP_app]
    generalize evalP K (tQ t) xs = a; generalize evalP K (tR t) xs = a'
    generalize evalP K (splitQ Ps) xs = s; generalize evalP K (splitR Ps) xs = s'
    generalize bR K b = y; lib_ring

omit [DecidableEq R] in
theorem deg_splitQ (n D : Nat) : ∀ P : List (R × List Nat), DegLe P (n + 1) D → DegLe (splitQ P) n D
  | [], _ => fun _ h => nomatch h
  | t :: Ps, h => by
    apply deg_app
    · obtain ⟨c, es⟩ := t
      have ⟨hl, hd⟩ := h (c, es) (List.Mem.head _)
      cases es with
      | nil => exact fun _ h' => nomatch h'
      | cons e es =>
        cases e with
        | zero =>
          intro u hu
          cases hu with
          | head => exact ⟨Nat.succ.inj hl, by have : esum (0 :: es) = 0 + esum es := rfl; rw [this, Nat.zero_add] at hd; exact hd⟩
          | tail _ h' => nomatch h'
        | succ e' => exact fun _ h' => nomatch h'
    · exact deg_splitQ n D Ps (fun u hu => h u (List.Mem.tail _ hu))

omit [DecidableEq R] in
theorem deg_splitR (n D : Nat) : ∀ P : List (R × List Nat), DegLe P (n + 1) (D + 1) → DegLe (splitR P) n D
  | [], _ => fun _ h => nomatch h
  | t :: Ps, h => by
    apply deg_app
    · obtain ⟨c, es⟩ := t
      have ⟨hl, hd⟩ := h (c, es) (List.Mem.head _)
      cases es with
      | nil => exact fun _ h' => nomatch h'
      | cons e es =>
        cases e with
        | zero => exact fun _ h' => nomatch h'
        | succ e' =>
          intro u hu
          cases hu with
          | head =>
            refine ⟨Nat.succ.inj hl, ?_⟩
            have hd' : e' + 1 + esum es ≤ D + 1 := hd
            rw [Nat.add_assoc, Nat.add_comm 1, ← Nat.add_assoc] at hd'
            exact Nat.le_trans (Nat.le_add_left _ e') (Nat.le_of_succ_le_succ hd')
          | tail _ h' => nomatch h'
    · exact deg_splitR n D Ps (fun u hu => h u (List.Mem.tail _ hu))

omit [DecidableEq R] in
theorem splitR_zero (n : Nat) : ∀ P : List (R × List Nat), DegLe P (n + 1) 0 → splitR P = []
  | [], _ => rfl
  | t :: Ps, h => by
    obtain ⟨c, es⟩ := t
    have ⟨_, hd⟩ := h (c, es) (List.Mem.head _)
    have hP := splitR_zero n Ps (fun u hu => h u (List.Mem.tail _ hu))
    show tR (c, es) ++ splitR Ps = []
    rw [hP]
    cases es with
    | nil => rfl
    | cons e es =>
      cases e with
      | zero => rfl
      | succ e' =>
        have : e' + 1 + esum es ≤ 0 := hd
        exact absurd (Nat.le_trans (Nat.le_add_right (e' + 1) (esum es)) this) (Nat.not_succ_le_zero e')

omit [DecidableEq R] in
theorem ne_nil_of_deg (n D : Nat) (P : List (R × List Nat)) (h : DegLe P (n + 1) D) : ∀ t, t ∈ P → t.2 ≠ [] :=
  fun t ht he => by have := (h t ht).1; rw [he] at this; exact Nat.noConfusion this

omit [DecidableEq R] in
/-- **total degree bounds cube degree.** -/
theorem cube_deg : ∀ (n D : Nat) (P : List (R × List Nat)), DegLe P n D → CDeg K n D (gP K P)
  | 0, _, _, _ => trivial
  | n + 1, D, P, h => by
    refine ⟨gP K (splitQ P), gP K (splitR P), cube_deg n D _ (deg_splitQ n D P h), ?_, ?_⟩
    · cases D with
      | zero =>
        intro xs
        show evalP K (splitR P) (xs.map (bR K)) = K.zero
        rw [splitR_zero n P h]; rfl
      | succ D' => exact cube_deg n D' _ (deg_splitR n D' P h)
    · intro xs
      have e := fun b => evalP_split K b (xs.map (bR K)) P (ne_nil_of_deg n D P h)
      refine ⟨?_, ?_⟩
      · show evalP K P (bR K false :: xs.map (bR K)) = gP K (splitQ P) xs
        rw [e false]
        show K.add (evalP K (splitQ P) (xs.map (bR K))) (K.mul K.zero (evalP K (splitR P) (xs.map (bR K)))) =
          evalP K (splitQ P) (xs.map (bR K))
        generalize evalP K (splitQ P) (xs.map (bR K)) = a
        generalize evalP K (splitR P) (xs.map (bR K)) = r; lib_ring
      · show evalP K P (bR K true :: xs.map (bR K)) = K.add (gP K (splitQ P) xs) (gP K (splitR P) xs)
        rw [e true]
        show K.add (gP K (splitQ P) xs) (K.mul K.one (gP K (splitR P) xs)) = _
        generalize gP K (splitQ P) xs = a; generalize gP K (splitR P) xs = r; lib_ring

/-- **Alon–Füredi for polynomials on {0,1}^n.** -/
theorem af_poly (n D : Nat) (P : List (R × List Nat)) (h : DegLe P n D) (hp : 0 < cnt K n (gP K P)) :
    2 ^ (n - D) ≤ cnt K n (gP K P) :=
  af_cube K n D (gP K P) (cube_deg K n D P h) hp

end LibAccCubePoly

#print axioms LibAccCubePoly.pw_bR
#print axioms LibAccCubePoly.term_split
#print axioms LibAccCubePoly.evalP_split
#print axioms LibAccCubePoly.deg_splitQ
#print axioms LibAccCubePoly.deg_splitR
#print axioms LibAccCubePoly.splitR_zero
#print axioms LibAccCubePoly.ne_nil_of_deg
#print axioms LibAccCubePoly.cube_deg
#print axioms LibAccCubePoly.af_poly

/-
  stmt/clay/SimpleSU2 — T45C-b4: the Lie algebra T of SU(2) is simple in the form of stmt/clay/GaugeGrp
  (SimpleT SU2: not abelian, every non-zero element generates T as an ideal, centroid Q).
  Method: every element of T is X(a, b, c) = [[i a, b + i c], [-b + i c, -i a]] on the 2 x 2 block (Co), with
  [X(a,b,c), X(a',b',c')] = X(2(bc'-cb'), 2(ca'-ac'), 2(ab'-ba')) (co_br); with e1, e2, e3 the basis,
  4X + [e1,[e1,X]] = X(4a, 0, 0) (and cyclically) gives a multiple of a basis vector in the ideal of X, the
  brackets with e1, e2, e3 give the others; for the centroid, phi(e1) commutes with e1, hence is p e1, and
  phi(e2), phi(e3) follow from [e3, e1] = 2 e2, [e1, e2] = 2 e3.  Lean 4 core only, no axioms.
-/
import stmt.clay.TanSU2
import stmt.clay.PowSU2
import stmt.clay.AltFact

namespace Open.YangMillsC.SimpleSU2

open LibRat Open.YangMills Open.YangMillsC Open.YangMillsC.TanSU2 Open.YangMillsC.PowSU2 LibRing

/-- M is X(a, b, c) on the 2 x 2 block -/
structure Co (M : LM) (a b c : Q) : Prop where
  e : Ent M
  ha : (M 0 0).2 = a
  hb : (M 0 1).1 = b
  hc : (M 0 1).2 = c

section ents
variable {A : LM} {a b c : Q}
theorem e00r (h : Co A a b c) : (A 0 0).1 = ratR.zero := h.e.r00
theorem e00i (h : Co A a b c) : (A 0 0).2 = a := h.ha
theorem e01r (h : Co A a b c) : (A 0 1).1 = b := h.hb
theorem e01i (h : Co A a b c) : (A 0 1).2 = c := h.hc
theorem e10r (h : Co A a b c) : (A 1 0).1 = ratR.neg b := by rw [h.e.r10, h.hb]
theorem e10i (h : Co A a b c) : (A 1 0).2 = c := by rw [h.e.i10, h.hc]
theorem e11r (h : Co A a b c) : (A 1 1).1 = ratR.zero := h.e.r11
theorem e11i (h : Co A a b c) : (A 1 1).2 = ratR.neg a := by rw [h.e.i11, h.ha]
end ents

theorem mul_re (A B : LM) (i j : Nat) : (lmMul 2 A B i j).1 = ratR.add (ratR.add ratR.zero
    (ratR.add (ratR.mul (A i 0).1 (B 0 j).1) (ratR.neg (ratR.mul (A i 0).2 (B 0 j).2))))
    (ratR.add (ratR.mul (A i 1).1 (B 1 j).1) (ratR.neg (ratR.mul (A i 1).2 (B 1 j).2))) := rfl
theorem mul_im (A B : LM) (i j : Nat) : (lmMul 2 A B i j).2 = ratR.add (ratR.add ratR.zero
    (ratR.add (ratR.mul (A i 0).1 (B 0 j).2) (ratR.mul (A i 0).2 (B 0 j).1)))
    (ratR.add (ratR.mul (A i 1).1 (B 1 j).2) (ratR.mul (A i 1).2 (B 1 j).1)) := rfl
theorem br_re (A B : LM) (i j : Nat) :
    (lmBr 2 A B i j).1 = ratR.add (lmMul 2 A B i j).1 (ratR.mul (ratR.neg ratR.one) (lmMul 2 B A i j).1) := rfl
theorem br_im (A B : LM) (i j : Nat) :
    (lmBr 2 A B i j).2 = ratR.add (lmMul 2 A B i j).2 (ratR.mul (ratR.neg ratR.one) (lmMul 2 B A i j).2) := rfl
theorem add_re (A B : LM) (i j : Nat) : (lmAdd A B i j).1 = ratR.add (A i j).1 (B i j).1 := rfl
theorem add_im (A B : LM) (i j : Nat) : (lmAdd A B i j).2 = ratR.add (A i j).2 (B i j).2 := rfl
theorem sc_re (k : Q) (A : LM) (i j : Nat) : (lmScale k A i j).1 = ratR.mul k (A i j).1 := rfl
theorem sc_im (k : Q) (A : LM) (i j : Nat) : (lmScale k A i j).2 = ratR.mul k (A i j).2 := rfl

/-! ## coordinates of brackets, sums and multiples -/

theorem co_br {A B : LM} {a b c a' b' c' : Q} (hA : Co A a b c) (hB : Co B a' b' c') :
    Co (lmBr 2 A B) (ratR.mul (ratR.add ratR.one ratR.one) (ratR.add (ratR.mul b c') (ratR.neg (ratR.mul c b')))) (ratR.mul (ratR.add ratR.one ratR.one) (ratR.add (ratR.mul c a') (ratR.neg (ratR.mul a c')))) (ratR.mul (ratR.add ratR.one ratR.one) (ratR.add (ratR.mul a b') (ratR.neg (ratR.mul b a')))) := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  all_goals (
    repeat rw [br_re]
    repeat rw [br_im]
    repeat rw [mul_re]
    repeat rw [mul_im]
    try rw [e00r hA]
    try rw [e00i hA]
    try rw [e01r hA]
    try rw [e01i hA]
    try rw [e10r hA]
    try rw [e10i hA]
    try rw [e11r hA]
    try rw [e11i hA]
    try rw [e00r hB]
    try rw [e00i hB]
    try rw [e01r hB]
    try rw [e01i hB]
    try rw [e10r hB]
    try rw [e10i hB]
    try rw [e11r hB]
    try rw [e11i hB]
    all_goals lib_ring)

theorem co_add {A B : LM} {a b c a' b' c' : Q} (hA : Co A a b c) (hB : Co B a' b' c') :
    Co (lmAdd A B) (ratR.add a a') (ratR.add b b') (ratR.add c c') := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  all_goals (
    repeat rw [add_re]
    repeat rw [add_im]
    try rw [e00r hA]
    try rw [e00i hA]
    try rw [e01r hA]
    try rw [e01i hA]
    try rw [e10r hA]
    try rw [e10i hA]
    try rw [e11r hA]
    try rw [e11i hA]
    try rw [e00r hB]
    try rw [e00i hB]
    try rw [e01r hB]
    try rw [e01i hB]
    try rw [e10r hB]
    try rw [e10i hB]
    try rw [e11r hB]
    try rw [e11i hB]
    all_goals lib_ring)

theorem co_scale (k : Q) {A : LM} {a b c : Q} (hA : Co A a b c) :
    Co (lmScale k A) (ratR.mul k a) (ratR.mul k b) (ratR.mul k c) := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  all_goals (
    repeat rw [sc_re]
    repeat rw [sc_im]
    try rw [e00r hA]
    try rw [e00i hA]
    try rw [e01r hA]
    try rw [e01i hA]
    try rw [e10r hA]
    try rw [e10i hA]
    try rw [e11r hA]
    try rw [e11i hA]
    all_goals lib_ring)

/-! ## basic facts -/

local notation "qtwo" => ratR.add ratR.one ratR.one
local notation "qfour" => ratR.add (ratR.add ratR.one ratR.one) (ratR.add ratR.one ratR.one)

theorem co_rw {M : LM} {a b c a' b' c' : Q} (h : Co M a b c) (ea : a = a') (eb : b = b') (ec : c = c') :
    Co M a' b' c' := ⟨h.e, h.ha.trans ea, h.hb.trans eb, h.hc.trans ec⟩

theorem co_uniq {M : LM} {a b c a' b' c' : Q} (h1 : Co M a b c) (h2 : Co M a' b' c') :
    a = a' ∧ b = b' ∧ c = c' := ⟨h1.ha.symm.trans h2.ha, h1.hb.symm.trans h2.hb, h1.hc.symm.trans h2.hc⟩

/-- coordinates pass along equality of the blocks -/
theorem co_eq {M M' : LM} {a b c : Q} (h : lmEq 2 M M') (h' : Co M' a b c) : Co M a b c :=
  have q00 : M 0 0 = M' 0 0 := h 0 0 l0 l0
  have q01 : M 0 1 = M' 0 1 := h 0 1 l0 l1
  have q10 : M 1 0 = M' 1 0 := h 1 0 l1 l0
  have q11 : M 1 1 = M' 1 1 := h 1 1 l1 l1
  { e := { r00 := by rw [q00]; exact h'.e.r00
           r11 := by rw [q11]; exact h'.e.r11
           r10 := by rw [q10, q01]; exact h'.e.r10
           i10 := by rw [q10, q01]; exact h'.e.i10
           i11 := by rw [q11, q00]; exact h'.e.i11 }
    ha := by rw [q00]; exact h'.ha
    hb := by rw [q01]; exact h'.hb
    hc := by rw [q01]; exact h'.hc }

theorem pr_eq (x y : Q × Q) (h1 : x.1 = y.1) (h2 : x.2 = y.2) : x = y := by
  cases x with
  | mk x1 x2 =>
    cases y with
    | mk y1 y2 =>
      have h1' : x1 = y1 := h1
      have h2' : x2 = y2 := h2
      rw [h1', h2']

/-- equal coordinates give equal blocks -/
theorem eq_co {M M' : LM} {a b c : Q} (h : Co M a b c) (h' : Co M' a b c) : lmEq 2 M M' := by
  intro i j hi hj
  cases lt2 i hi with
  | inl hi0 =>
    subst hi0
    cases lt2 j hj with
    | inl hj0 => subst hj0; exact pr_eq _ _ ((e00r h).trans (e00r h').symm) ((e00i h).trans (e00i h').symm)
    | inr hj1 => subst hj1; exact pr_eq _ _ ((e01r h).trans (e01r h').symm) ((e01i h).trans (e01i h').symm)
  | inr hi1 =>
    subst hi1
    cases lt2 j hj with
    | inl hj0 => subst hj0; exact pr_eq _ _ ((e10r h).trans (e10r h').symm) ((e10i h).trans (e10i h').symm)
    | inr hj1 => subst hj1; exact pr_eq _ _ ((e11r h).trans (e11r h').symm) ((e11i h).trans (e11i h').symm)

theorem lmEq_trans {A B C : LM} (h1 : lmEq 2 A B) (h2 : lmEq 2 B C) : lmEq 2 A C :=
  fun i j hi hj => (h1 i j hi hj).trans (h2 i j hi hj)

/-- elements of T have coordinates, and matrices with coordinates are in T -/
theorem co_inT {X : LM} (h : InT SU2 X) : Co X (X 0 0).2 (X 0 1).1 (X 0 1).2 :=
  have p := (inT_su2 X).1 h
  ⟨ent_of X p.1 p.2, rfl, rfl, rfl⟩

theorem inT_co {X : LM} {a b c : Q} (h : Co X a b c) : InT SU2 X := by
  apply (inT_su2 X).2
  constructor
  · intro i j hi hj
    cases lt2 i hi with
    | inl hi0 =>
      subst hi0
      cases lt2 j hj with
      | inl hj0 =>
        subst hj0
        refine ⟨?_, rfl⟩
        show (X 0 0).1 = ratR.neg (X 0 0).1
        rw [e00r h]; lib_ring
      | inr hj1 => subst hj1; exact ⟨h.e.r10, h.e.i10⟩
    | inr hi1 =>
      subst hi1
      cases lt2 j hj with
      | inl hj0 =>
        subst hj0
        refine ⟨?_, h.e.i10.symm⟩
        show (X 0 1).1 = ratR.neg (X 1 0).1
        rw [h.e.r10]; lib_ring
      | inr hj1 =>
        subst hj1
        refine ⟨?_, rfl⟩
        show (X 1 1).1 = ratR.neg (X 1 1).1
        rw [e11r h]; lib_ring
  · rw [h.e.i11]; lib_ring

/-- the matrix X(a, b, c) -/
def xm (a b c : Q) : LM := fun i j =>
  cond (Nat.beq i 0) (cond (Nat.beq j 0) (ratR.zero, a) (b, c))
    (cond (Nat.beq j 0) (ratR.neg b, c) (ratR.zero, ratR.neg a))

theorem co_xm (a b c : Q) : Co (xm a b c) a b c := ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩

theorem co_zero : Co lmZero ratR.zero ratR.zero ratR.zero :=
  ⟨⟨rfl, rfl, by show ratR.zero = ratR.neg ratR.zero; lib_ring, rfl,
    by show ratR.zero = ratR.neg ratR.zero; lib_ring⟩, rfl, rfl, rfl⟩

def e1 : LM := xm ratR.one ratR.zero ratR.zero
def e2 : LM := xm ratR.zero ratR.one ratR.zero
def e3 : LM := xm ratR.zero ratR.zero ratR.one

theorem in1 : InT SU2 e1 := inT_co (co_xm _ _ _)
theorem in2 : InT SU2 e2 := inT_co (co_xm _ _ _)
theorem in3 : InT SU2 e3 := inT_co (co_xm _ _ _)

theorem two_ne : (qtwo : Q) ≠ zeroQ := fun h => absurd (congrArg Q.num h) (by decide)
theorem ntwo_ne : ratR.neg qtwo ≠ zeroQ := fun h => absurd (congrArg Q.num h) (by decide)
theorem four_ne : (qfour : Q) ≠ zeroQ := fun h => absurd (congrArg Q.num h) (by decide)

/-- cancel the factor 2 -/
theorem canc (x : Q) (h : ratR.mul qtwo x = ratR.zero) : x = ratR.zero := by
  cases rat_noZD _ _ h with
  | inl h1 => exact absurd h1 two_ne
  | inr h2 => exact h2

theorem ne_dec (x : Q) : x = ratR.zero ∨ x ≠ zeroQ := by
  cases Int.decEq x.num 0 with
  | isTrue h => exact Or.inl (zero_eq x h)
  | isFalse h => exact Or.inr (fun e => h (num_eq_zero_of x e))

/-! ## not abelian -/

theorem nonab : ∃ X Y, InT SU2 X ∧ InT SU2 Y ∧ ¬ lmEq SU2.N (lmBr SU2.N X Y) lmZero := by
  refine ⟨e1, e2, in1, in2, fun h => ?_⟩
  have cb := co_br (co_xm ratR.one ratR.zero ratR.zero) (co_xm ratR.zero ratR.one ratR.zero)
  have c0 := co_eq h co_zero
  have u := (co_uniq cb c0).2.2
  apply two_ne
  calc (qtwo : Q) = _ := by lib_ring
    _ = ratR.zero := u

/-! ## every non-zero element generates T -/

/-- three multiples of the basis vectors in the ideal give everything -/
theorem span (X M1 M2 M3 : LM) (k1 k2 k3 : Q) (h1 : InIdeal SU2 X M1) (h2 : InIdeal SU2 X M2)
    (h3 : InIdeal SU2 X M3) (c1 : Co M1 k1 ratR.zero ratR.zero) (c2 : Co M2 ratR.zero k2 ratR.zero)
    (c3 : Co M3 ratR.zero ratR.zero k3) (n1 : k1 ≠ zeroQ) (n2 : k2 ≠ zeroQ) (n3 : k3 ≠ zeroQ)
    (Y : LM) (hY : InT SU2 Y) : InIdeal SU2 X Y := by
  have cy := co_inT hY
  have i1 := AltFact.inv_r k1 n1
  have i2 := AltFact.inv_r k2 n2
  have i3 := AltFact.inv_r k3 n3
  have hW := InIdeal.add _ _
    (InIdeal.add _ _ (InIdeal.scale (ratR.mul (Y 0 0).2 (invQ k1)) M1 h1)
      (InIdeal.scale (ratR.mul (Y 0 1).1 (invQ k2)) M2 h2))
    (InIdeal.scale (ratR.mul (Y 0 1).2 (invQ k3)) M3 h3)
  have cW := co_add (co_add (co_scale (ratR.mul (Y 0 0).2 (invQ k1)) c1)
    (co_scale (ratR.mul (Y 0 1).1 (invQ k2)) c2)) (co_scale (ratR.mul (Y 0 1).2 (invQ k3)) c3)
  have cW' := co_rw cW
    (calc _ = ratR.mul (Y 0 0).2 (ratR.mul k1 (invQ k1)) := by lib_ring
      _ = (Y 0 0).2 := by rw [i1]; lib_ring)
    (calc _ = ratR.mul (Y 0 1).1 (ratR.mul k2 (invQ k2)) := by lib_ring
      _ = (Y 0 1).1 := by rw [i2]; lib_ring)
    (calc _ = ratR.mul (Y 0 1).2 (ratR.mul k3 (invQ k3)) := by lib_ring
      _ = (Y 0 1).2 := by rw [i3]; lib_ring)
  exact InIdeal.congr _ _ (eq_co cW' cy) hW

/-- a non-zero multiple of e1 in the ideal gives everything -/
theorem from1 (X M : LM) (k : Q) (h : InIdeal SU2 X M) (c : Co M k ratR.zero ratR.zero) (n : k ≠ zeroQ)
    (Y : LM) (hY : InT SU2 Y) : InIdeal SU2 X Y := by
  have h2 : InIdeal SU2 X (lmBr 2 e3 M) := InIdeal.br e3 M in3 h
  have c2 := co_rw (co_br (co_xm ratR.zero ratR.zero ratR.one) c)
    (show _ = ratR.zero by lib_ring) (show _ = ratR.mul qtwo k by lib_ring) (show _ = ratR.zero by lib_ring)
  have h3 : InIdeal SU2 X (lmBr 2 e1 (lmBr 2 e3 M)) := InIdeal.br e1 _ in1 h2
  have c3 := co_rw (co_br (co_xm ratR.one ratR.zero ratR.zero) c2)
    (show _ = ratR.zero by lib_ring) (show _ = ratR.zero by lib_ring) (show _ = ratR.mul qfour k by lib_ring)
  exact span X M _ _ k _ _ h h2 h3 c c2 c3 n (AltFact.mul_ne _ _ two_ne n) (AltFact.mul_ne _ _ four_ne n) Y hY

theorem gen (X : LM) (hX : InT SU2 X) (hne : ¬ lmEq SU2.N X lmZero) (Y : LM) (hY : InT SU2 Y) :
    InIdeal SU2 X Y := by
  have cx := co_inT hX
  have b0 : InIdeal SU2 X X := InIdeal.base
  cases ne_dec (X 0 0).2 with
  | inr na =>
    have hP := InIdeal.add _ _ (InIdeal.scale qfour X b0) (InIdeal.br e1 _ in1 (InIdeal.br e1 X in1 b0))
    have cP := co_rw (co_add (co_scale qfour cx) (co_br (co_xm ratR.one ratR.zero ratR.zero)
      (co_br (co_xm ratR.one ratR.zero ratR.zero) cx)))
      (show _ = ratR.mul qfour (X 0 0).2 by lib_ring) (show _ = ratR.zero by lib_ring) (show _ = ratR.zero by lib_ring)
    exact from1 X _ _ hP cP (AltFact.mul_ne _ _ four_ne na) Y hY
  | inl za =>
    cases ne_dec (X 0 1).1 with
    | inr nb =>
      have hP := InIdeal.add _ _ (InIdeal.scale qfour X b0) (InIdeal.br e2 _ in2 (InIdeal.br e2 X in2 b0))
      have cP := co_rw (co_add (co_scale qfour cx) (co_br (co_xm ratR.zero ratR.one ratR.zero)
        (co_br (co_xm ratR.zero ratR.one ratR.zero) cx)))
        (show _ = ratR.zero by lib_ring) (show _ = ratR.mul qfour (X 0 1).1 by lib_ring) (show _ = ratR.zero by lib_ring)
      have hQ := InIdeal.br e3 _ in3 hP
      have cQ := co_rw (co_br (co_xm ratR.zero ratR.zero ratR.one) cP)
        (show _ = ratR.mul (ratR.neg qtwo) (ratR.mul qfour (X 0 1).1) by lib_ring)
        (show _ = ratR.zero by lib_ring) (show _ = ratR.zero by lib_ring)
      exact from1 X _ _ hQ cQ (AltFact.mul_ne _ _ ntwo_ne (AltFact.mul_ne _ _ four_ne nb)) Y hY
    | inl zb =>
      cases ne_dec (X 0 1).2 with
      | inr nc =>
        have hP := InIdeal.add _ _ (InIdeal.scale qfour X b0) (InIdeal.br e3 _ in3 (InIdeal.br e3 X in3 b0))
        have cP := co_rw (co_add (co_scale qfour cx) (co_br (co_xm ratR.zero ratR.zero ratR.one)
          (co_br (co_xm ratR.zero ratR.zero ratR.one) cx)))
          (show _ = ratR.zero by lib_ring) (show _ = ratR.zero by lib_ring) (show _ = ratR.mul qfour (X 0 1).2 by lib_ring)
        have hQ := InIdeal.br e2 _ in2 hP
        have cQ := co_rw (co_br (co_xm ratR.zero ratR.one ratR.zero) cP)
          (show _ = ratR.mul qtwo (ratR.mul qfour (X 0 1).2) by lib_ring)
          (show _ = ratR.zero by lib_ring) (show _ = ratR.zero by lib_ring)
        exact from1 X _ _ hQ cQ (AltFact.mul_ne _ _ two_ne (AltFact.mul_ne _ _ four_ne nc)) Y hY
      | inl zc =>
        exact absurd (eq_co (co_rw cx za zb zc) co_zero) hne

/-! ## the centroid is Q -/

theorem centroid (φ : LM → LM)
    (hc : ∀ X Y, InT SU2 X → lmEq SU2.N X Y → lmEq SU2.N (φ X) (φ Y))
    (hT : ∀ X, InT SU2 X → InT SU2 (φ X))
    (hadd : ∀ X Y, InT SU2 X → InT SU2 Y → lmEq SU2.N (φ (lmAdd X Y)) (lmAdd (φ X) (φ Y)))
    (hsc : ∀ c X, InT SU2 X → lmEq SU2.N (φ (lmScale c X)) (lmScale c (φ X)))
    (hbr : ∀ Z X, InT SU2 Z → InT SU2 X → lmEq SU2.N (φ (lmBr SU2.N Z X)) (lmBr SU2.N Z (φ X))) :
    ∃ c : Q, ∀ X, InT SU2 X → lmEq SU2.N (φ X) (lmScale c X) := by
  -- φ e1 = p e1
  have f1 := co_inT (hT e1 in1)
  have z11 := co_rw (co_br (co_xm ratR.one ratR.zero ratR.zero) (co_xm ratR.one ratR.zero ratR.zero))
    (show _ = ratR.zero by lib_ring) (show _ = ratR.zero by lib_ring) (show _ = ratR.zero by lib_ring)
  have s0 := co_rw (co_scale ratR.zero (co_xm ratR.one ratR.zero ratR.zero))
    (show _ = ratR.zero by lib_ring) (show _ = ratR.zero by lib_ring) (show _ = ratR.zero by lib_ring)
  have phz : Co (φ (lmBr 2 e1 e1)) ratR.zero ratR.zero ratR.zero :=
    co_eq (lmEq_trans (hc _ _ (inT_co z11) (eq_co z11 s0)) (hsc ratR.zero e1 in1))
      (co_rw (co_scale ratR.zero f1) (show _ = ratR.zero by lib_ring) (show _ = ratR.zero by lib_ring)
        (show _ = ratR.zero by lib_ring))
  have pb := co_eq (hbr e1 e1 in1 in1) (co_br (co_xm ratR.one ratR.zero ratR.zero) f1)
  have u1 := co_uniq pb phz
  have r0 : (φ e1 0 1).2 = ratR.zero := by
    have := canc (ratR.neg (φ e1 0 1).2) ((show _ = _ by lib_ring).trans u1.2.1)
    calc (φ e1 0 1).2 = ratR.neg (ratR.neg (φ e1 0 1).2) := by lib_ring
      _ = ratR.neg ratR.zero := by rw [this]
      _ = ratR.zero := by lib_ring
  have q0 : (φ e1 0 1).1 = ratR.zero := canc _ ((show _ = _ by lib_ring).trans u1.2.2)
  have g1 : Co (φ e1) (φ e1 0 0).2 ratR.zero ratR.zero := co_rw f1 rfl q0 r0
  -- φ e2 = p e2
  have f2 := co_inT (hT e2 in2)
  have c31 := co_rw (co_br (co_xm ratR.zero ratR.zero ratR.one) (co_xm ratR.one ratR.zero ratR.zero))
    (show _ = ratR.zero by lib_ring) (show _ = qtwo by lib_ring) (show _ = ratR.zero by lib_ring)
  have s2 := co_rw (co_scale qtwo (co_xm ratR.zero ratR.one ratR.zero))
    (show _ = ratR.zero by lib_ring) (show _ = qtwo by lib_ring) (show _ = ratR.zero by lib_ring)
  have pa := co_eq (hbr e3 e1 in3 in1) (co_br (co_xm ratR.zero ratR.zero ratR.one) g1)
  have pc := co_eq (lmEq_trans (hc _ _ (inT_co c31) (eq_co c31 s2)) (hsc qtwo e2 in2)) (co_scale qtwo f2)
  have u2 := co_uniq pa pc
  have a2 : (φ e2 0 0).2 = ratR.zero := canc _ (u2.1.symm.trans (show _ = ratR.zero by lib_ring))
  have c2' : (φ e2 0 1).2 = ratR.zero := canc _ (u2.2.2.symm.trans (show _ = ratR.zero by lib_ring))
  have b2 : (φ e2 0 1).1 = (φ e1 0 0).2 := by
    have := canc (ratR.add (φ e2 0 1).1 (ratR.neg (φ e1 0 0).2))
      ((show _ = ratR.add (ratR.mul qtwo (φ e2 0 1).1) (ratR.neg (ratR.mul qtwo (φ e1 0 0).2)) by lib_ring).trans
        (by rw [← u2.2.1]; lib_ring))
    calc (φ e2 0 1).1 = ratR.add (ratR.add (φ e2 0 1).1 (ratR.neg (φ e1 0 0).2)) (φ e1 0 0).2 := by lib_ring
      _ = ratR.add ratR.zero (φ e1 0 0).2 := by rw [this]
      _ = (φ e1 0 0).2 := by lib_ring
  have g2 : Co (φ e2) ratR.zero (φ e1 0 0).2 ratR.zero := co_rw f2 a2 b2 c2'
  -- φ e3 = p e3
  have f3 := co_inT (hT e3 in3)
  have c12 := co_rw (co_br (co_xm ratR.one ratR.zero ratR.zero) (co_xm ratR.zero ratR.one ratR.zero))
    (show _ = ratR.zero by lib_ring) (show _ = ratR.zero by lib_ring) (show _ = qtwo by lib_ring)
  have s3 := co_rw (co_scale qtwo (co_xm ratR.zero ratR.zero ratR.one))
    (show _ = ratR.zero by lib_ring) (show _ = ratR.zero by lib_ring) (show _ = qtwo by lib_ring)
  have pa3 := co_eq (hbr e1 e2 in1 in2) (co_br (co_xm ratR.one ratR.zero ratR.zero) g2)
  have pc3 := co_eq (lmEq_trans (hc _ _ (inT_co c12) (eq_co c12 s3)) (hsc qtwo e3 in3)) (co_scale qtwo f3)
  have u3 := co_uniq pa3 pc3
  have a3 : (φ e3 0 0).2 = ratR.zero := canc _ (u3.1.symm.trans (show _ = ratR.zero by lib_ring))
  have b3 : (φ e3 0 1).1 = ratR.zero := canc _ (u3.2.1.symm.trans (show _ = ratR.zero by lib_ring))
  have c3' : (φ e3 0 1).2 = (φ e1 0 0).2 := by
    have := canc (ratR.add (φ e3 0 1).2 (ratR.neg (φ e1 0 0).2))
      ((show _ = ratR.add (ratR.mul qtwo (φ e3 0 1).2) (ratR.neg (ratR.mul qtwo (φ e1 0 0).2)) by lib_ring).trans
        (by rw [← u3.2.2]; lib_ring))
    calc (φ e3 0 1).2 = ratR.add (ratR.add (φ e3 0 1).2 (ratR.neg (φ e1 0 0).2)) (φ e1 0 0).2 := by lib_ring
      _ = ratR.add ratR.zero (φ e1 0 0).2 := by rw [this]
      _ = (φ e1 0 0).2 := by lib_ring
  have g3 : Co (φ e3) ratR.zero ratR.zero (φ e1 0 0).2 := co_rw f3 a3 b3 c3'
  -- every X
  refine ⟨(φ e1 0 0).2, fun X hX => ?_⟩
  have cx := co_inT hX
  have sA := co_xm ratR.one ratR.zero ratR.zero
  have sB := co_xm ratR.zero ratR.one ratR.zero
  have sC := co_xm ratR.zero ratR.zero ratR.one
  have cA := co_scale (X 0 0).2 sA
  have cB := co_scale (X 0 1).1 sB
  have cC := co_scale (X 0 1).2 sC
  have cAB := co_add cA cB
  have cW := co_rw (co_add cAB cC) (show _ = (X 0 0).2 by lib_ring) (show _ = (X 0 1).1 by lib_ring)
    (show _ = (X 0 1).2 by lib_ring)
  have pA := co_eq (hsc (X 0 0).2 e1 in1) (co_scale (X 0 0).2 g1)
  have pB := co_eq (hsc (X 0 1).1 e2 in2) (co_scale (X 0 1).1 g2)
  have pC := co_eq (hsc (X 0 1).2 e3 in3) (co_scale (X 0 1).2 g3)
  have pAB := co_eq (hadd _ _ (inT_co cA) (inT_co cB)) (co_add pA pB)
  have pW := co_eq (hadd _ _ (inT_co cAB) (inT_co cC)) (co_add pAB pC)
  have pX := co_eq (hc X _ hX (eq_co cx cW)) pW
  have sX := co_scale (φ e1 0 0).2 cx
  exact eq_co (co_rw pX (show _ = ratR.mul (φ e1 0 0).2 (X 0 0).2 by lib_ring)
    (show _ = ratR.mul (φ e1 0 0).2 (X 0 1).1 by lib_ring) (show _ = ratR.mul (φ e1 0 0).2 (X 0 1).2 by lib_ring)) sX

/-- **T45C-b4: the Lie algebra of SU(2) is simple** -/
theorem simple_su2 : SimpleT SU2 := ⟨nonab, gen, centroid⟩

end Open.YangMillsC.SimpleSU2

#print axioms Open.YangMillsC.SimpleSU2.e00r
#print axioms Open.YangMillsC.SimpleSU2.e00i
#print axioms Open.YangMillsC.SimpleSU2.e01r
#print axioms Open.YangMillsC.SimpleSU2.e01i
#print axioms Open.YangMillsC.SimpleSU2.e10r
#print axioms Open.YangMillsC.SimpleSU2.e10i
#print axioms Open.YangMillsC.SimpleSU2.e11r
#print axioms Open.YangMillsC.SimpleSU2.e11i
#print axioms Open.YangMillsC.SimpleSU2.mul_re
#print axioms Open.YangMillsC.SimpleSU2.mul_im
#print axioms Open.YangMillsC.SimpleSU2.br_re
#print axioms Open.YangMillsC.SimpleSU2.br_im
#print axioms Open.YangMillsC.SimpleSU2.add_re
#print axioms Open.YangMillsC.SimpleSU2.add_im
#print axioms Open.YangMillsC.SimpleSU2.sc_re
#print axioms Open.YangMillsC.SimpleSU2.sc_im
#print axioms Open.YangMillsC.SimpleSU2.co_br
#print axioms Open.YangMillsC.SimpleSU2.co_add
#print axioms Open.YangMillsC.SimpleSU2.co_scale
#print axioms Open.YangMillsC.SimpleSU2.co_rw
#print axioms Open.YangMillsC.SimpleSU2.co_uniq
#print axioms Open.YangMillsC.SimpleSU2.co_eq
#print axioms Open.YangMillsC.SimpleSU2.pr_eq
#print axioms Open.YangMillsC.SimpleSU2.eq_co
#print axioms Open.YangMillsC.SimpleSU2.lmEq_trans
#print axioms Open.YangMillsC.SimpleSU2.co_inT
#print axioms Open.YangMillsC.SimpleSU2.inT_co
#print axioms Open.YangMillsC.SimpleSU2.co_xm
#print axioms Open.YangMillsC.SimpleSU2.co_zero
#print axioms Open.YangMillsC.SimpleSU2.in1
#print axioms Open.YangMillsC.SimpleSU2.in2
#print axioms Open.YangMillsC.SimpleSU2.in3
#print axioms Open.YangMillsC.SimpleSU2.two_ne
#print axioms Open.YangMillsC.SimpleSU2.ntwo_ne
#print axioms Open.YangMillsC.SimpleSU2.four_ne
#print axioms Open.YangMillsC.SimpleSU2.canc
#print axioms Open.YangMillsC.SimpleSU2.ne_dec
#print axioms Open.YangMillsC.SimpleSU2.nonab
#print axioms Open.YangMillsC.SimpleSU2.span
#print axioms Open.YangMillsC.SimpleSU2.from1
#print axioms Open.YangMillsC.SimpleSU2.gen
#print axioms Open.YangMillsC.SimpleSU2.centroid
#print axioms Open.YangMillsC.SimpleSU2.simple_su2

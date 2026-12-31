/-
  T153 ((infinity,1)-categories), part 41. found/IC41 — inner horns of
  S = N^hc(Kan), I: transport lemmas, the cube maps of the coface maps
  (coordinate t becomes 0, the others are renamed), and the normal form of
  a horn: one family of Kan complexes Xv (Xv 0 from the last face, Xv (v+1)
  from face 0) such that every face of the horn has vertices Xv (sk i a),
  and faces y i rewritten over this family, identified with the given ones.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.IC40

namespace Found

namespace IC

open Simp

universe w

/-! ## transport -/

theorem castS_eqv {A B : SSet.{w}} (e : A = B) {q : Nat} {x y : (A.obj (q : Nat)).car}
    (h : (A.obj (q : Nat)).eqv x y) : (B.obj (q : Nat)).eqv (castS e x) (castS e y) := by
  cases e; exact h

theorem castS_trans {A B C : SSet.{w}} (e1 : A = B) (e2 : B = C) {q : Nat} (x : (A.obj (q : Nat)).car) :
    castS e2 (castS e1 x) = castS (e1.trans e2) x := by
  cases e1; cases e2; rfl

theorem castS_mp {A B : SSet.{w}} (e : A = B) {q' q : Nat} (g : DHom q' q) (x : (A.obj (q : Nat)).car) :
    castS e (mp A g x) = mp B g (castS e x) := by
  cases e; rfl

theorem castS_back {A B : SSet.{w}} (e : A = B) {q : Nat} (x : (A.obj (q : Nat)).car) :
    castS e.symm (castS e x) = x := by
  cases e; rfl

/-- transport of a map along equalities of source and target -/
def castPN {C A A' B B' : SSet.{w}} (eA : A = A') (eB : B = B') (φ : PNat (SProd C A) B) :
    PNat (SProd C A') B' :=
  @Eq.rec SSet.{w} A (fun A'' _ => PNat (SProd C A'') B')
    (@Eq.rec SSet.{w} B (fun B'' _ => PNat (SProd C A) B'') φ B' eB) A' eA

theorem castPN_rel {C A A' B B' : SSet.{w}} (eA : A = A') (eB : B = B') (φ : PNat (SProd C A) B) :
    PhiRel eA eB φ (castPN eA eB φ) := by
  cases eA; cases eB
  exact fun q _ _ => (B.obj (q : Nat)).refl _

theorem castPN_unit {C A A' : SSet.{w}} (e : A = A') (φ : PNat (SProd C A) A) {q : Nat}
    (c : (C.obj (q : Nat)).car) (h : ∀ x, (A.obj (q : Nat)).eqv (φ.app q (c, x)) x) :
    ∀ x, (A'.obj (q : Nat)).eqv ((castPN e e φ).app q (c, x)) x := by
  cases e; exact h

theorem castPN_comp {i t j : Nat} {A1 A2 A3 B1 B2 B3 : SSet.{w}} (e1 : A1 = B1) (e2 : A2 = B2) (e3 : A3 = B3)
    (f : PNat (SProd (CubeS.{w} i j) A1) A3) (f2 : PNat (SProd (CubeS.{w} t j) A2) A3)
    (f1 : PNat (SProd (CubeS.{w} i t) A1) A2) {q : Nat} (c : ((CubeS.{w} i j).obj (q : Nat)).car)
    (h : ∀ x, (A3.obj (q : Nat)).eqv (f.app q (c, x)) (f2.app q (c, f1.app q (c, x)))) :
    ∀ x, (B3.obj (q : Nat)).eqv ((castPN e1 e3 f).app q (c, x))
      ((castPN e2 e3 f2).app q (c, (castPN e1 e2 f1).app q (c, x))) := by
  cases e1; cases e2; cases e3; exact h

theorem kan_cast {A B : SSet.{w}} (e : A = B) (h : Kan A) : Kan B := by
  cases e; exact h

/-! ## cube maps of coface maps -/

theorem sk_succ (i a : Nat) : sk (i + 1) (a + 1) = sk i a + 1 :=
  match Nat.lt_or_ge a i with
  | .inl h => by rw [sk_lt h, sk_lt (Nat.succ_lt_succ h)]
  | .inr h => by rw [sk_ge h, sk_ge (Nat.succ_le_succ h)]

theorem cm_face_out {m q : Nat} (t a b : Nat) (c : Nat → DHom q 1) {r : Nat} (hr : r ≤ q) :
    (cm (face m t) a b c t).f r = 0 :=
  eq0_of_ne1 (cm_le1 _ _ _ _ _ hr) (fun e => match cm_one e with
    | ⟨_, _, _, hs, _⟩ => sk_ne t _ hs)

theorem cm_face_in {m q : Nat} (t : Nat) {a b s : Nat} (has : a < s) (hsb : s < b) (c : Nat → DHom q 1)
    {r : Nat} (hr : r ≤ q) : (cm (face m t) a b c (sk t s)).f r = (c s).f r :=
  eq01 (cm_le1 _ _ _ _ _ hr) ((c s).bound r hr)
    (fun e => match cm_one e with
      | ⟨s', _, _, hs, hv⟩ => by
        have e' : s' = s := sk_inj hs
        rw [← e']; exact hv)
    (fun e => one_cm hr has hsb rfl e)

/-! ## the normal form of a horn -/

section normal

variable {n k : Nat} (h : Horn (SpS.{w}) n k)

/-- the faces as simplices of S -/
def hx (i : Nat) : SpX.{w} (n + 1) := h.x i

/-- the vertex family: Xv 0 from the last face, Xv (v + 1) from face 0 -/
def Xv : Nat → SSet.{w}
  | 0 => (hx h (n + 2)).X 0
  | v + 1 => (hx h 0).X v

theorem hcompat {i j : Nat} (hij : i ≤ j) (hj : j ≤ n + 1) (hik : i ≠ k) (hjk : j + 1 ≠ k) :
    SpEq (pbS (face n i) (hx h (j + 1))) (pbS (face n j) (hx h i)) :=
  h.compat i j hij hj hik hjk

/-- every face has vertices Xv (sk i a) -/
theorem hX (hk0 : 0 < k) (hk : k < n + 2) : ∀ i, i ≤ n + 2 → i ≠ k → ∀ a, a ≤ n + 1 →
    (hx h i).X a = Xv h (sk i a)
  | 0, _, _, _, _ => rfl
  | i' + 1, hi, hik, 0, _ =>
    match Nat.lt_or_ge (i' + 1) (n + 2) with
    | .inl hlt => match hcompat h (Nat.le_of_lt_succ hlt) (Nat.le_refl (n + 1)) hik
        (fun e => ne_of_lt' hk e.symm) with
      | ⟨e, _⟩ => (e 0 (Nat.zero_le n)).symm
    | .inr hge => by
      have e : i' + 1 = n + 2 := Nat.le_antisymm hi hge
      have e' : i' = n + 1 := Nat.succ.inj e
      subst e'
      rfl
  | i' + 1, hi, hik, a' + 1, ha =>
    match hcompat h (Nat.zero_le i') (Nat.le_of_succ_le_succ hi) (fun e => ne_of_lt' hk0 e) hik with
    | ⟨e, _⟩ => (e a' (Nat.le_of_succ_le_succ ha)).trans (congrArg (Xv h) (sk_succ i' a').symm)

variable (hk0 : 0 < k) (hk : k < n + 2)

/-- the faces rewritten over Xv -/
def yF (i : Nat) (hi : i ≤ n + 2) (hik : i ≠ k) : SpX.{w} (n + 1) where
  X a := Xv h (sk i a)
  kan a ha := kan_cast (hX h hk0 hk i hi hik a ha) ((hx h i).kan a ha)
  φ a b hab hb := castPN (hX h hk0 hk i hi hik a (Nat.le_trans hab hb)) (hX h hk0 hk i hi hik b hb)
    ((hx h i).φ a b hab hb)
  unit a ha q c x := castPN_unit (hX h hk0 hk i hi hik a ha) ((hx h i).φ a a (Nat.le_refl a) ha) c
    (fun x => (hx h i).unit a ha q c x) x
  comp a t b hat htb hb q c x hc := castPN_comp _ _ _ _ _ _ c
    (fun x => (hx h i).comp a t b hat htb hb q c x hc) x

theorem yF_eq (i : Nat) (hi : i ≤ n + 2) (hik : i ≠ k) : SpEq (hx h i) (yF h hk0 hk i hi hik) :=
  ⟨fun a ha => hX h hk0 hk i hi hik a ha, fun _ _ _ _ => castPN_rel _ _ _⟩

/-- the horn compatibilities for the normal form -/
theorem ycompat {i j : Nat} (hij : i ≤ j) (hj : j ≤ n + 1) (hik : i ≠ k) (hjk : j + 1 ≠ k) :
    SpEq (pbS (face n i) (yF h hk0 hk (j + 1) (Nat.succ_le_succ hj) hjk))
      (pbS (face n j) (yF h hk0 hk i (Nat.le_trans hij (Nat.le_trans hj (Nat.le_succ _))) hik)) :=
  spEq_trans (SpS.map_eqv (a := (n : Nat)) (b := (n + 1 : Nat)) (face n i)
      (spEq_symm (yF_eq h hk0 hk (j + 1) (Nat.succ_le_succ hj) hjk)))
    (spEq_trans (hcompat h hij hj hik hjk)
      (SpS.map_eqv (a := (n : Nat)) (b := (n + 1 : Nat)) (face n j)
        (yF_eq h hk0 hk i (Nat.le_trans hij (Nat.le_trans hj (Nat.le_succ _))) hik)))

end normal

end IC

end Found

#print axioms Found.IC.castS_eqv
#print axioms Found.IC.castS_trans
#print axioms Found.IC.castS_mp
#print axioms Found.IC.castS_back
#print axioms Found.IC.castPN_rel
#print axioms Found.IC.castPN_unit
#print axioms Found.IC.castPN_comp
#print axioms Found.IC.cm_face_out
#print axioms Found.IC.cm_face_in
#print axioms Found.IC.hX
#print axioms Found.IC.yF
#print axioms Found.IC.yF_eq
#print axioms Found.IC.ycompat
#print axioms Found.IC.kan_cast
#print axioms Found.IC.sk_succ
#print axioms Found.IC.hcompat

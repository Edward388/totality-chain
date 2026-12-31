/-
  T153 ((infinity,1)-categories), part 2. found/IC2 — the homotopy category
  of a quasi-category (Boardman–Vogt): degeneracies; triangles Tri a b c
  (a 2-simplex with edges a, b and composite c); the two 3-dimensional inner
  horn lemmas; homotopy of edges is an equivalence relation, composition
  (a chosen inner 2-horn filler) is well defined, unital and associative up
  to homotopy, giving a category hX whose objects are the vertices.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.IC1

namespace Found

namespace IC

open Simp

universe w

/-! ## degeneracies -/

/-- the i-th codegeneracy [n+1] -> [n] repeats i -/
def dg (i j : Nat) : Nat := cond (gtb (i + 1) j) j (Nat.pred j)

theorem dg_lt {i j : Nat} (h : j < i + 1) : dg i j = j :=
  congrArg (fun b => cond b j (Nat.pred j)) (lt_gtb (i + 1) j h)

theorem dg_ge {i j : Nat} (h : i + 1 ≤ j) : dg i j = Nat.pred j :=
  congrArg (fun b => cond b j (Nat.pred j)) (le_gtb (i + 1) j h)

theorem dg_mono (i j : Nat) : dg i j ≤ dg i (j + 1) :=
  match Nat.lt_or_ge j (i + 1) with
  | .inl h => match Nat.lt_or_ge (j + 1) (i + 1) with
    | .inl h' => by rw [dg_lt h, dg_lt h']; exact Nat.le_succ j
    | .inr h' => by rw [dg_lt h, dg_ge h']; exact Nat.le_refl j
  | .inr h => by
    rw [dg_ge h, dg_ge (Nat.le_trans h (Nat.le_succ j))]
    exact Nat.pred_le j

theorem dg_bound {n i : Nat} (hi : i ≤ n) (j : Nat) (hj : j ≤ n + 1) : dg i j ≤ n :=
  match Nat.lt_or_ge j (i + 1) with
  | .inl h => by rw [dg_lt h]; exact Nat.le_trans (Nat.le_of_lt_succ h) hi
  | .inr h => by
    rw [dg_ge h]
    exact Nat.le_of_succ_le_succ (Nat.le_trans (Nat.le_of_eq (Nat.succ_pred_eq_of_pos
      (Nat.lt_of_lt_of_le (Nat.succ_pos i) h))) hj)

def degen (n i : Nat) (hi : i ≤ n) : DHom (n + 1) n :=
  ⟨dg i, fun j _ => dg_mono i j, fun j hj => dg_bound hi j hj⟩

variable (X : SSet.{w})

abbrev V := X.obj (0 : Nat)
abbrev E := X.obj (1 : Nat)
abbrev T := X.obj (2 : Nat)

/-- s_0 on vertices: identity edges -/
def idv (y : (V X).car) : (E X).car := X.map (a := (1 : Nat)) (b := (0 : Nat)) (degen 0 0 (Nat.le_refl 0)) y
def s0e (f : (E X).car) : (T X).car := X.map (a := (2 : Nat)) (b := (1 : Nat)) (degen 1 0 (Nat.zero_le 1)) f
def s1e (f : (E X).car) : (T X).car := X.map (a := (2 : Nat)) (b := (1 : Nat)) (degen 1 1 (Nat.le_refl 1)) f

theorem le0_cases {P : Nat → Prop} (h0 : P 0) : ∀ p, p ≤ 0 → P p
  | 0, _ => h0
  | q + 1, h => absurd h (Nat.not_succ_le_zero q)

theorem le1_cases {P : Nat → Prop} (h0 : P 0) (h1 : P 1) : ∀ p, p ≤ 1 → P p
  | 0, _ => h0
  | 1, _ => h1
  | q + 2, h => absurd (Nat.le_of_succ_le_succ h) (Nat.not_succ_le_zero q)

/-- a composite of maps that is the identity acts as the identity -/
theorem map_cid {n m : Nat} (a : DHom n m) (b : DHom m n)
    (h : Delta.heq (a := (n : Nat)) (b := (n : Nat)) (Delta.comp (b := (m : Nat)) a b) (Delta.id (n : Nat)))
    (x : (X.obj (n : Nat)).car) : (X.obj (n : Nat)).eqv (X.map a (X.map b x)) x :=
  (X.obj (n : Nat)).trans ((X.obj (n : Nat)).symm (X.map_comp a b x))
    ((X.obj (n : Nat)).trans (X.map_resp x h) (X.map_id _ x))

/-- equal composites act equally -/
theorem map_ceq {n m m' k : Nat} (a : DHom n m) (b : DHom m k) (c : DHom n m') (d : DHom m' k)
    (h : Delta.heq (a := (n : Nat)) (b := (k : Nat)) (Delta.comp (b := (m : Nat)) a b) (Delta.comp (b := (m' : Nat)) c d))
    (x : (X.obj (k : Nat)).car) : (X.obj (n : Nat)).eqv (X.map a (X.map b x)) (X.map c (X.map d x)) :=
  (X.obj (n : Nat)).trans ((X.obj (n : Nat)).symm (X.map_comp a b x))
    ((X.obj (n : Nat)).trans (X.map_resp x h) (X.map_comp c d x))

theorem d0_idv (y : (V X).car) : (V X).eqv (dd X 0 (idv X y)) y :=
  map_cid X (face 0 0) (degen 0 0 (Nat.le_refl 0)) (le0_cases rfl) y
theorem d1_idv (y : (V X).car) : (V X).eqv (dd X 1 (idv X y)) y :=
  map_cid X (face 0 1) (degen 0 0 (Nat.le_refl 0)) (le0_cases rfl) y
theorem d0_s0e (f : (E X).car) : (E X).eqv (dd X 0 (s0e X f)) f :=
  map_cid X (face 1 0) (degen 1 0 (Nat.zero_le 1)) (le1_cases rfl rfl) f
theorem d1_s0e (f : (E X).car) : (E X).eqv (dd X 1 (s0e X f)) f :=
  map_cid X (face 1 1) (degen 1 0 (Nat.zero_le 1)) (le1_cases rfl rfl) f
theorem d2_s0e (f : (E X).car) : (E X).eqv (dd X 2 (s0e X f)) (idv X (dd X 1 f)) :=
  map_ceq X (face 1 2) (degen 1 0 (Nat.zero_le 1)) (degen 0 0 (Nat.le_refl 0)) (face 0 1) (le1_cases rfl rfl) f
theorem d0_s1e (f : (E X).car) : (E X).eqv (dd X 0 (s1e X f)) (idv X (dd X 0 f)) :=
  map_ceq X (face 1 0) (degen 1 1 (Nat.le_refl 1)) (degen 0 0 (Nat.le_refl 0)) (face 0 0) (le1_cases rfl rfl) f
theorem d1_s1e (f : (E X).car) : (E X).eqv (dd X 1 (s1e X f)) f :=
  map_cid X (face 1 1) (degen 1 1 (Nat.le_refl 1)) (le1_cases rfl rfl) f
theorem d2_s1e (f : (E X).car) : (E X).eqv (dd X 2 (s1e X f)) f :=
  map_cid X (face 1 2) (degen 1 1 (Nat.le_refl 1)) (le1_cases rfl rfl) f

/-! ## triangles and the two 3-dimensional horn lemmas -/

/-- a 2-simplex with d2 = a, d0 = b, d1 = c -/
def Tri (a b c : (E X).car) : Prop :=
  ∃ σ : (T X).car, (E X).eqv (dd X 2 σ) a ∧ (E X).eqv (dd X 0 σ) b ∧ (E X).eqv (dd X 1 σ) c

variable {X}

theorem tri_resp {a b c a' b' c' : (E X).car} (t : Tri X a b c) (ha : (E X).eqv a a') (hb : (E X).eqv b b')
    (hc : (E X).eqv c c') : Tri X a' b' c' :=
  match t with
  | ⟨σ, h2, h0, h1⟩ => ⟨σ, (E X).trans h2 ha, (E X).trans h0 hb, (E X).trans h1 hc⟩

theorem no3 (q : Nat) : ¬ q + 3 ≤ 1 + 1 := fun h =>
  Nat.not_succ_le_zero q (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ h))

/-- the horn Lambda^3_1 from faces x0, x2, x3 -/
def h31 (x0 x2 x3 : (T X).car) (c01 : (E X).eqv (dd X 0 x2) (dd X 1 x0))
    (c02 : (E X).eqv (dd X 0 x3) (dd X 2 x0)) (c22 : (E X).eqv (dd X 2 x3) (dd X 2 x2)) : Horn X 1 1 where
  x i := match i with
    | 0 => x0
    | 1 => x0
    | 2 => x2
    | _ + 3 => x3
  compat i j hij hj hi hj1 := match i, j, hij, hj, hi, hj1 with
    | 0, 0, _, _, _, h => absurd rfl h
    | 0, 1, _, _, _, _ => c01
    | 0, 2, _, _, _, _ => c02
    | 1, _, _, _, h, _ => absurd rfl h
    | 2, 0, h, _, _, _ => absurd h (Nat.not_succ_le_zero 1)
    | 2, 1, h, _, _, _ => absurd (Nat.le_of_succ_le_succ h) (Nat.not_succ_le_zero 0)
    | 2, 2, _, _, _, _ => c22
    | q + 3, _, h, hj, _, _ => absurd (Nat.le_trans h hj) (no3 q)
    | 0, q + 3, _, hj, _, _ => absurd hj (no3 q)
    | 2, q + 3, _, hj, _, _ => absurd hj (no3 q)

/-- the horn Lambda^3_2 from faces x0, x1, x3 -/
def h32 (x0 x1 x3 : (T X).car) (c00 : (E X).eqv (dd X 0 x1) (dd X 0 x0))
    (c02 : (E X).eqv (dd X 0 x3) (dd X 2 x0)) (c12 : (E X).eqv (dd X 1 x3) (dd X 2 x1)) : Horn X 1 2 where
  x i := match i with
    | 0 => x0
    | 1 => x1
    | 2 => x0
    | _ + 3 => x3
  compat i j hij hj hi hj1 := match i, j, hij, hj, hi, hj1 with
    | 0, 0, _, _, _, _ => c00
    | 0, 1, _, _, _, h => absurd rfl h
    | 0, 2, _, _, _, _ => c02
    | 1, 0, h, _, _, _ => absurd h (Nat.not_succ_le_zero 0)
    | 1, 1, _, _, _, h => absurd rfl h
    | 1, 2, _, _, _, _ => c12
    | 2, _, _, _, h, _ => absurd rfl h
    | q + 3, _, h, hj, _, _ => absurd (Nat.le_trans h hj) (no3 q)
    | 0, q + 3, _, hj, _, _ => absurd hj (no3 q)
    | 1, q + 3, _, hj, _, _ => absurd hj (no3 q)

variable (hQ : Quasi X)

theorem ne31 : (3 : Nat) ≠ 1 := fun h => Nat.noConfusion h (fun h => Nat.noConfusion h)
theorem ne21 : (2 : Nat) ≠ 1 := fun h => Nat.noConfusion h (fun h => Nat.noConfusion h)
theorem ne01 : (0 : Nat) ≠ 1 := fun h => Nat.noConfusion h
theorem ne32 : (3 : Nat) ≠ 2 := fun h => Nat.noConfusion h (fun h => Nat.noConfusion h (fun h => Nat.noConfusion h))
theorem ne12 : (1 : Nat) ≠ 2 := fun h => Nat.noConfusion h (fun h => Nat.noConfusion h)
theorem ne02 : (0 : Nat) ≠ 2 := fun h => Nat.noConfusion h

include hQ in
/-- Lambda^3_1: faces d3 = (a,b,c), d0 = (b,k,l), d2 = (a,l,m) give d1 = (c,k,m) -/
theorem horn31 {a b c k l m : (E X).car} (t3 : Tri X a b c) (t0 : Tri X b k l) (t2 : Tri X a l m) :
    Tri X c k m :=
  match t3, t0, t2 with
  | ⟨σ3, a3, b3, c3⟩, ⟨σ0, b0, k0, l0⟩, ⟨σ2, a2, l2, m2⟩ =>
    match hQ 1 1 (Nat.succ_pos 0) (Nat.lt_trans (Nat.lt_succ_self 1) (Nat.lt_succ_self 2))
      (h31 σ0 σ2 σ3 ((E X).trans l2 ((E X).symm l0)) ((E X).trans b3 ((E X).symm b0))
        ((E X).trans a3 ((E X).symm a2))) with
    | ⟨τ, hτ⟩ =>
      have f0 := hτ 0 (Nat.zero_le 3) ne01
      have f2 := hτ 2 (Nat.le_succ 2) ne21
      have f3 := hτ 3 (Nat.le_refl 3) ne31
      ⟨dd X 1 τ,
        (E X).trans ((E X).symm (dd_dd X (Nat.le_succ 1) τ)) ((E X).trans (X.map_eqv (face 1 1) f3) c3),
        (E X).trans (dd_dd X (Nat.le_refl 0) τ) ((E X).trans (X.map_eqv (face 1 0) f0) k0),
        (E X).trans ((E X).symm (dd_dd X (Nat.le_refl 1) τ)) ((E X).trans (X.map_eqv (face 1 1) f2) m2)⟩

include hQ in
/-- Lambda^3_2: faces d3 = (a,b,c), d0 = (b,k,l), d1 = (c,k,m) give d2 = (a,l,m) -/
theorem horn32 {a b c k l m : (E X).car} (t3 : Tri X a b c) (t0 : Tri X b k l) (t1 : Tri X c k m) :
    Tri X a l m :=
  match t3, t0, t1 with
  | ⟨σ3, a3, b3, c3⟩, ⟨σ0, b0, k0, l0⟩, ⟨σ1, c1, k1, m1⟩ =>
    match hQ 1 2 (Nat.succ_pos 1) (Nat.lt_succ_self 2)
      (h32 σ0 σ1 σ3 ((E X).trans k1 ((E X).symm k0)) ((E X).trans b3 ((E X).symm b0))
        ((E X).trans c3 ((E X).symm c1))) with
    | ⟨τ, hτ⟩ =>
      have f0 := hτ 0 (Nat.zero_le 3) ne02
      have f1 := hτ 1 (Nat.le_succ_of_le (Nat.le_succ 1)) ne12
      have f3 := hτ 3 (Nat.le_refl 3) ne32
      ⟨dd X 2 τ,
        (E X).trans ((E X).symm (dd_dd X (Nat.le_refl 2) τ)) ((E X).trans (X.map_eqv (face 1 2) f3) a3),
        (E X).trans (dd_dd X (Nat.zero_le 1) τ) ((E X).trans (X.map_eqv (face 1 1) f0) l0),
        (E X).trans (dd_dd X (Nat.le_refl 1) τ) ((E X).trans (X.map_eqv (face 1 1) f1) m1)⟩

/-! ## degenerate triangles -/

theorem triL (f : (E X).car) : Tri X (idv X (dd X 1 f)) f f := ⟨s0e X f, d2_s0e X f, d0_s0e X f, d1_s0e X f⟩
theorem triR (f : (E X).car) : Tri X f (idv X (dd X 0 f)) f := ⟨s1e X f, d2_s1e X f, d0_s1e X f, d1_s1e X f⟩

theorem idv_eqv {y y' : (V X).car} (h : (V X).eqv y y') : (E X).eqv (idv X y) (idv X y') :=
  X.map_eqv (degen 0 0 (Nat.le_refl 0)) h

/-! ## the homotopy category -/

/-- edges from x to y -/
def Mor (x y : (V X).car) : Type w := { f : (E X).car // (V X).eqv (dd X 1 f) x ∧ (V X).eqv (dd X 0 f) y }

/-- homotopy of edges x -> y -/
def Hty {x y : (V X).car} (f g : Mor x y) : Prop := Tri X f.1 (idv X y) g.1

theorem triR' {y : (V X).car} (f : (E X).car) (hf : (V X).eqv (dd X 0 f) y) : Tri X f (idv X y) f :=
  tri_resp (triR f) ((E X).refl _) (idv_eqv hf) ((E X).refl _)

theorem triL' {x : (V X).car} (f : (E X).car) (hf : (V X).eqv (dd X 1 f) x) : Tri X (idv X x) f f :=
  tri_resp (triL f) (idv_eqv hf) ((E X).refl _) ((E X).refl _)

theorem tri_ids (y : (V X).car) : Tri X (idv X y) (idv X y) (idv X y) := triR' (idv X y) (d0_idv X y)

include hQ in
theorem hty_symm {y : (V X).car} {f g : (E X).car} (hf : (V X).eqv (dd X 0 f) y)
    (h : Tri X f (idv X y) g) : Tri X g (idv X y) f :=
  horn31 hQ h (tri_ids y) (triR' f hf)

include hQ in
theorem hty_trans {y : (V X).car} {f g h : (E X).car}
    (p : Tri X f (idv X y) g) (q : Tri X g (idv X y) h) : Tri X f (idv X y) h :=
  horn32 hQ p (tri_ids y) q

include hQ in
/-- composites are unique up to homotopy -/
theorem tri_uniq {z : (V X).car} {f g h h' : (E X).car} (hg : (V X).eqv (dd X 0 g) z)
    (t : Tri X f g h) (t' : Tri X f g h') : Tri X h (idv X z) h' :=
  horn31 hQ t (triR' g hg) t'

include hQ in
/-- triangles respect homotopy in the second edge -/
theorem tri_resp2 {z : (V X).car} {f g g' h : (E X).car} (hh : (V X).eqv (dd X 0 h) z)
    (t : Tri X f g h) (e : Tri X g (idv X z) g') : Tri X f g' h :=
  horn32 hQ t e (triR' h hh)

include hQ in
/-- triangles respect homotopy in the first edge -/
theorem tri_resp1 {x y : (V X).car} {f f' g h : (E X).car} (hf1 : (V X).eqv (dd X 1 f) x)
    (hf0 : (V X).eqv (dd X 0 f) y) (hh : (V X).eqv (dd X 1 h) x)
    (t : Tri X f g h) (e : Tri X f (idv X y) f') : Tri X f' g h :=
  horn31 hQ (horn32 hQ (triL' f hf1) (triR' f hf0) e) t (triL' h hh)

variable (c2 : (h : Horn X 0 1) → { σ // Fills h σ })

/-- the inner 2-horn of two composable edges -/
def h21 (f g : (E X).car) (e : (V X).eqv (dd X 0 f) (dd X 1 g)) : Horn X 0 1 where
  x i := match i with
    | 0 => g
    | 1 => g
    | _ + 2 => f
  compat i j hij hj hi hj1 := match i, j, hij, hj, hi, hj1 with
    | _, 0, _, _, _, h => absurd rfl h
    | 0, 1, _, _, _, _ => e
    | 1, 1, _, _, h, _ => absurd rfl h
    | _ + 2, 1, h, _, _, _ => absurd (Nat.le_of_succ_le_succ h) (Nat.not_succ_le_zero _)
    | _, _ + 2, _, h, _, _ => absurd (Nat.le_of_succ_le_succ h) (Nat.not_succ_le_zero _)

def compS {x y z : (V X).car} (f : Mor x y) (g : Mor y z) : (T X).car :=
  (c2 (h21 f.1 g.1 ((V X).trans f.2.2 ((V X).symm g.2.1)))).1

theorem compS_d2 {x y z : (V X).car} (f : Mor x y) (g : Mor y z) : (E X).eqv (dd X 2 (compS c2 f g)) f.1 :=
  (c2 (h21 f.1 g.1 ((V X).trans f.2.2 ((V X).symm g.2.1)))).2 2 (Nat.le_refl 2) ne21

theorem compS_d0 {x y z : (V X).car} (f : Mor x y) (g : Mor y z) : (E X).eqv (dd X 0 (compS c2 f g)) g.1 :=
  (c2 (h21 f.1 g.1 ((V X).trans f.2.2 ((V X).symm g.2.1)))).2 0 (Nat.zero_le 2) ne01

theorem compS_tri {x y z : (V X).car} (f : Mor x y) (g : Mor y z) :
    Tri X f.1 g.1 (dd X 1 (compS c2 f g)) :=
  ⟨compS c2 f g, compS_d2 c2 f g, compS_d0 c2 f g, (E X).refl _⟩

def compM {x y z : (V X).car} (f : Mor x y) (g : Mor y z) : Mor x z :=
  ⟨dd X 1 (compS c2 f g),
    (V X).trans ((V X).symm (dd_dd X (Nat.le_refl 1) (compS c2 f g)))
      ((V X).trans (X.map_eqv (face 0 1) (compS_d2 c2 f g)) f.2.1),
    (V X).trans (dd_dd X (Nat.le_refl 0) (compS c2 f g))
      ((V X).trans (X.map_eqv (face 0 0) (compS_d0 c2 f g)) g.2.2)⟩

def idM (x : (V X).car) : Mor x x := ⟨idv X x, d1_idv X x, d0_idv X x⟩

/-- the homotopy category hX -/
def hCat : ECat.{w, w} where
  Ob := (V X).car
  Hom := Mor
  heq f g := Hty f g
  hrefl f := triR' f.1 f.2.2
  hsymm {_ _} {f _} h := hty_symm hQ f.2.2 h
  htrans h k := hty_trans hQ h k
  id := idM
  comp := compM c2
  comp_resp {_ _ _} {f f' g g'} e e' :=
    tri_uniq hQ g'.2.2
      (tri_resp2 hQ (compM c2 f g).2.2
        (tri_resp1 hQ f.2.1 f.2.2 (compM c2 f g).2.1 (compS_tri c2 f g) e) e')
      (compS_tri c2 f' g')
  id_comp {x _} f := tri_uniq hQ f.2.2 (compS_tri c2 (idM x) f) (triL' f.1 f.2.1)
  comp_id {_ y} f := tri_uniq hQ (d0_idv X y) (compS_tri c2 f (idM y)) (triR' f.1 f.2.2)
  assoc f g h :=
    tri_uniq hQ (compM c2 g h).2.2
      (horn32 hQ (compS_tri c2 f g) (compS_tri c2 g h) (compS_tri c2 (compM c2 f g) h))
      (compS_tri c2 f (compM c2 g h))

end IC

end Found

#print axioms Found.IC.horn31
#print axioms Found.IC.horn32
#print axioms Found.IC.tri_resp1
#print axioms Found.IC.hCat
#print axioms Found.IC.dg_lt
#print axioms Found.IC.dg_ge
#print axioms Found.IC.dg_mono
#print axioms Found.IC.dg_bound
#print axioms Found.IC.le0_cases
#print axioms Found.IC.le1_cases
#print axioms Found.IC.map_cid
#print axioms Found.IC.map_ceq
#print axioms Found.IC.d0_idv
#print axioms Found.IC.d1_idv
#print axioms Found.IC.d0_s0e
#print axioms Found.IC.d1_s0e
#print axioms Found.IC.d2_s0e
#print axioms Found.IC.d0_s1e
#print axioms Found.IC.d1_s1e
#print axioms Found.IC.d2_s1e
#print axioms Found.IC.tri_resp
#print axioms Found.IC.no3
#print axioms Found.IC.ne31
#print axioms Found.IC.ne21
#print axioms Found.IC.ne01
#print axioms Found.IC.ne32
#print axioms Found.IC.ne12
#print axioms Found.IC.ne02
#print axioms Found.IC.triL
#print axioms Found.IC.triR
#print axioms Found.IC.idv_eqv
#print axioms Found.IC.triR'
#print axioms Found.IC.triL'
#print axioms Found.IC.tri_ids
#print axioms Found.IC.hty_symm
#print axioms Found.IC.hty_trans
#print axioms Found.IC.tri_uniq
#print axioms Found.IC.tri_resp2
#print axioms Found.IC.compS_d2
#print axioms Found.IC.compS_d0
#print axioms Found.IC.compS_tri

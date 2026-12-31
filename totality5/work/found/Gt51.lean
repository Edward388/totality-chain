/-
  T194 (classifying topos), part 51. found/Gt51 — the first two filtering
  conditions: F_N(1) has an element at every stage, and two elements
  x ∈ F_N(A), y ∈ F_N(B) are the images of one element of F_N(A × B)
  under the projections (A × B = the context x̄, ȳ with A.φ ∧ B.φ).

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Gt50

namespace Found

namespace Gt

open Sh

section Gen

variable {C D : ECat.{0, 0}} (K : GTop D) (F : EFun C (ShCat K))

def NeS (c : D.Ob) : Sieve D c where
  S := fun {d} _ => ∃ (A : C.Ob) (_ : ((F.obj A).1.obj d).car), True
  resp := fun _ h => h
  stable := fun {_ _} {_} ⟨A, x, _⟩ g => ⟨A, (F.obj A).1.map g x, trivial⟩

def PairS {A B : C.Ob} {c : D.Ob} (x : ((F.obj A).1.obj c).car) (y : ((F.obj B).1.obj c).car) : Sieve D c where
  S := fun {d} g => ∃ (E : C.Ob) (u : C.Hom E A) (v : C.Hom E B) (z : ((F.obj E).1.obj d).car),
    ((F.obj A).1.obj d).eqv ((F.map u).app d z) ((F.obj A).1.map g x) ∧
    ((F.obj B).1.obj d).eqv ((F.map v).app d z) ((F.obj B).1.map g y)
  resp := fun e ⟨E, u, v, z, h1, h2⟩ => ⟨E, u, v, z, ((F.obj A).1.obj _).trans h1 ((F.obj A).1.map_resp x e),
    ((F.obj B).1.obj _).trans h2 ((F.obj B).1.map_resp y e)⟩
  stable := fun {_ _} {g} ⟨E, u, v, z, h1, h2⟩ h => ⟨E, u, v, (F.obj E).1.map h z,
    ((F.obj A).1.obj _).trans ((F.map u).nat h z) (((F.obj A).1.obj _).trans ((F.obj A).1.map_eqv h h1)
      (((F.obj A).1.obj _).symm ((F.obj A).1.map_comp h g x))),
    ((F.obj B).1.obj _).trans ((F.map v).nat h z) (((F.obj B).1.obj _).trans ((F.obj B).1.map_eqv h h2)
      (((F.obj B).1.obj _).symm ((F.obj B).1.map_comp h g y)))⟩

end Gen

variable (T : Seq → Prop)

def oneO : SObj := ⟨0, .top, trivial⟩

def prodO (A B : SObj) : SObj :=
  ⟨A.n + B.n, .conj A.φ (renG (· + A.n) B.φ),
   ⟨fvg_mono A.φ A.fv (Nat.le_add_right _ _), fv_ren B.φ (fun i hi => by rw [Nat.add_comm A.n B.n]; exact Nat.add_lt_add_right hi A.n) B.fv⟩⟩

theorem p1_arr (A B : SObj) : IsArr T (prodO A B) A (projF (prodO A B) A.n 0) :=
  proj_arr T (prodO A B) A 0 (by show 0 + A.n ≤ A.n + B.n; rw [Nat.zero_add]; exact Nat.le_add_right _ _)
    (fun _ _ _ h => h.1)

theorem p2_arr (A B : SObj) : IsArr T (prodO A B) B (projF (prodO A B) B.n A.n) :=
  proj_arr T (prodO A B) B A.n (Nat.le_refl _) (fun N _ _ h => (force_ren N.K N.M B.φ _ _).1 h.2)

section FNf

variable {T} (N : SModel T)

/-- a projection relates a tuple to its block -/
theorem relT_proj (P Q : SObj) (o : Nat) (hb : o + Q.n ≤ P.n) {c : N.D.Ob} (x : Tup N P.n c) (hx : SatT N P x)
    (y : Tup N Q.n c) (hy : ∀ i (h : i < Q.n), (N.M.P.obj c).eqv (y i h) (x (i + o) (Nat.lt_of_lt_of_le
      (by rw [Nat.add_comm i o]; exact Nat.add_lt_add_left h o) hb))) :
    RelT N (projF P Q.n o) x y := fun d f ρ => by
  let σ := tv N ρ (resT N f x)
  refine force_eqval N.K N.M (tv_list N σ (resT N f y)) _
    ((force_projF N.K N.M P Q.n o σ _ (len_witL N.M _ Q.n)).2 ⟨hx d f ρ, fun i hi => ?_⟩)
  rw [tv_list, tv_lt N σ _ hi]
  show (N.M.P.obj d).eqv (N.M.P.map f (y i hi)) (tv N ρ (resT N f x) (i + o))
  have hio : i + o < P.n := Nat.lt_of_lt_of_le (by rw [Nat.add_comm i o]; exact Nat.add_lt_add_left hi o) hb
  rw [tv_lt N ρ _ hio]
  exact N.M.P.map_eqv f (hy i hi)

theorem tup_congr {b : Nat} {c : N.D.Ob} (y : Tup N b c) {k j : Nat} (e : k = j) (h1 : k < b) (h2 : j < b) :
    y k h1 = y j h2 := by subst e; rfl

/-- concatenation of tuples -/
def catT {a b : Nat} {c : N.D.Ob} (x : Tup N a c) (y : Tup N b c) : Tup N (a + b) c := fun i h =>
  match Nat.decLt i a with
  | isTrue h' => x i h'
  | isFalse h' => y (subN i a) (match not_lt_split h' with
    | ⟨j, e⟩ => by
      subst e
      rw [subN_add]
      exact Nat.lt_of_add_lt_add_right (by rw [Nat.add_comm a b] at h; exact h))

theorem catT_lt {a b : Nat} {c : N.D.Ob} (x : Tup N a c) (y : Tup N b c) {i : Nat} (h : i < a + b) (h' : i < a) :
    catT N x y i h = x i h' := by
  unfold catT
  match Nat.decLt i a with
  | isTrue _ => rfl
  | isFalse h2 => exact absurd h' h2

theorem catT_ge {a b : Nat} {c : N.D.Ob} (x : Tup N a c) (y : Tup N b c) (j : Nat) (h : j + a < a + b) (hj : j < b) :
    catT N x y (j + a) h = y j hj := by
  unfold catT
  match Nat.decLt (j + a) a with
  | isTrue h2 => exact absurd h2 (Nat.not_lt_of_le (Nat.le_add_left a j))
  | isFalse _ =>
    exact tup_congr N y (subN_add j a) _ hj

variable (Kc : CP.Classical') (hI : Inh N)

theorem fn_ne : ∀ c, N.K.cov (NeS N.K (FN N Kc hI) c) := fun c =>
  cov_mono N.K (N.K.top c) (fun _ _ _ => ⟨oneO, ⟨fun i h => absurd h (Nat.not_lt_zero i), fun _ _ _ => trivial⟩, trivial⟩)

theorem cat_sat (A B : SObj) {c : N.D.Ob} (X : Tup N A.n c) (Y : Tup N B.n c) (hX : SatT N A X) (hY : SatT N B Y) :
    SatT N (prodO A B) (catT N X Y) := fun d f ρ =>
  ⟨force_agree N.K N.M A.φ A.n A.fv (fun i hi => by
      rw [tv_lt N ρ (resT N f X) hi, tv_lt N (n := (prodO A B).n) ρ (resT N f (catT N X Y)) (Nat.lt_of_lt_of_le hi (Nat.le_add_right A.n B.n))]
      have q : catT N X Y i (Nat.lt_of_lt_of_le hi (Nat.le_add_right A.n B.n)) = X i hi := catT_lt N X Y _ hi
      show (N.M.P.obj d).eqv (N.M.P.map f (X i hi)) (N.M.P.map f (catT N X Y i (Nat.lt_of_lt_of_le hi (Nat.le_add_right A.n B.n))))
      exact q ▸ (N.M.P.obj d).refl _) (hX d f ρ),
   (force_ren N.K N.M B.φ _ _).2 (force_agree N.K N.M B.φ B.n B.fv (fun i hi => by
      have h2 : i + A.n < A.n + B.n := by rw [Nat.add_comm A.n B.n]; exact Nat.add_lt_add_right hi A.n
      rw [tv_lt N ρ (resT N f Y) hi, tv_lt N (n := (prodO A B).n) ρ (resT N f (catT N X Y)) h2]
      have q : catT N X Y (i + A.n) h2 = Y i hi := catT_ge N X Y i h2 hi
      show (N.M.P.obj d).eqv (N.M.P.map f (Y i hi)) (N.M.P.map f (catT N X Y (i + A.n) h2))
      exact q ▸ (N.M.P.obj d).refl _) (hY d f ρ))⟩

theorem fn_pair (A B : SObj) {c : N.D.Ob} (x : ((FP N A).obj c).car) (y : ((FP N B).obj c).car) :
    N.K.cov (PairS N.K (FN N Kc hI) (A := A) (B := B) x y) :=
  cov_mono N.K (N.K.top c) (fun d g _ =>
    let xg := (FP N A).map g x
    let yg := (FP N B).map g y
    let z : ((FP N (prodO A B)).obj d).car := ⟨catT N xg.1 yg.1, cat_sat N A B xg.1 yg.1 xg.2 yg.2⟩
    ⟨prodO A B, ⟨_, p1_arr T A B⟩, ⟨_, p2_arr T A B⟩, z,
     relT_uniq N hI (p1_arr T A B) (fmap_rel N Kc hI (p1_arr T A B) z)
       (relT_proj N (prodO A B) A 0 (by show 0 + A.n ≤ A.n + B.n; rw [Nat.zero_add]; exact Nat.le_add_right _ _) z.1 z.2 xg.1 (fun i h => by
          show (N.M.P.obj d).eqv (xg.1 i h) (catT N xg.1 yg.1 i (Nat.lt_of_lt_of_le h (Nat.le_add_right _ _)))
          rw [catT_lt N xg.1 yg.1 _ h]; exact (N.M.P.obj d).refl _)),
     relT_uniq N hI (p2_arr T A B) (fmap_rel N Kc hI (p2_arr T A B) z)
       (relT_proj N (prodO A B) B A.n (Nat.le_refl _) z.1 z.2 yg.1 (fun i h => by
          have h2 : i + A.n < A.n + B.n := by rw [Nat.add_comm A.n B.n]; exact Nat.add_lt_add_right h A.n
          show (N.M.P.obj d).eqv (yg.1 i h) (catT N xg.1 yg.1 (i + A.n) h2)
          rw [catT_ge N xg.1 yg.1 i h2 h]; exact (N.M.P.obj d).refl _))⟩)

end FNf

end Gt

end Found

#print axioms Found.Gt.PairS
#print axioms Found.Gt.relT_proj
#print axioms Found.Gt.catT_ge
#print axioms Found.Gt.fn_ne
#print axioms Found.Gt.cat_sat
#print axioms Found.Gt.fn_pair
#print axioms Found.Gt.p1_arr
#print axioms Found.Gt.p2_arr
#print axioms Found.Gt.tup_congr
#print axioms Found.Gt.catT_lt

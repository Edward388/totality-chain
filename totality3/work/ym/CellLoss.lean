/-
  ym/CellLoss — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 12): the loss is at most the number of cells on which the
  kernel has a fixed overlap.
  For a kernel V (a power of the transfer kernel) on a finite set of weighted points, the loss is (Σ w_x V(x,x))² / Σ w_x w_y V(x,y)².
    sq_cs     (Σ a)² ≤ N Σ a² for a list of N numbers
    cell      if θ V(x,x) V(y,y) ≤ V(x,y)² for x, y in one cell, then θ (Σ w_x V(x,x))² ≤ Σ w_x w_y V(x,y)² over the cell
    loss      **if the points are divided into N cells with this property, then θ (Σ w_x V(x,x))² ≤ N Σ w_x w_y V(x,y)² over all
              points: the loss is at most N/θ**
    ov_split  a weight u(x) u(y) of the end points does not change the overlap
    PowOv     the overlap of the T-th power (open);  pow_loss: it gives the loss N/θ
  No positivity of the kernel is used.  For d flat directions and cells of diameter ~ β^(−1/2) the number N is of order β^(d/2), a power of
  β with an exponent which does not depend on the box (an estimate, not proved here); for all links together N is exponential in the
  volume, so the lemma is meant for the flat directions only.  That their effective kernel has the overlap is open.
  Finite sums over every ordered commutative ring.  Lean 4 core only, no axioms.
-/
import ym.BoxModes

namespace CellLoss

open YMChain QBinom UVRec GaussSum BoxModes
open SU2Char (cN)

variable {R : Type} (K : DetChain.CRing R)

theorem sm_sc {A : Type} (c : R) (g : A → R) : ∀ l : List A, sm K (fun a => K.mul c (g a)) l = K.mul c (sm K g l)
  | [] => by
    show K.zero = K.mul c K.zero
    lib_ring
  | a :: l => by
    show K.add (K.mul c (g a)) (sm K (fun a => K.mul c (g a)) l) = K.mul c (K.add (g a) (sm K g l))
    rw [sm_sc c g l]
    lib_ring

theorem sm_ad {A : Type} (g g' : A → R) : ∀ l : List A, sm K (fun a => K.add (g a) (g' a)) l = K.add (sm K g l) (sm K g' l)
  | [] => by
    show K.zero = K.add K.zero K.zero
    lib_ring
  | a :: l => by
    show K.add (K.add (g a) (g' a)) (sm K (fun a => K.add (g a) (g' a)) l) = K.add (K.add (g a) (sm K g l)) (K.add (g' a) (sm K g' l))
    rw [sm_ad g g' l]
    lib_ring

theorem sm_cg {A : Type} (g g' : A → R) (h : ∀ a, g a = g' a) : ∀ l : List A, sm K g l = sm K g' l
  | [] => rfl
  | a :: l => by
    show K.add (g a) (sm K g l) = K.add (g' a) (sm K g' l)
    rw [h a, sm_cg g g' h l]

variable (O : ORing K)

theorem sm_mo {A : Type} (g g' : A → R) : ∀ l : List A, (∀ a, a ∈ l → O.le (g a) (g' a)) → O.le (sm K g l) (sm K g' l)
  | [], _ => O.le_refl _
  | a :: l, h => of_cert K O _ _ _ (nn_add K O _ _ (to_sub K O _ _ (h a (List.Mem.head _))) (to_sub K O _ _ (sm_mo g g' l (fun b hb => h b (List.Mem.tail _ hb))))) (by
    show K.add (K.add (g' a) (sm K g' l)) (K.neg (K.add (g a) (sm K g l))) = _
    lib_ring)

/-- 2 t Σ a ≤ N t² + Σ a² -/
theorem am {A : Type} (g : A → R) (t : R) : ∀ l : List A,
    O.le (K.add (K.mul t (sm K g l)) (K.mul t (sm K g l))) (K.add (K.mul (cN K l.length) (K.mul t t)) (sm K (fun a => K.mul (g a) (g a)) l))
  | [] => of_cert K O _ _ _ (O.le_refl K.zero) (by
    show K.add (K.add (K.mul K.zero (K.mul t t)) K.zero) (K.neg (K.add (K.mul t K.zero) (K.mul t K.zero))) = K.zero
    lib_ring)
  | a :: l => of_cert K O _ _ _ (nn_add K O _ _ (to_sub K O _ _ (am g t l)) (TwistGap.sq0 K O (K.add t (K.neg (g a))))) (by
    show K.add (K.add (K.mul (K.add K.one (cN K l.length)) (K.mul t t)) (K.add (K.mul (g a) (g a)) (sm K (fun a => K.mul (g a) (g a)) l)))
      (K.neg (K.add (K.mul t (K.add (g a) (sm K g l))) (K.mul t (K.add (g a) (sm K g l))))) = _
    lib_ring)

theorem sq_cs {A : Type} (g : A → R) : ∀ l : List A, O.le (K.mul (sm K g l) (sm K g l)) (K.mul (cN K l.length) (sm K (fun a => K.mul (g a) (g a)) l))
  | [] => of_cert K O _ _ _ (O.le_refl K.zero) (by
    show K.add (K.mul K.zero K.zero) (K.neg (K.mul K.zero K.zero)) = K.zero
    lib_ring)
  | a :: l => of_cert K O _ _ _ (nn_add K O _ _ (to_sub K O _ _ (sq_cs g l)) (to_sub K O _ _ (am K O g (g a) l))) (by
    show K.add (K.mul (K.add K.one (cN K l.length)) (K.add (K.mul (g a) (g a)) (sm K (fun a => K.mul (g a) (g a)) l)))
      (K.neg (K.mul (K.add (g a) (sm K g l)) (K.add (g a) (sm K g l)))) = _
    lib_ring)

section
variable {A : Type} (w : A → R) (V : A → A → R)

def tr (l : List A) : R := sm K (fun x => K.mul (w x) (V x x)) l
def hs (l : List A) : R := sm K (fun x => sm K (fun y => K.mul (K.mul (w x) (w y)) (K.mul (V x y) (V x y))) l) l

theorem tr_sq (l : List A) : K.mul (tr K w V l) (tr K w V l) = sm K (fun x => sm K (fun y => K.mul (K.mul (w x) (V x x)) (K.mul (w y) (V y y))) l) l := by
  have e : ∀ x, sm K (fun y => K.mul (K.mul (w x) (V x x)) (K.mul (w y) (V y y))) l = K.mul (tr K w V l) (K.mul (w x) (V x x)) := fun x => by
    rw [sm_sc]
    exact K.mul_comm _ _
  rw [sm_cg K _ _ e l, sm_sc]
  rfl

/-- **one cell** -/
theorem cell (θ : R) (l : List A) (w0 : ∀ x, O.le K.zero (w x)) (h : ∀ x, x ∈ l → ∀ y, y ∈ l → O.le (K.mul θ (K.mul (V x x) (V y y))) (K.mul (V x y) (V x y))) :
    O.le (K.mul θ (K.mul (tr K w V l) (tr K w V l))) (hs K w V l) := by
  rw [tr_sq, ← sm_sc]
  refine sm_mo K O _ _ l (fun x hx => ?_)
  rw [← sm_sc]
  refine sm_mo K O _ _ l (fun y hy => ?_)
  refine of_cert K O _ _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ (w0 x) (w0 y)) (to_sub K O _ _ (h x hx y hy))) ?_
  lib_ring

theorem hs_t (w0 : ∀ x, O.le K.zero (w x)) (x y : A) : O.le K.zero (K.mul (K.mul (w x) (w y)) (K.mul (V x y) (V x y))) :=
  O.mul_nonneg _ _ (O.mul_nonneg _ _ (w0 x) (w0 y)) (TwistGap.sq0 K O _)

/-- the pairs in different cells only add -/
theorem hs_app (w0 : ∀ x, O.le K.zero (w x)) (l l' : List A) : O.le (K.add (hs K w V l) (hs K w V l')) (hs K w V (l ++ l')) := by
  have e : hs K w V (l ++ l') = K.add (K.add (hs K w V l) (sm K (fun x => sm K (fun y => K.mul (K.mul (w x) (w y)) (K.mul (V x y) (V x y))) l') l))
      (K.add (sm K (fun x => sm K (fun y => K.mul (K.mul (w x) (w y)) (K.mul (V x y) (V x y))) l) l') (hs K w V l')) := by
    unfold hs
    rw [sm_cg K _ _ (fun x => sm_app K (fun y => K.mul (K.mul (w x) (w y)) (K.mul (V x y) (V x y))) l' l) (l ++ l'), sm_app, sm_ad, sm_ad]
  have p : ∀ a b : List A, O.le K.zero (sm K (fun x => sm K (fun y => K.mul (K.mul (w x) (w y)) (K.mul (V x y) (V x y))) b) a) :=
    fun a b => sm_nn K O _ a (fun x _ => sm_nn K O _ b (fun y _ => hs_t K O w V w0 x y))
  rw [e]
  refine of_cert K O _ _ _ (nn_add K O _ _ (p l l') (p l' l)) ?_
  generalize sm K (fun x => sm K (fun y => K.mul (K.mul (w x) (w y)) (K.mul (V x y) (V x y))) l') l = a
  generalize sm K (fun x => sm K (fun y => K.mul (K.mul (w x) (w y)) (K.mul (V x y) (V x y))) l) l' = b
  lib_ring

theorem hs_cells (w0 : ∀ x, O.le K.zero (w x)) : ∀ C : List (List A), O.le (sm K (hs K w V) C) (hs K w V (li (fun c => c) C))
  | [] => O.le_refl _
  | c :: C => O.le_trans _ _ _ (of_cert K O _ _ _ (to_sub K O _ _ (hs_cells w0 C)) (by
      show K.add (K.add (hs K w V c) (hs K w V (li (fun c => c) C))) (K.neg (K.add (hs K w V c) (sm K (hs K w V) C))) = _
      lib_ring)) (hs_app K O w V w0 c (li (fun c => c) C))

theorem tr_cells : ∀ C : List (List A), tr K w V (li (fun c => c) C) = sm K (tr K w V) C
  | [] => rfl
  | c :: C => by
    show tr K w V (c ++ li (fun c => c) C) = K.add (tr K w V c) (sm K (tr K w V) C)
    rw [← tr_cells C]
    exact sm_app K _ _ c

/-- **the loss is at most the number of cells over the overlap** -/
theorem loss (h1 : O.le K.zero K.one) (θ : R) (t0 : O.le K.zero θ) (w0 : ∀ x, O.le K.zero (w x)) (C : List (List A))
    (h : ∀ c, c ∈ C → ∀ x, x ∈ c → ∀ y, y ∈ c → O.le (K.mul θ (K.mul (V x x) (V y y))) (K.mul (V x y) (V x y))) :
    O.le (K.mul θ (K.mul (tr K w V (li (fun c => c) C)) (tr K w V (li (fun c => c) C)))) (K.mul (cN K C.length) (hs K w V (li (fun c => c) C))) := by
  rw [tr_cells]
  have a := O.mul_nonneg _ _ t0 (to_sub K O _ _ (sq_cs K O (tr K w V) C))
  have b := sm_mo K O (fun c => K.mul θ (K.mul (tr K w V c) (tr K w V c))) (hs K w V) C (fun c hc => cell K O w V θ c w0 (h c hc))
  rw [sm_sc] at b
  have c := to_sub K O _ _ (O.le_trans _ _ _ b (hs_cells K O w V w0 C))
  have d := O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 C.length) c
  refine of_cert K O _ _ _ (nn_add K O _ _ a d) ?_
  generalize sm K (fun c => K.mul (tr K w V c) (tr K w V c)) C = x
  generalize sm K (tr K w V) C = y
  generalize hs K w V (li (fun c => c) C) = z
  generalize cN K C.length = n
  lib_ring

end

/-! ## the overlap -/

section
variable {A : Type}

/-- **the overlap of a kernel on a set**: what loss needs of one cell -/
def Ov (V : A → A → R) (θ : R) (P : A → Prop) : Prop := ∀ x, P x → ∀ y, P y → O.le (K.mul θ (K.mul (V x x) (V y y))) (K.mul (V x y) (V x y))

/-- **a weight of the end points cancels**: for V(x,y) = u(x) k(x,y) u(y) (u the spatial plaquettes, k the temporal ones) one step has
the overlap of k -/
theorem ov_split (k : A → A → R) (u : A → R) (θ : R) (P : A → Prop) (h : Ov K O k θ P) : Ov K O (fun x y => K.mul (u x) (K.mul (k x y) (u y))) θ P := fun x hx y hy => by
  refine of_cert K O _ _ _ (O.mul_nonneg _ _ (TwistGap.sq0 K O (K.mul (u x) (u y))) (to_sub K O _ _ (h x hx y hy))) ?_
  show K.add (K.mul (K.mul (u x) (K.mul (k x y) (u y))) (K.mul (u x) (K.mul (k x y) (u y))))
    (K.neg (K.mul θ (K.mul (K.mul (u x) (K.mul (k x x) (u x))) (K.mul (u y) (K.mul (k y y) (u y)))))) = _
  lib_ring

/-- the powers of a kernel on a list of weighted points -/
def pow (w : A → R) (V : A → A → R) (l : List A) : Nat → A → A → R
  | 0 => V
  | n + 1 => fun x y => sm K (fun z => K.mul (w z) (K.mul (V x z) (pow w V l n z y))) l

/-- **open**: the overlap of the T-th power on the cells of a division into N cells.  For one step ov_split removes the potential, but
the cells are then as small as one step of the kernel; for the time T ~ a of the box the cells may be larger by √T, and the potential
does not cancel. -/
def PowOv (w : A → R) (V : A → A → R) (T N : Nat) (θ : R) (C : List (List A)) : Prop :=
  C.length ≤ N ∧ ∀ c, c ∈ C → Ov K O (pow K w V (li (fun c => c) C) T) θ (fun x => x ∈ c)

/-- **what it gives** -/
theorem pow_loss (h1 : O.le K.zero K.one) (w : A → R) (V : A → A → R) (T N : Nat) (θ : R) (t0 : O.le K.zero θ) (w0 : ∀ x, O.le K.zero (w x)) (C : List (List A))
    (H : PowOv K O w V T N θ C) :
    O.le (K.mul θ (K.mul (tr K w (pow K w V (li (fun c => c) C) T) (li (fun c => c) C)) (tr K w (pow K w V (li (fun c => c) C) T) (li (fun c => c) C))))
      (K.mul (cN K N) (hs K w (pow K w V (li (fun c => c) C) T) (li (fun c => c) C))) := by
  have a := loss K O w (pow K w V (li (fun c => c) C) T) h1 θ t0 w0 C (fun c hc => H.2 c hc)
  have n := to_sub K O _ _ (SU2CharExp.cN_mono K O h1 _ _ H.1)
  have p : O.le K.zero (hs K w (pow K w V (li (fun c => c) C) T) (li (fun c => c) C)) :=
    sm_nn K O _ _ (fun x _ => sm_nn K O _ _ (fun y _ => hs_t K O w _ w0 x y))
  refine O.le_trans _ _ _ a (of_cert K O _ _ _ (O.mul_nonneg _ _ n p) ?_)
  generalize hs K w (pow K w V (li (fun c => c) C) T) (li (fun c => c) C) = z
  lib_ring

end

end CellLoss

#print axioms CellLoss.sq_cs
#print axioms CellLoss.cell
#print axioms CellLoss.hs_cells
#print axioms CellLoss.loss
#print axioms CellLoss.ov_split
#print axioms CellLoss.pow_loss

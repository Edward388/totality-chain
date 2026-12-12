/-
  FluidChain.lean
  From particles to a fluid: a lattice gas built from the chain (T15).

  Lean 4 core plus FTAChain (pairs, `swp`, `sel`/`sb`, `rem`, `pre`, `iter`,
  the laws of + and *) and FrobChain (`sumTo`). Proofs are hand-written terms,
  rewriting and case splits closed by `rfl`; no omega / simp / ring / decide /
  norm_num / linarith.

  The model (designed here):
  * a velocity component is one of three steps `m, z, p` (−1, 0, +1);
    a velocity is a pair of components (9 velocities in the plane);
  * space is the torus (Z/L)^2; a particle moves by `x ↦ rem L (x + (v+1) + (L-1))`;
  * the particles form a list, sorted by (cell, velocity) with insertion sort
    (`sel ∘ sb`, as `ins`/`isort` in FTAChain);
  * time is `iter n step`;
  * collision: the velocities in one cell form a sorted list (a multiset).
    It is replaced by the next multiset, in a fixed listing of all multisets
    of that size, with the same number, momentum and energy. Inside each such
    class this is a cyclic shift, so it is a bijection of the class.
    For two particles in one dimension the class is the pair and its swap,
    so the outcome is `id` or `swp` (`one_dim_id_or_swp`).
  Momentum components are carried shifted by one (`v + 1 ∈ {0,1,2}`), so every
  conserved quantity is a sum of natural numbers; the true momentum is the
  shifted one minus the particle number.

  Proved here (for every L, every configuration, every time):
    one_dim_id_or_swp              1D: same (P, E) ⇒ the pair or its swap
    cellColl_class, cons_*         the cell collision keeps N, Mx, My, E
    step_conserves, iter_conserves exact global conservation, all weights
    number/momentum_x/momentum_y/energy_conserved
    ind_balance                    the four cases of one particle
    stream_balance                 cell balance under streaming
    collideAll_cell, isort_cell    collisions and sorting keep every cell's sums
    cell_step                      one step:  A_c(t+1) + Out = A_c(t) + In
    cell_telescope                 T steps:   A_c(T) + Σ_t Out_t = A_c(0) + Σ_t In_t
    continuity, momentum_x, momentum_y, energy_cell   the four cell equations
-/
import FrobChain

namespace FluidChain
open FTAChain FrobChain

/-! ## Velocities -/

/-- One velocity component: −1, 0, +1. -/
inductive C3 where
  | m
  | z
  | p

/-- The component shifted by one: `v + 1`. -/
def sh : C3 → Nat
  | .m => 0
  | .z => 1
  | .p => 2

/-- The square of the component. -/
def sq : C3 → Nat
  | .m => 1
  | .z => 0
  | .p => 1

def c3Eq : C3 → C3 → Bool
  | .m, .m => true
  | .m, .z => false
  | .m, .p => false
  | .z, .m => false
  | .z, .z => true
  | .z, .p => false
  | .p, .m => false
  | .p, .z => false
  | .p, .p => true

/-- A velocity in the plane. -/
abbrev V := C3 × C3

def mass (_ : V) : Nat := 1
def mx (u : V) : Nat := sh u.1
def my (u : V) : Nat := sh u.2
def en (u : V) : Nat := sq u.1 + sq u.2

def idx (u : V) : Nat := 3 * sh u.1 + sh u.2

def vEq (u v : V) : Bool := c3Eq u.1 v.1 && c3Eq u.2 v.2

/-- The nine velocities, in `idx` order. -/
def allV : List V :=
  [(.m, .m), (.m, .z), (.m, .p), (.z, .m), (.z, .z), (.z, .p), (.p, .m), (.p, .z), (.p, .p)]

/-! ## Bool and Nat bookkeeping -/

theorem nat_beq_self : ∀ n : Nat, Nat.beq n n = true
  | 0 => rfl
  | n + 1 => nat_beq_self n

theorem ne_of_beq_false {a b : Nat} (h : Nat.beq a b = false) : a ≠ b := fun e =>
  Bool.noConfusion ((nat_beq_self b).symm.trans ((congrArg (fun t => Nat.beq t b) e).symm.trans h))

theorem and_true_l {a b : Bool} (h : (a && b) = true) : a = true := by
  cases a with
  | true => rfl
  | false => exact h

theorem and_true_r {a b : Bool} (h : (a && b) = true) : b = true := by
  cases a with
  | true => exact h
  | false => exact Bool.noConfusion h

/-! ## One dimension: two conserved quantities leave `id` or `swp` -/

/-- **1D collisions.** If `(c, e)` has the same momentum and energy as `(a, b)`,
    it is `(a, b)` or `swp (a, b)`. -/
theorem one_dim_id_or_swp (a b c e : C3)
    (hP : sh c + sh e = sh a + sh b) (hE : sq c + sq e = sq a + sq b) :
    (c, e) = (a, b) ∨ (c, e) = swp (a, b) := by
  cases a <;> cases b <;> cases c <;> cases e <;>
    first
    | exact Or.inl rfl
    | exact Or.inr rfl
    | exact absurd hP (ne_of_beq_false rfl)
    | exact absurd hE (ne_of_beq_false rfl)

/-! ## Multisets of velocities and the cell collision -/

def vsum (w : V → Nat) : List V → Nat
  | [] => 0
  | u :: us => w u + vsum w us

def rep (u : V) : Nat → List V
  | 0 => []
  | c + 1 => u :: rep u c

/-- All sorted lists of length `n` from the listed velocities (multisets). -/
def msets : List V → Nat → List (List V)
  | [], 0 => [[]]
  | [], _ + 1 => []
  | u :: us, n => (List.range (n + 1)).flatMap fun c => (msets us (n - c)).map fun M => rep u c ++ M

theorem msets_count : (msets allV 2).length = 45 ∧ (msets allV 3).length = 165 := ⟨rfl, rfl⟩

/-- Same number, momentum and energy. -/
def sameClass (M M' : List V) : Bool :=
  Nat.beq (vsum mass M) (vsum mass M') && Nat.beq (vsum mx M) (vsum mx M') &&
  Nat.beq (vsum my M) (vsum my M') && Nat.beq (vsum en M) (vsum en M')

def lEq : List V → List V → Bool
  | [], [] => true
  | [], _ :: _ => false
  | _ :: _, [] => false
  | u :: us, v :: vs => vEq u v && lEq us vs

def filt {A : Type} (p : A → Bool) : List A → List A
  | [] => []
  | a :: as => match p a with
    | true => a :: filt p as
    | false => filt p as

def headOr {A : Type} (d : A) : List A → A
  | [] => d
  | y :: _ => y

/-- The element after `x` in `cls`, wrapping round to the first. -/
def nextAfter (x : List V) (cls : List (List V)) : List (List V) → List V
  | [] => x
  | y :: ys => match lEq y x with
    | true => headOr (headOr x cls) ys
    | false => nextAfter x cls ys

/-- **The cell collision.** The next multiset of the same size with the same
    number, momentum and energy. -/
def cellColl (M : List V) : List V :=
  let cls := filt (sameClass M) (msets allV (vsum mass M))
  nextAfter M cls cls

/-- Every element satisfies `P`. -/
def AllP {A : Type} (P : A → Prop) : List A → Prop
  | [] => True
  | a :: as => P a ∧ AllP P as

theorem allP_filt {A : Type} (p : A → Bool) : ∀ l : List A, AllP (fun a => p a = true) (filt p l)
  | [] => trivial
  | a :: as => by
    show AllP (fun a => p a = true) (match p a with
      | true => a :: filt p as
      | false => filt p as)
    cases h : p a with
    | true => exact ⟨h, allP_filt p as⟩
    | false => exact allP_filt p as

theorem headOr_P {A : Type} (P : A → Prop) (d : A) (hd : P d) : ∀ l, AllP P l → P (headOr d l)
  | [], _ => hd
  | _ :: _, h => h.1

theorem nextAfter_P (P : List V → Prop) (x : List V) (cls : List (List V)) (hx : P x)
    (hc : AllP P cls) : ∀ l, AllP P l → P (nextAfter x cls l)
  | [], _ => hx
  | y :: ys, h => by
    show P (match lEq y x with
      | true => headOr (headOr x cls) ys
      | false => nextAfter x cls ys)
    cases lEq y x with
    | true => exact headOr_P P _ (headOr_P P x hx cls hc) ys h.2
    | false => exact nextAfter_P P x cls hx hc ys h.2

theorem sameClass_self (M : List V) : sameClass M M = true := by
  show (Nat.beq (vsum mass M) (vsum mass M) && Nat.beq (vsum mx M) (vsum mx M) &&
    Nat.beq (vsum my M) (vsum my M) && Nat.beq (vsum en M) (vsum en M)) = true
  rw [nat_beq_self, nat_beq_self, nat_beq_self, nat_beq_self]
  rfl

theorem cellColl_class (M : List V) : sameClass M (cellColl M) = true :=
  nextAfter_P (fun M' => sameClass M M' = true) M _ (sameClass_self M)
    (allP_filt _ _) _ (allP_filt _ _)

/-- A weight is kept by every cell collision. -/
def CellCons (w : V → Nat) : Prop := ∀ M, vsum w (cellColl M) = vsum w M

theorem cons_mass : CellCons mass := fun M =>
  (Nat.eq_of_beq_eq_true (and_true_l (and_true_l (and_true_l (cellColl_class M))))).symm

theorem cons_mx : CellCons mx := fun M =>
  (Nat.eq_of_beq_eq_true (and_true_r (and_true_l (and_true_l (cellColl_class M))))).symm

theorem cons_my : CellCons my := fun M =>
  (Nat.eq_of_beq_eq_true (and_true_r (and_true_l (cellColl_class M)))).symm

theorem cons_en : CellCons en := fun M =>
  (Nat.eq_of_beq_eq_true (and_true_r (cellColl_class M))).symm

/-- Head-on pairs turn by a right angle; a moving pair hands its motion to a
    rest particle; a head-on pair with a rest particle turns as a whole. -/
theorem coll_examples :
    (cellColl [(.m, .z), (.p, .z)]).map idx = [3, 5] ∧
    (cellColl [(.z, .p), (.p, .z)]).map idx = [4, 8] ∧
    (cellColl [(.m, .z), (.z, .z), (.p, .z)]).map idx = [3, 4, 5] := ⟨rfl, rfl, rfl⟩

/-! ## Particles, streaming, sorting, grouping -/

structure Pt where
  x : Nat
  y : Nat
  v : V

/-- One step along a component on the circle `Z/L`: `x + v` with `v + 1 = sh`. -/
def move (L : Nat) (x : Nat) (c : C3) : Nat := rem L (x + sh c + pre L)

def stream (L : Nat) (q : Pt) : Pt := ⟨move L q.x q.v.1, move L q.y q.v.2, q.v⟩

/-- Sort key: cell first, then velocity. -/
def key (L : Nat) (q : Pt) : Nat := (q.x * L + q.y) * 9 + idx q.v

/-- Insertion, as `ins` in FTAChain. -/
def insP (L : Nat) (q : Pt) : List Pt → List Pt
  | [] => [q]
  | r :: m => sel (sb (key L q) (key L r)) (q :: r :: m) (r :: insP L q m)

def isortP (L : Nat) : List Pt → List Pt
  | [] => []
  | q :: m => insP L q (isortP L m)

def sameCell (q r : Pt) : Bool := Nat.beq q.x r.x && Nat.beq q.y r.y

/-- The velocities of the leading run in `q`'s cell, and what follows. -/
def runOf (q : Pt) : List Pt → List V × List Pt
  | [] => ([], [])
  | r :: m => match sameCell q r with
    | true => ((r.v :: (runOf q m).1), (runOf q m).2)
    | false => ([], r :: m)

/-- Put velocities into `q`'s cell. -/
def emit (q : Pt) : List V → List Pt
  | [] => []
  | v :: vs => ⟨q.x, q.y, v⟩ :: emit q vs

/-- Collide every cell (fuel `f`: at most `f` cells). -/
def collideAll : Nat → List Pt → List Pt
  | 0, l => l
  | _ + 1, [] => []
  | f + 1, q :: m => emit q (cellColl (q.v :: (runOf q m).1)) ++ collideAll f (runOf q m).2

/-- **One time step**: stream, sort, collide every cell. -/
def step (L : Nat) (ps : List Pt) : List Pt :=
  collideAll ps.length (isortP L (ps.map (stream L)))

/-! ## Sums over particles -/

def lsum (f : Pt → Nat) : List Pt → Nat
  | [] => 0
  | q :: m => f q + lsum f m

theorem lsum_ext (f g : Pt → Nat) (h : ∀ q, f q = g q) : ∀ l, lsum f l = lsum g l
  | [] => rfl
  | q :: m => by
    show f q + lsum f m = g q + lsum g m
    rw [h q, lsum_ext f g h m]

theorem lsum_add (f g : Pt → Nat) : ∀ l, lsum (fun q => f q + g q) l = lsum f l + lsum g l
  | [] => rfl
  | q :: m => by
    show f q + g q + lsum (fun q => f q + g q) m = f q + lsum f m + (g q + lsum g m)
    rw [lsum_add f g m]
    exact mid4 _ _ _ _

theorem lsum_map (f : Pt → Nat) (g : Pt → Pt) : ∀ l, lsum f (l.map g) = lsum (fun q => f (g q)) l
  | [] => rfl
  | q :: m => by
    show f (g q) + lsum f (m.map g) = f (g q) + lsum (fun q => f (g q)) m
    rw [lsum_map f g m]

theorem lsum_append (f : Pt → Nat) : ∀ a b : List Pt, lsum f (a ++ b) = lsum f a + lsum f b
  | [], b => (nzero_add _).symm
  | q :: a, b => by
    show f q + lsum f (a ++ b) = f q + lsum f a + lsum f b
    rw [lsum_append f a b, nadd_assoc]

theorem lsum_ins (f : Pt → Nat) (L : Nat) (q : Pt) : ∀ l, lsum f (insP L q l) = f q + lsum f l
  | [] => rfl
  | r :: m => by
    show lsum f (sel (sb (key L q) (key L r)) (q :: r :: m) (r :: insP L q m)) = f q + (f r + lsum f m)
    cases sb (key L q) (key L r) with
    | zero => rfl
    | succ k =>
      show f r + lsum f (insP L q m) = f q + (f r + lsum f m)
      rw [lsum_ins f L q m]
      exact nadd_left_comm _ _ _

theorem lsum_isort (f : Pt → Nat) (L : Nat) : ∀ l, lsum f (isortP L l) = lsum f l
  | [] => rfl
  | q :: m => by
    show lsum f (insP L q (isortP L m)) = f q + lsum f m
    rw [lsum_ins, lsum_isort f L m]

/-! ## Cells -/

def ind : Bool → Nat
  | true => 1
  | false => 0

/-- The particle is in cell `(cx, cy)`. -/
def atC (cx cy : Nat) (q : Pt) : Bool := Nat.beq q.x cx && Nat.beq q.y cy

/-- The amount of weight `w` in cell `(cx, cy)`. -/
def cellSum (cx cy : Nat) (w : V → Nat) (l : List Pt) : Nat :=
  lsum (fun q => ind (atC cx cy q) * w q.v) l

/-- The weight carried by all particles: the whole torus. -/
def total (w : V → Nat) (l : List Pt) : Nat := lsum (fun q => w q.v) l

theorem atC_same (cx cy : Nat) (q r : Pt) (h : sameCell q r = true) : atC cx cy r = atC cx cy q := by
  have hx : q.x = r.x := Nat.eq_of_beq_eq_true (and_true_l h)
  have hy : q.y = r.y := Nat.eq_of_beq_eq_true (and_true_r h)
  show (Nat.beq r.x cx && Nat.beq r.y cy) = (Nat.beq q.x cx && Nat.beq q.y cy)
  rw [hx, hy]

/-- A weight on particles that, inside one cell, only sees the velocity:
    `F q = k * w q.v` with `k` the same for all particles in `q`'s cell. -/
theorem emit_sum (F : Pt → Nat) (w : V → Nat) (q : Pt) (k : Nat)
    (hF : ∀ v, F ⟨q.x, q.y, v⟩ = k * w v) : ∀ vs, lsum F (emit q vs) = k * vsum w vs
  | [] => (Nat.mul_zero k).symm
  | v :: vs => by
    show F ⟨q.x, q.y, v⟩ + lsum F (emit q vs) = k * (w v + vsum w vs)
    rw [hF v, emit_sum F w q k hF vs, nleft_distrib]

theorem run_sum (F : Pt → Nat) (w : V → Nat) (q : Pt) (k : Nat)
    (hF : ∀ r, sameCell q r = true → F r = k * w r.v) :
    ∀ m, lsum F m = k * vsum w (runOf q m).1 + lsum F (runOf q m).2
  | [] => rfl
  | r :: m => by
    show F r + lsum F m = k * vsum w (match sameCell q r with
        | true => ((r.v :: (runOf q m).1), (runOf q m).2)
        | false => ([], r :: m)).1
      + lsum F (match sameCell q r with
        | true => ((r.v :: (runOf q m).1), (runOf q m).2)
        | false => ([], r :: m)).2
    cases h : sameCell q r with
    | true =>
      show F r + lsum F m = k * (w r.v + vsum w (runOf q m).1) + lsum F (runOf q m).2
      rw [hF r h, run_sum F w q k hF m, nleft_distrib, nadd_assoc]
    | false =>
      show F r + lsum F m = k * 0 + (F r + lsum F m)
      rw [Nat.mul_zero, nzero_add]

/-- Collisions keep any weight of the form `k(cell) * w(velocity)` when `w` is
    kept by every cell collision. -/
theorem collideAll_sum (F : Pt → Nat) (w : V → Nat) (hw : CellCons w)
    (kc : Pt → Nat)
    (hF : ∀ q r, sameCell q r = true → F r = kc q * w r.v)
    (hE : ∀ q v, F ⟨q.x, q.y, v⟩ = kc q * w v) :
    ∀ f l, lsum F (collideAll f l) = lsum F l
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | f + 1, q :: m => by
    show lsum F (emit q (cellColl (q.v :: (runOf q m).1)) ++ collideAll f (runOf q m).2) = F q + lsum F m
    rw [lsum_append, emit_sum F w q (kc q) (hE q), hw, collideAll_sum F w hw kc hF hE f,
      run_sum F w q (kc q) (hF q) m]
    show kc q * (w q.v + vsum w (runOf q m).1) + _ = F ⟨q.x, q.y, q.v⟩ + _
    rw [hE q q.v, nleft_distrib, nadd_assoc]

theorem sameCell_refl (q : Pt) : sameCell q q = true := by
  show (Nat.beq q.x q.x && Nat.beq q.y q.y) = true
  rw [nat_beq_self, nat_beq_self]
  rfl

/-! ## Exact global conservation -/

theorem collideAll_total (w : V → Nat) (hw : CellCons w) (f : Nat) (l : List Pt) :
    total w (collideAll f l) = total w l :=
  collideAll_sum (fun q => w q.v) w hw (fun _ => 1)
    (fun _ r _ => (Nat.one_mul (w r.v)).symm) (fun _ v => (Nat.one_mul (w v)).symm) f l

/-- **One step conserves every collision-kept weight**, for every L and every
    configuration. -/
theorem step_conserves (w : V → Nat) (hw : CellCons w) (L : Nat) (ps : List Pt) :
    total w (step L ps) = total w ps := by
  show total w (collideAll ps.length (isortP L (ps.map (stream L)))) = _
  rw [collideAll_total w hw]
  show lsum _ (isortP L (ps.map (stream L))) = _
  rw [lsum_isort, lsum_map]
  rfl

/-- **Exact conservation at every time** (`iter n`). -/
theorem iter_conserves (w : V → Nat) (hw : CellCons w) (L : Nat) (ps : List Pt) :
    ∀ n : Nat, total w (iter n (step L) ps) = total w ps
  | 0 => rfl
  | n + 1 => (step_conserves w hw L (iter n (step L) ps)).trans (iter_conserves w hw L ps n)

theorem number_conserved (L n : Nat) (ps : List Pt) :
    total mass (iter n (step L) ps) = total mass ps := iter_conserves mass cons_mass L ps n

theorem momentum_x_conserved (L n : Nat) (ps : List Pt) :
    total mx (iter n (step L) ps) = total mx ps := iter_conserves mx cons_mx L ps n

theorem momentum_y_conserved (L n : Nat) (ps : List Pt) :
    total my (iter n (step L) ps) = total my ps := iter_conserves my cons_my L ps n

theorem energy_conserved (L n : Nat) (ps : List Pt) :
    total en (iter n (step L) ps) = total en ps := iter_conserves en cons_en L ps n

/-! ## Cell balance -/

/-- Weight leaving the cell in the streaming of one step. -/
def outF (L cx cy : Nat) (w : V → Nat) (l : List Pt) : Nat :=
  lsum (fun q => ind (atC cx cy q && !(atC cx cy (stream L q))) * w q.v) l

/-- Weight entering the cell in the streaming of one step. -/
def inF (L cx cy : Nat) (w : V → Nat) (l : List Pt) : Nat :=
  lsum (fun q => ind (!(atC cx cy q) && atC cx cy (stream L q)) * w q.v) l

/-- One particle, four cases: `[after] + [leaves] = [before] + [enters]`. -/
theorem ind_balance (b1 b2 : Bool) : ind b2 + ind (b1 && !b2) = ind b1 + ind (!b1 && b2) := by
  cases b1 <;> cases b2 <;> rfl

theorem stream_balance (L cx cy : Nat) (w : V → Nat) (l : List Pt) :
    cellSum cx cy w (l.map (stream L)) + outF L cx cy w l = cellSum cx cy w l + inF L cx cy w l := by
  show lsum (fun q => ind (atC cx cy q) * w q.v) (l.map (stream L)) + outF L cx cy w l = _
  rw [lsum_map]
  show lsum (fun q => ind (atC cx cy (stream L q)) * w q.v) l
      + lsum (fun q => ind (atC cx cy q && !(atC cx cy (stream L q))) * w q.v) l
    = lsum (fun q => ind (atC cx cy q) * w q.v) l
      + lsum (fun q => ind (!(atC cx cy q) && atC cx cy (stream L q)) * w q.v) l
  rw [← lsum_add, ← lsum_add]
  apply lsum_ext
  intro q
  rw [← nright_distrib, ← nright_distrib, ind_balance]

/-- Collisions keep every cell's amount of every collision-kept weight. -/
theorem collideAll_cell (cx cy : Nat) (w : V → Nat) (hw : CellCons w) (f : Nat) (l : List Pt) :
    cellSum cx cy w (collideAll f l) = cellSum cx cy w l :=
  collideAll_sum (fun q => ind (atC cx cy q) * w q.v) w hw (fun q => ind (atC cx cy q))
    (fun q r h => by
      show ind (atC cx cy r) * w r.v = ind (atC cx cy q) * w r.v
      rw [atC_same cx cy q r h])
    (fun _ _ => rfl) f l

theorem isort_cell (cx cy : Nat) (w : V → Nat) (L : Nat) (l : List Pt) :
    cellSum cx cy w (isortP L l) = cellSum cx cy w l := lsum_isort _ L l

/-- **Cell balance for one step**: `A_c(t+1) + Out_c(t) = A_c(t) + In_c(t)`. -/
theorem cell_step (L cx cy : Nat) (w : V → Nat) (hw : CellCons w) (l : List Pt) :
    cellSum cx cy w (step L l) + outF L cx cy w l = cellSum cx cy w l + inF L cx cy w l := by
  show cellSum cx cy w (collideAll l.length (isortP L (l.map (stream L)))) + _ = _
  rw [collideAll_cell cx cy w hw, isort_cell]
  exact stream_balance L cx cy w l

/-- **Telescoping in time**:
    `A_c(T) + Σ_{t<T} Out_c(t) = A_c(0) + Σ_{t<T} In_c(t)`. -/
theorem cell_telescope (L cx cy : Nat) (w : V → Nat) (hw : CellCons w) (ps : List Pt) :
    ∀ T : Nat, cellSum cx cy w (iter T (step L) ps)
        + sumTo T (fun t => outF L cx cy w (iter t (step L) ps))
      = cellSum cx cy w ps + sumTo T (fun t => inF L cx cy w (iter t (step L) ps))
  | 0 => rfl
  | T + 1 => by
    have ih := cell_telescope L cx cy w hw ps T
    have hs := cell_step L cx cy w hw (iter T (step L) ps)
    show cellSum cx cy w (step L (iter T (step L) ps))
        + (sumTo T (fun t => outF L cx cy w (iter t (step L) ps)) + outF L cx cy w (iter T (step L) ps))
      = cellSum cx cy w ps
        + (sumTo T (fun t => inF L cx cy w (iter t (step L) ps)) + inF L cx cy w (iter T (step L) ps))
    rw [nadd_comm (sumTo T _) (outF L cx cy w (iter T (step L) ps)), ← nadd_assoc, hs,
      nadd_right_comm, ih, nadd_assoc]

/-- The cell continuity equation (mass weight). -/
theorem continuity (L cx cy : Nat) (ps : List Pt) (T : Nat) :
    cellSum cx cy mass (iter T (step L) ps)
        + sumTo T (fun t => outF L cx cy mass (iter t (step L) ps))
      = cellSum cx cy mass ps + sumTo T (fun t => inF L cx cy mass (iter t (step L) ps)) :=
  cell_telescope L cx cy mass cons_mass ps T

/-- The cell momentum equation, x component (shifted momentum weight). -/
theorem momentum_x (L cx cy : Nat) (ps : List Pt) (T : Nat) :
    cellSum cx cy mx (iter T (step L) ps)
        + sumTo T (fun t => outF L cx cy mx (iter t (step L) ps))
      = cellSum cx cy mx ps + sumTo T (fun t => inF L cx cy mx (iter t (step L) ps)) :=
  cell_telescope L cx cy mx cons_mx ps T

/-- The cell momentum equation, y component. -/
theorem momentum_y (L cx cy : Nat) (ps : List Pt) (T : Nat) :
    cellSum cx cy my (iter T (step L) ps)
        + sumTo T (fun t => outF L cx cy my (iter t (step L) ps))
      = cellSum cx cy my ps + sumTo T (fun t => inF L cx cy my (iter t (step L) ps)) :=
  cell_telescope L cx cy my cons_my ps T

/-- The cell energy equation. -/
theorem energy_cell (L cx cy : Nat) (ps : List Pt) (T : Nat) :
    cellSum cx cy en (iter T (step L) ps)
        + sumTo T (fun t => outF L cx cy en (iter t (step L) ps))
      = cellSum cx cy en ps + sumTo T (fun t => inF L cx cy en (iter t (step L) ps)) :=
  cell_telescope L cx cy en cons_en ps T

/-! ## A concrete run (the same run is repeated in numeric_fluid.py) -/

def demo : List Pt :=
  [⟨0, 0, (.p, .z)⟩, ⟨2, 0, (.m, .z)⟩, ⟨1, 3, (.z, .p)⟩, ⟨3, 1, (.p, .p)⟩, ⟨1, 1, (.z, .z)⟩]

def enc (q : Pt) : Nat × Nat × Nat := (q.x, q.y, idx q.v)

set_option maxRecDepth 100000 in
theorem demo_run :
    total mass (iter 6 (step 4) demo) = 5 ∧ total mx (iter 6 (step 4) demo) = 6 ∧
    total my (iter 6 (step 4) demo) = 7 ∧ total en (iter 6 (step 4) demo) = 5 :=
  ⟨rfl, rfl, rfl, rfl⟩

set_option maxRecDepth 100000 in
theorem demo_final : (iter 6 (step 4) demo).map enc = [(1, 1, 4), (1, 1, 5), (1, 1, 5), (1, 3, 5), (1, 3, 6)] := rfl

end FluidChain

#print axioms FluidChain.nat_beq_self
#print axioms FluidChain.ne_of_beq_false
#print axioms FluidChain.and_true_l
#print axioms FluidChain.and_true_r
#print axioms FluidChain.one_dim_id_or_swp
#print axioms FluidChain.msets_count
#print axioms FluidChain.allP_filt
#print axioms FluidChain.headOr_P
#print axioms FluidChain.nextAfter_P
#print axioms FluidChain.sameClass_self
#print axioms FluidChain.cellColl_class
#print axioms FluidChain.cons_mass
#print axioms FluidChain.cons_mx
#print axioms FluidChain.cons_my
#print axioms FluidChain.cons_en
#print axioms FluidChain.coll_examples
#print axioms FluidChain.lsum_ext
#print axioms FluidChain.lsum_add
#print axioms FluidChain.lsum_map
#print axioms FluidChain.lsum_append
#print axioms FluidChain.lsum_ins
#print axioms FluidChain.lsum_isort
#print axioms FluidChain.atC_same
#print axioms FluidChain.emit_sum
#print axioms FluidChain.run_sum
#print axioms FluidChain.collideAll_sum
#print axioms FluidChain.sameCell_refl
#print axioms FluidChain.collideAll_total
#print axioms FluidChain.step_conserves
#print axioms FluidChain.iter_conserves
#print axioms FluidChain.number_conserved
#print axioms FluidChain.momentum_x_conserved
#print axioms FluidChain.momentum_y_conserved
#print axioms FluidChain.energy_conserved
#print axioms FluidChain.ind_balance
#print axioms FluidChain.stream_balance
#print axioms FluidChain.collideAll_cell
#print axioms FluidChain.isort_cell
#print axioms FluidChain.cell_step
#print axioms FluidChain.cell_telescope
#print axioms FluidChain.continuity
#print axioms FluidChain.momentum_x
#print axioms FluidChain.momentum_y
#print axioms FluidChain.energy_cell
#print axioms FluidChain.demo_run
#print axioms FluidChain.demo_final

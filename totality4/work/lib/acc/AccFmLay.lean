/-
  lib/acc/AccFmLay.lean — T46 shared library, P vs NP cell 5' (round 1526, S5-b step 2). The node table of an ACC0
  formula (LibAccFmTab) as a layered circuit in the exact-sum model of LibAccW5SplitG. Gate 2 j + b carries node j's
  value (b = 0) or its negation (b = 1). The first layer reads the inputs (a variable node: one wire to its input; other
  nodes: constant gates); every later layer applies each node's rule to the previous layer: a variable node copies its
  own gate, an and node is [sum of the negated child literals = 0], an or node [sum of the child literals != 0], a mod m
  node [md m (sum of the child literals) != 0], with a child read once per occurrence (weights cntL).
    gval, gi, ngi, cntL, sumL, sumB          gate values and the weighted sums
    gsum_cntL                                the weighted sum over a layer is the sum over the child list
    allR_sum, anyR_sum, cntR_md              and/or/mod node values from the sums (md has the same wrap as cntM)
    wF, hF, wL, hL, lay1_ok, layL_ok         the first layer and the later layers compute val round by round
    rep, circ, circ_ok                       1 + t layers compute round t + 1 of every node below N
  Lean 4 core only, hand proofs, no axioms.
-/
import lib.acc.AccFmTab
import lib.acc.AccW5SplitG
namespace LibAccFmLay
set_option autoImplicit false
open LibMod (md dv)
open LibAccDep2Sep (gsum gsum_congr)
open LibAccFmTab (Node Tab lit allR anyR cntR nzB nodeV val WF allL allL_mono lit_neg)
open LibAccW5SplitG (layG upG)
open LibAccDepGen (Lay)
open Found.Pnp815 (wrapM)

def bI (b : Bool) : Nat := cond b 1 0
def isZ (n : Nat) : Bool := Nat.beq n 0

/-- literal gate of a child reference, and of its negation. -/
def gi (c : Nat × Bool) : Nat := 2 * c.1 + bI c.2
def ngi (c : Nat × Bool) : Nat := 2 * c.1 + bI (!c.2)

/-- gate value after round t: gate 2 j + b is node j's value, negated when b = 1. -/
def gval (x : Nat → Bool) (T : Tab) (t i : Nat) : Nat := bI (lit (val x T t) (dv 2 i, Nat.beq (md 2 i) 1))

def cntL (f : Nat × Bool → Nat) (t : Nat) : List (Nat × Bool) → Nat
  | [] => 0
  | c :: l => cntL f t l + cond (Nat.beq t (f c)) 1 0

def sumL (v : Nat → Nat) (f : Nat × Bool → Nat) : List (Nat × Bool) → Nat
  | [] => 0
  | c :: l => sumL v f l + v (f c)

def sumB (p : Nat × Bool → Bool) : List (Nat × Bool) → Nat
  | [] => 0
  | c :: l => sumB p l + bI (p c)

theorem two_pos : (0 : Nat) < 2 := Nat.zero_lt_succ 1

theorem bI_lt : ∀ b : Bool, bI b < 2
  | false => Nat.zero_lt_succ 1
  | true => Nat.lt_succ_self 1

theorem gval_at (x : Nat → Bool) (T : Tab) (t : Nat) (j : Nat) (b : Bool) :
    gval x T t (2 * j + bI b) = bI (lit (val x T t) (j, b)) := by
  have u := LibMod.md_unique (bI_lt b) (show 2 * j + bI b = 2 * j + bI b from rfl)
  show bI (lit (val x T t) (dv 2 (2 * j + bI b), Nat.beq (md 2 (2 * j + bI b)) 1)) = _
  rw [u.1, u.2]
  cases b <;> rfl

theorem gval_gi (x : Nat → Bool) (T : Tab) (t : Nat) (c : Nat × Bool) : gval x T t (gi c) = bI (lit (val x T t) c) :=
  gval_at x T t c.1 c.2

theorem gval_ngi (x : Nat → Bool) (T : Tab) (t : Nat) (c : Nat × Bool) :
    gval x T t (ngi c) = bI (!(lit (val x T t) c)) := by
  show gval x T t (2 * c.1 + bI (!c.2)) = _
  rw [gval_at x T t c.1 (!c.2), lit_neg]

theorem gsum_add (a b : Nat → Nat) : ∀ R, gsum (fun t => a t + b t) R = gsum a R + gsum b R
  | 0 => rfl
  | R + 1 => by
    show gsum (fun t => a t + b t) R + (a R + b R) = (gsum a R + a R) + (gsum b R + b R)
    rw [gsum_add a b R]
    generalize gsum a R = A; generalize gsum b R = B; generalize a R = x; generalize b R = y
    lib_nat

theorem gsum_pt (v : Nat → Nat) (a : Nat) : ∀ R, a < R → gsum (fun t => cond (Nat.beq t a) 1 0 * v t) R = v a
  | 0, h => absurd h (Nat.not_lt_zero a)
  | R + 1, h => by
    show gsum (fun t => cond (Nat.beq t a) 1 0 * v t) R + cond (Nat.beq R a) 1 0 * v R = v a
    cases e : Nat.beq R a with
    | true =>
      have ra : R = a := LibMod.beq_true e
      have z : gsum (fun t => cond (Nat.beq t a) 1 0 * v t) R = 0 :=
        zero_below v a R (fun t ht => by rw [← ra]; exact LibAccFmTab.beq_lt ht)
      rw [z, ra]; show 0 + 1 * v a = v a; rw [Nat.zero_add, Nat.one_mul]
    | false =>
      have hr : a < R := by
        cases Nat.lt_or_ge a R with
        | inl l => exact l
        | inr g =>
          have : R = a := Nat.le_antisymm g (Nat.le_of_lt_succ h)
          rw [this, LibMod.beq_self] at e; exact nomatch e
      rw [gsum_pt v a R hr]; show v a + 0 * v R = v a; rw [Nat.zero_mul]; exact Nat.add_zero _
where
  zero_below (v : Nat → Nat) (a : Nat) : ∀ R, (∀ t, t < R → Nat.beq t a = false) →
      gsum (fun t => cond (Nat.beq t a) 1 0 * v t) R = 0
    | 0, _ => rfl
    | R + 1, h => by
      show gsum (fun t => cond (Nat.beq t a) 1 0 * v t) R + cond (Nat.beq R a) 1 0 * v R = 0
      rw [zero_below v a R (fun t ht => h t (Nat.lt_succ_of_lt ht)), h R (Nat.lt_succ_self R)]
      show 0 + 0 * v R = 0; rw [Nat.zero_mul]

/-- **gsum_cntL.** The weighted sum over a layer with child weights is the sum over the child list. -/
theorem gsum_cntL (v : Nat → Nat) (f : Nat × Bool → Nat) (R : Nat) :
    ∀ cs, allL (fun c => f c < R) cs → gsum (fun t => cntL f t cs * v t) R = sumL v f cs
  | [], _ => LibAccFmTab.allL_mono (fun _ => True) (fun _ => True) (fun _ _ => True.intro) [] True.intro |> fun _ =>
      zero R
  | c :: l, h => by
    have e : ∀ t, cntL f t (c :: l) * v t = cntL f t l * v t + cond (Nat.beq t (f c)) 1 0 * v t := fun t => by
      show (cntL f t l + cond (Nat.beq t (f c)) 1 0) * v t = _
      generalize cntL f t l = A; generalize cond (Nat.beq t (f c)) 1 0 = B; generalize v t = V
      lib_nat
    rw [gsum_congr _ _ R (fun t _ => e t), gsum_add, gsum_cntL v f R l h.2, gsum_pt v (f c) R h.1]
    rfl
where
  zero : ∀ R, gsum (fun t => cntL f t [] * v t) R = 0
    | 0 => rfl
    | R + 1 => by show gsum (fun t => cntL f t [] * v t) R + 0 * v R = 0; rw [zero R, Nat.zero_mul]

theorem sumL_ngi (x : Nat → Bool) (T : Tab) (t : Nat) :
    ∀ cs, sumL (gval x T t) ngi cs = sumB (fun c => !(lit (val x T t) c)) cs
  | [] => rfl
  | c :: l => by
    show sumL (gval x T t) ngi l + gval x T t (ngi c) = sumB _ l + bI (!(lit (val x T t) c))
    rw [sumL_ngi x T t l, gval_ngi]

theorem sumL_gi (x : Nat → Bool) (T : Tab) (t : Nat) :
    ∀ cs, sumL (gval x T t) gi cs = sumB (fun c => lit (val x T t) c) cs
  | [] => rfl
  | c :: l => by
    show sumL (gval x T t) gi l + gval x T t (gi c) = sumB _ l + bI (lit (val x T t) c)
    rw [sumL_gi x T t l, gval_gi]

theorem allR_sum (v : Nat → Bool) : ∀ cs, allR v cs = isZ (sumB (fun c => !(lit v c)) cs)
  | [] => rfl
  | c :: l => by
    show (lit v c && allR v l) = isZ (sumB (fun c => !(lit v c)) l + bI (!(lit v c)))
    rw [allR_sum v l]
    cases lit v c with
    | true => show isZ _ = isZ (sumB _ l + 0); rfl
    | false => show false = Nat.beq (sumB _ l + 1) 0; rfl

theorem anyR_sum (v : Nat → Bool) : ∀ cs, anyR v cs = nzB (sumB (fun c => lit v c) cs)
  | [] => rfl
  | c :: l => by
    show (lit v c || anyR v l) = nzB (sumB (fun c => lit v c) l + bI (lit v c))
    rw [anyR_sum v l]
    cases lit v c with
    | true => rfl
    | false => rfl

/-- **cntR_md.** The wrapping counter of a mod m node is md m of the number of true literals (md wraps the same way). -/
theorem cntR_md (v : Nat → Bool) (m : Nat) : ∀ cs, cntR v m cs = md m (sumB (fun c => lit v c) cs)
  | [] => rfl
  | c :: l => by
    show cond (lit v c) (wrapM m (cntR v m l + 1)) (cntR v m l) = md m (sumB (fun c => lit v c) l + bI (lit v c))
    rw [cntR_md v m l]
    cases lit v c with
    | false => rfl
    | true =>
      show wrapM m (md m (sumB (fun c => lit v c) l) + 1) = cond (Nat.beq (md m (sumB (fun c => lit v c) l) + 1) m) 0 _
      show (match Nat.beq (md m (sumB (fun c => lit v c) l) + 1) m with
        | true => 0
        | false => md m (sumB (fun c => lit v c) l) + 1) = _
      cases Nat.beq (md m (sumB (fun c => lit v c) l) + 1) m <;> rfl

/-- weights and rule of a node in a later layer (gate 2 j + b of node j). -/
def wNode (n : Node) (j t : Nat) : Nat :=
  match n with
  | (0, _, _) => cond (Nat.beq t (2 * j)) 1 0
  | (1, _, cs) => cntL ngi t cs
  | (2, _, cs) => cntL gi t cs
  | (_ + 3, _, cs) => cntL gi t cs

def pNode (n : Node) (s : Nat) : Bool :=
  match n with
  | (0, _, _) => nzB s
  | (1, _, _) => isZ s
  | (2, _, _) => nzB s
  | (_ + 3, m, _) => nzB (md m s)

/-- weights and rule of a node in the first layer: a variable reads its input, other nodes are constant. -/
def wFn (n : Node) (t : Nat) : Nat :=
  match n with
  | (0, a, _) => cond (Nat.beq t a) 1 0
  | (_ + 1, _, _) => 0

def pF (n : Node) (s : Nat) : Bool :=
  match n with
  | (0, _, _) => nzB s
  | (k + 1, a, cs) => nodeV (fun _ => false) (fun _ => false) (k + 1, a, cs)

def sgn (i : Nat) (p : Bool) : Nat := bI (cond (Nat.beq (md 2 i) 1) (!p) p)

def wF (T : Tab) (i t : Nat) : Nat := wFn (T.2 (dv 2 i)) t
def hF (T : Tab) (i s : Nat) : Nat := sgn i (pF (T.2 (dv 2 i)) s)
def wL (T : Tab) (i t : Nat) : Nat := wNode (T.2 (dv 2 i)) (dv 2 i) t
def hL (T : Tab) (i s : Nat) : Nat := sgn i (pNode (T.2 (dv 2 i)) s)

theorem gval_sgn (x : Nat → Bool) (T : Tab) (t i : Nat) : gval x T t i = sgn i (val x T t (dv 2 i)) := rfl

theorem nzB_bI : ∀ b : Bool, nzB (bI b) = b
  | true => rfl
  | false => rfl

theorem dv2_lt (i N : Nat) (h : i < 2 * N) : dv 2 i < N :=
  LibAccW5Split.lt_of_mul 2 (dv 2 i) i (md 2 i) N (LibMod.spec 2 i) h

theorem gi_lt (c : Nat × Bool) (N : Nat) (h : c.1 + 1 ≤ N) : gi c < 2 * N :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left (bI_lt c.2) (2 * c.1)) (Nat.mul_le_mul_left 2 h)

theorem ngi_lt (c : Nat × Bool) (N : Nat) (h : c.1 + 1 ≤ N) : ngi c < 2 * N :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left (bI_lt (!c.2)) (2 * c.1)) (Nat.mul_le_mul_left 2 h)

theorem nodeV_x (x x' v : Nat → Bool) (k a : Nat) (cs : List (Nat × Bool)) :
    nodeV x v (k + 1, a, cs) = nodeV x' v (k + 1, a, cs) := by
  cases k with
  | zero => rfl
  | succ k => cases k with
    | zero => rfl
    | succ k => rfl

/-- variable indices below nin. -/
def VB (T : Tab) (nin : Nat) : Prop := ∀ j, j < T.1 → ∀ a cs, T.2 j = (0, a, cs) → a < nin

theorem lay1_ok (x : Nat → Bool) (T : Tab) (nin : Nat) (hv : VB T nin) :
    ∀ i, i < 2 * T.1 → layG nin (wF T) (hF T) (fun t => bI (x t)) i = gval x T 1 i := by
  intro i hi
  have hj := dv2_lt i T.1 hi
  show sgn i (pF (T.2 (dv 2 i)) (gsum (fun t => wFn (T.2 (dv 2 i)) t * bI (x t)) nin))
    = sgn i (nodeV x (val x T 0) (T.2 (dv 2 i)))
  have hv2 := hv (dv 2 i) hj
  match hn : T.2 (dv 2 i) with
  | (0, a, cs) =>
    show sgn i (nzB (gsum (fun t => cond (Nat.beq t a) 1 0 * bI (x t)) nin)) = sgn i (x a)
    rw [gsum_pt (fun t => bI (x t)) a nin (hv2 a cs hn), nzB_bI]
  | (k + 1, a, cs) =>
    show sgn i (nodeV (fun _ => false) (fun _ => false) (k + 1, a, cs)) = sgn i (nodeV x (val x T 0) (k + 1, a, cs))
    rw [nodeV_x (fun _ => false) x (fun _ => false) k a cs]
    exact congrArg (sgn i) (LibAccFmTab.nodeV_congr x _ _ _ (allL_true _))
where
  allL_true : ∀ cs : List (Nat × Bool), allL (fun c => (fun _ : Nat => false) c.1 = val x T 0 c.1) cs
    | [] => True.intro
    | _ :: l => ⟨rfl, allL_true l⟩

theorem layL_ok (x : Nat → Bool) (T : Tab) (hw : WF T) (t : Nat) (ht : 1 ≤ t) :
    ∀ i, i < 2 * T.1 → layG (2 * T.1) (wL T) (hL T) (gval x T t) i = gval x T (t + 1) i := by
  intro i hi
  have hj := dv2_lt i T.1 hi
  have hw2 := hw (dv 2 i) hj
  show sgn i (pNode (T.2 (dv 2 i)) (gsum (fun u => wNode (T.2 (dv 2 i)) (dv 2 i) u * gval x T t u) (2 * T.1)))
    = sgn i (nodeV x (val x T t) (T.2 (dv 2 i)))
  have bnd : ∀ cs : List (Nat × Bool), allL (fun c => c.1 < dv 2 i) cs →
      allL (fun c => c.1 + 1 ≤ T.1) cs := fun cs h =>
    allL_mono _ _ (fun c hc => Nat.le_trans (Nat.succ_le_succ (Nat.le_of_lt hc)) hj) cs h
  match hn : T.2 (dv 2 i) with
  | (0, a, cs) =>
    show sgn i (nzB (gsum (fun u => cond (Nat.beq u (2 * dv 2 i)) 1 0 * gval x T t u) (2 * T.1))) = sgn i (x a)
    rw [gsum_pt (gval x T t) (2 * dv 2 i) (2 * T.1) (gi_lt (dv 2 i, false) T.1 hj)]
    show sgn i (nzB (gval x T t (2 * dv 2 i + bI false))) = _
    rw [gval_at]
    match t, ht with
    | t' + 1, _ =>
      show sgn i (nzB (bI (val x T (t' + 1) (dv 2 i)))) = _
      rw [nzB_bI]
      show sgn i (nodeV x (val x T t') (T.2 (dv 2 i))) = _
      rw [hn]; rfl
  | (1, a, cs) =>
    have h2 : allL (fun c => c.1 < dv 2 i) cs := by rw [hn] at hw2; exact hw2
    show sgn i (isZ (gsum (fun u => cntL ngi u cs * gval x T t u) (2 * T.1))) = sgn i (allR (val x T t) cs)
    rw [gsum_cntL (gval x T t) ngi _ cs (allL_mono _ _ (fun c hc => ngi_lt c T.1 hc) cs (bnd cs h2)),
      sumL_ngi, allR_sum]
  | (2, a, cs) =>
    have h2 : allL (fun c => c.1 < dv 2 i) cs := by rw [hn] at hw2; exact hw2
    show sgn i (nzB (gsum (fun u => cntL gi u cs * gval x T t u) (2 * T.1))) = sgn i (anyR (val x T t) cs)
    rw [gsum_cntL (gval x T t) gi _ cs (allL_mono _ _ (fun c hc => gi_lt c T.1 hc) cs (bnd cs h2)),
      sumL_gi, anyR_sum]
  | (k + 3, m, cs) =>
    have h2 : allL (fun c => c.1 < dv 2 i) cs := by rw [hn] at hw2; exact hw2
    show sgn i (nzB (md m (gsum (fun u => cntL gi u cs * gval x T t u) (2 * T.1)))) = sgn i (nzB (cntR (val x T t) m cs))
    rw [gsum_cntL (gval x T t) gi _ cs (allL_mono _ _ (fun c hc => gi_lt c T.1 hc) cs (bnd cs h2)),
      sumL_gi, cntR_md]

def rep (L : Lay) : Nat → List Lay
  | 0 => []
  | t + 1 => L :: rep L t

/-- the circuit: the first layer and t later layers. -/
def circ (T : Tab) (nin t : Nat) : List Lay := (nin, wF T, hF T) :: rep (2 * T.1, wL T, hL T) t

theorem layG_below (R : Nat) (w h : Nat → Nat → Nat) (v v' : Nat → Nat) (e : ∀ u, u < R → v u = v' u) (i : Nat) :
    layG R w h v i = layG R w h v' i := by
  show h i (gsum (fun u => w i u * v u) R) = h i (gsum (fun u => w i u * v' u) R)
  rw [gsum_congr _ (fun u => w i u * v' u) R (fun u hu => by rw [e u hu])]

theorem rep_ok (x : Nat → Bool) (T : Tab) (hw : WF T) : ∀ t s (w : Nat → Nat), 1 ≤ s →
    (∀ i, i < 2 * T.1 → w i = gval x T s i) → ∀ i, i < 2 * T.1 → upG (rep (2 * T.1, wL T, hL T) t) w i = gval x T (s + t) i
  | 0, _, _, _, e, i, hi => e i hi
  | t + 1, s, w, hs, e, i, hi => by
    show upG (rep (2 * T.1, wL T, hL T) t) (layG (2 * T.1) (wL T) (hL T) w) i = gval x T (s + (t + 1)) i
    rw [show s + (t + 1) = (s + 1) + t from (Nat.succ_add s t).symm]
    exact rep_ok x T hw t (s + 1) _ (Nat.le_succ_of_le hs) (fun i' hi' => by
      rw [layG_below _ _ _ w (gval x T s) e i']; exact layL_ok x T hw s hs i' hi') i hi

/-- **circ_ok.** 1 + t layers compute round 1 + t of every node: gate 2 j + b is node j's value (negated if b = 1). -/
theorem circ_ok (x : Nat → Bool) (T : Tab) (nin : Nat) (hw : WF T) (hv : VB T nin) (t : Nat) :
    ∀ i, i < 2 * T.1 → upG (circ T nin t) (fun u => bI (x u)) i = gval x T (1 + t) i := fun i hi =>
  rep_ok x T hw t 1 _ (Nat.le_refl 1) (lay1_ok x T nin hv) i hi

end LibAccFmLay

#print axioms LibAccFmLay.two_pos
#print axioms LibAccFmLay.bI_lt
#print axioms LibAccFmLay.gval_at
#print axioms LibAccFmLay.gval_gi
#print axioms LibAccFmLay.gval_ngi
#print axioms LibAccFmLay.gsum_add
#print axioms LibAccFmLay.gsum_pt
#print axioms LibAccFmLay.gsum_cntL
#print axioms LibAccFmLay.sumL_ngi
#print axioms LibAccFmLay.sumL_gi
#print axioms LibAccFmLay.allR_sum
#print axioms LibAccFmLay.anyR_sum
#print axioms LibAccFmLay.cntR_md
#print axioms LibAccFmLay.gval_sgn
#print axioms LibAccFmLay.nzB_bI
#print axioms LibAccFmLay.dv2_lt
#print axioms LibAccFmLay.gi_lt
#print axioms LibAccFmLay.ngi_lt
#print axioms LibAccFmLay.nodeV_x
#print axioms LibAccFmLay.lay1_ok
#print axioms LibAccFmLay.layL_ok
#print axioms LibAccFmLay.layG_below
#print axioms LibAccFmLay.rep_ok
#print axioms LibAccFmLay.circ_ok

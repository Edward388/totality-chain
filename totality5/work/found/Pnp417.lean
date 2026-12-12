/-
  T330 piece 417. found/Pnp417 -- ordinary unbounded fan-in formulas of depth d + 1 in the layered
  form of the depth induction, and parity (route W: fifty-ninth piece).

  An AND/OR formula over literals (AC: lit, gor, gand; value evA, size sz, depth bound DpLe,
  variables below n VarsLt) is turned into a layered circuit conv t bb g (Pnp384.Lay t bb): an
  OR gate at an OR level keeps its inputs, every other node is wrapped in a gate of one input, and
  at level 0 an OR of literals is a DNF of one-literal terms (an AND of literals a CNF of
  one-literal clauses). The result is layered at every level (lay_conv), has at most sz g leaves
  (lv_conv), leaf terms of width at most 1 on the same variables (allT_conv), and computes the
  formula whenever it fits at that level (eval_conv); a formula of depth at most d fits at level
  2d (fits_depth, through fits_mono and fits_nil). With Pnp416.parity_all: no formula of depth
  d + 1 and size at most 2^(r+1) computes parity of n >= K r q 1 (2d + 2) + (r + 1) bits
  (parity_formula); by Pnp415.K_bound that number is at most (16 (r + 1) + 2)^(2d+2) (q + r + 1).
    * AC, evA, sz, VarsLt, AllL, isLit, Fits, DpLe, dbl, litsOf, sg, dnfB, cnfB, mapL, cvO, cvA,
      conv;
    * allL_imp, fits_nil, lit_fits, fits_mono, fits_depth, and_t, or_f, dnf_lits, cnf_lits,
      evO_map, evA_map, eval_conv, sz_pos, single_len, lvL_map, lv_conv, mem_mapL, varsL_mem,
      cvO_mem, cvA_mem, cvO_cons, cvA_cons, lay_conv, good_lw, lits_lt, mem_sg, allT_conv,
      parity_formula.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp416

namespace Found.Pnp417

open Found.RootComp (Lit evalLit evalClause CNF evalCNF)
open Found.Pnp337 (Term DNF evalTerm evalDNF negD negT negL)
open Found.Pnp339 (vs)
open Found.Pnp350 (Cst)
open Found.Pnp369 (mem_map_inv)
open Found.Pnp383 (LC evC evCO evCA)
open Found.Pnp384 (Lay)
open Found.Pnp385 (lvD lvDL mem_lvL)
open Found.Pnp387 (AllT)
open Found.Pnp391 (InS)
open Found.Pnp395 (len_app)
open Found.Pnp413 (LW)
open Found.Pnp415 (K)
open Found.Pnp416 (parity_all)
open Found.Pnp217 (parN)

/-- Unbounded fan-in AND/OR formulas over literals. -/
inductive AC : Type where
  | lit : Lit -> AC
  | gor : List AC -> AC
  | gand : List AC -> AC

mutual
def evA (a : Nat -> Bool) : AC -> Bool
  | .lit x => evalLit a x
  | .gor l => evAO a l
  | .gand l => evAA a l
def evAO (a : Nat -> Bool) : List AC -> Bool
  | [] => false
  | g :: l => evA a g || evAO a l
def evAA (a : Nat -> Bool) : List AC -> Bool
  | [] => true
  | g :: l => evA a g && evAA a l
end

mutual
/-- Size: literals and gates. -/
def sz : AC -> Nat
  | .lit _ => 1
  | .gor l => szL l + 1
  | .gand l => szL l + 1
def szL : List AC -> Nat
  | [] => 0
  | g :: l => sz g + szL l
end

mutual
/-- All variables below n. -/
def VarsLt (n : Nat) : AC -> Prop
  | .lit x => x.2 < n
  | .gor l => VarsLtL n l
  | .gand l => VarsLtL n l
def VarsLtL (n : Nat) : List AC -> Prop
  | [] => True
  | g :: l => VarsLt n g /\ VarsLtL n l
end

def AllL (P : AC -> Prop) : List AC -> Prop
  | [] => True
  | g :: l => P g /\ AllL P l

def isLit : AC -> Prop
  | .lit _ => True
  | .gor _ => False
  | .gand _ => False

/-- The formula fits the layered form at level t with top polarity bb (true: OR on top). -/
def Fits : Nat -> Bool -> AC -> Prop
  | 0, true, .lit _ => True
  | 0, true, .gor l => AllL isLit l
  | 0, true, .gand [] => True
  | 0, true, .gand (_ :: _) => False
  | 0, false, .lit _ => True
  | 0, false, .gand l => AllL isLit l
  | 0, false, .gor [] => True
  | 0, false, .gor (_ :: _) => False
  | t + 1, true, .gor [] => Fits t false (.gor [])
  | t + 1, true, .gor (c :: l) => Fits t false c /\ AllL (fun x => Fits t false x) l
  | t + 1, true, .lit x => Fits t false (.lit x)
  | t + 1, true, .gand l => Fits t false (.gand l)
  | t + 1, false, .gand [] => Fits t true (.gand [])
  | t + 1, false, .gand (c :: l) => Fits t true c /\ AllL (fun x => Fits t true x) l
  | t + 1, false, .lit x => Fits t true (.lit x)
  | t + 1, false, .gor l => Fits t true (.gor l)

/-- Depth at most d. -/
def DpLe : Nat -> AC -> Prop
  | 0, .lit _ => True
  | 0, .gor _ => False
  | 0, .gand _ => False
  | _ + 1, .lit _ => True
  | d + 1, .gor l => AllL (fun c => DpLe d c) l
  | d + 1, .gand l => AllL (fun c => DpLe d c) l

def dbl : Nat -> Nat
  | 0 => 0
  | d + 1 => dbl d + 1 + 1

def litsOf : List AC -> List Lit
  | [] => []
  | .lit x :: l => x :: litsOf l
  | .gor _ :: l => litsOf l
  | .gand _ :: l => litsOf l

def sg : List Lit -> List Term
  | [] => []
  | x :: l => [x] :: sg l

def dnfB : AC -> DNF
  | .lit x => [[x]]
  | .gor l => sg (litsOf l)
  | .gand _ => [[]]

def cnfB : AC -> CNF
  | .lit x => [[x]]
  | .gand l => sg (litsOf l)
  | .gor _ => [[]]

def mapL (h : AC -> LC) : List AC -> List LC
  | [] => []
  | g :: l => h g :: mapL h l

def cvO (h : AC -> LC) : AC -> List LC
  | .gor (c :: l) => h c :: mapL h l
  | .gor [] => [h (.gor [])]
  | .lit x => [h (.lit x)]
  | .gand l => [h (.gand l)]

def cvA (h : AC -> LC) : AC -> List LC
  | .gand (c :: l) => h c :: mapL h l
  | .gand [] => [h (.gand [])]
  | .lit x => [h (.lit x)]
  | .gor l => [h (.gor l)]

/-- The layered form at level t, polarity bb. -/
def conv : Nat -> Bool -> AC -> LC
  | 0, true, g => .dnf (dnfB g)
  | 0, false, g => .cnf (cnfB g)
  | t + 1, true, g => .orL (cvO (fun c => conv t false c) g)
  | t + 1, false, g => .andL (cvA (fun c => conv t true c) g)

/-! ## Fitting -/

theorem allL_imp (P Q : AC -> Prop) (h : forall c, P c -> Q c) : forall l : List AC, AllL P l -> AllL Q l
  | [], _ => True.intro
  | c :: l, hl => ⟨h c hl.1, allL_imp P Q h l hl.2⟩

theorem fits_nil : forall (t : Nat) (bb : Bool), Fits t bb (.gor []) /\ Fits t bb (.gand [])
  | 0, true => ⟨True.intro, True.intro⟩
  | 0, false => ⟨True.intro, True.intro⟩
  | t + 1, true => ⟨(fits_nil t false).1, (fits_nil t false).2⟩
  | t + 1, false => ⟨(fits_nil t true).1, (fits_nil t true).2⟩

theorem lit_fits (bb : Bool) : forall c : AC, isLit c -> Fits 0 bb c
  | .lit _, _ => by cases bb <;> exact True.intro
  | .gor _, h => nomatch h
  | .gand _, h => nomatch h

theorem fits_mono : forall (t : Nat) (bb : Bool) (g : AC), Fits t bb g -> Fits (t + 1) bb g
  | 0, true, .lit _, _ => True.intro
  | 0, true, .gor [], _ => True.intro
  | 0, true, .gor (c :: l), h => ⟨lit_fits false c h.1, allL_imp _ _ (lit_fits false) l h.2⟩
  | 0, true, .gand [], _ => True.intro
  | 0, true, .gand (_ :: _), h => nomatch h
  | 0, false, .lit _, _ => True.intro
  | 0, false, .gand [], _ => True.intro
  | 0, false, .gand (c :: l), h => ⟨lit_fits true c h.1, allL_imp _ _ (lit_fits true) l h.2⟩
  | 0, false, .gor [], _ => True.intro
  | 0, false, .gor (_ :: _), h => nomatch h
  | t + 1, true, .gor [], h => fits_mono t false (.gor []) h
  | t + 1, true, .gor (c :: l), h =>
    ⟨fits_mono t false c h.1, allL_imp _ _ (fun x hx => fits_mono t false x hx) l h.2⟩
  | t + 1, true, .lit x, h => fits_mono t false (.lit x) h
  | t + 1, true, .gand l, h => fits_mono t false (.gand l) h
  | t + 1, false, .gand [], h => fits_mono t true (.gand []) h
  | t + 1, false, .gand (c :: l), h =>
    ⟨fits_mono t true c h.1, allL_imp _ _ (fun x hx => fits_mono t true x hx) l h.2⟩
  | t + 1, false, .lit x, h => fits_mono t true (.lit x) h
  | t + 1, false, .gor l, h => fits_mono t true (.gor l) h

/-- A formula of depth at most d fits at level 2d. -/
theorem fits_depth : forall (d : Nat) (g : AC), DpLe d g -> forall bb, Fits (dbl d) bb g
  | 0, .lit _, _, bb => by cases bb <;> exact True.intro
  | 0, .gor _, h, _ => nomatch h
  | 0, .gand _, h, _ => nomatch h
  | d + 1, .lit x, _, true => fits_depth d (.lit x) (by cases d <;> exact True.intro) true
  | d + 1, .lit x, _, false => fits_depth d (.lit x) (by cases d <;> exact True.intro) false
  | d + 1, .gor [], _, true => (fits_nil _ true).1
  | d + 1, .gor (c :: l), h, true =>
    ⟨fits_mono _ false c (fits_depth d c h.1 false),
      allL_imp _ _ (fun x hx => fits_mono _ false x (fits_depth d x hx false)) l h.2⟩
  | d + 1, .gand [], _, true => (fits_nil _ true).2
  | d + 1, .gand (c :: l), h, true =>
    ⟨fits_depth d c h.1 true, allL_imp _ _ (fun x hx => fits_depth d x hx true) l h.2⟩
  | d + 1, .gand [], _, false => (fits_nil _ false).2
  | d + 1, .gand (c :: l), h, false =>
    ⟨fits_mono _ true c (fits_depth d c h.1 true),
      allL_imp _ _ (fun x hx => fits_mono _ true x (fits_depth d x hx true)) l h.2⟩
  | d + 1, .gor [], _, false => (fits_nil _ false).1
  | d + 1, .gor (c :: l), h, false =>
    ⟨fits_depth d c h.1 false, allL_imp _ _ (fun x hx => fits_depth d x hx false) l h.2⟩

/-! ## Value -/

theorem and_t : forall b : Bool, (b && true) = b
  | true => rfl
  | false => rfl

theorem or_f : forall b : Bool, (b || false) = b
  | true => rfl
  | false => rfl

theorem dnf_lits (a : Nat -> Bool) : forall l : List AC, AllL isLit l -> evalDNF a (sg (litsOf l)) = evAO a l
  | [], _ => rfl
  | .lit x :: l, h => by
    show (evalTerm a [x] || evalDNF a (sg (litsOf l))) = (evalLit a x || evAO a l)
    rw [dnf_lits a l h.2]
    show ((evalLit a x && true) || evAO a l) = _
    rw [and_t]
  | .gor _ :: _, h => nomatch h.1
  | .gand _ :: _, h => nomatch h.1

theorem cnf_lits (a : Nat -> Bool) : forall l : List AC, AllL isLit l -> evalCNF a (sg (litsOf l)) = evAA a l
  | [], _ => rfl
  | .lit x :: l, h => by
    show (evalClause a [x] && evalCNF a (sg (litsOf l))) = (evalLit a x && evAA a l)
    rw [cnf_lits a l h.2]
    show ((evalLit a x || false) && evAA a l) = _
    rw [or_f]
  | .gor _ :: _, h => nomatch h.1
  | .gand _ :: _, h => nomatch h.1

theorem evO_map (a : Nat -> Bool) (h : AC -> LC) (P : AC -> Prop) (hP : forall c, P c -> evC a (h c) = evA a c) :
    forall l : List AC, AllL P l -> evCO a (mapL h l) = evAO a l
  | [], _ => rfl
  | c :: l, hl => by
    show (evC a (h c) || evCO a (mapL h l)) = (evA a c || evAO a l)
    rw [hP c hl.1, evO_map a h P hP l hl.2]

theorem evA_map (a : Nat -> Bool) (h : AC -> LC) (P : AC -> Prop) (hP : forall c, P c -> evC a (h c) = evA a c) :
    forall l : List AC, AllL P l -> evCA a (mapL h l) = evAA a l
  | [], _ => rfl
  | c :: l, hl => by
    show (evC a (h c) && evCA a (mapL h l)) = (evA a c && evAA a l)
    rw [hP c hl.1, evA_map a h P hP l hl.2]

/-- The layered form computes the formula when it fits. -/
theorem eval_conv (a : Nat -> Bool) : forall (t : Nat) (bb : Bool) (g : AC), Fits t bb g ->
    evC a (conv t bb g) = evA a g
  | 0, true, .lit x, _ => by
    show ((evalLit a x && true) || false) = evalLit a x
    rw [and_t, or_f]
  | 0, true, .gor l, h => dnf_lits a l h
  | 0, true, .gand [], _ => rfl
  | 0, true, .gand (_ :: _), h => nomatch h
  | 0, false, .lit x, _ => by
    show ((evalLit a x || false) && true) = evalLit a x
    rw [and_t, or_f]
  | 0, false, .gand l, h => cnf_lits a l h
  | 0, false, .gor [], _ => rfl
  | 0, false, .gor (_ :: _), h => nomatch h
  | t + 1, true, .gor [], h => by
    show (evC a (conv t false (.gor [])) || false) = evA a (.gor [])
    rw [eval_conv a t false _ h, or_f]
  | t + 1, true, .gor (c :: l), h => by
    show (evC a (conv t false c) || evCO a (mapL (fun c => conv t false c) l)) = (evA a c || evAO a l)
    rw [eval_conv a t false c h.1,
      evO_map a _ (fun x => Fits t false x) (fun x hx => eval_conv a t false x hx) l h.2]
  | t + 1, true, .lit x, h => by
    show (evC a (conv t false (.lit x)) || false) = evA a (.lit x)
    rw [eval_conv a t false _ h, or_f]
  | t + 1, true, .gand l, h => by
    show (evC a (conv t false (.gand l)) || false) = evA a (.gand l)
    rw [eval_conv a t false _ h, or_f]
  | t + 1, false, .gand [], h => by
    show (evC a (conv t true (.gand [])) && true) = evA a (.gand [])
    rw [eval_conv a t true _ h, and_t]
  | t + 1, false, .gand (c :: l), h => by
    show (evC a (conv t true c) && evCA a (mapL (fun c => conv t true c) l)) = (evA a c && evAA a l)
    rw [eval_conv a t true c h.1,
      evA_map a _ (fun x => Fits t true x) (fun x hx => eval_conv a t true x hx) l h.2]
  | t + 1, false, .lit x, h => by
    show (evC a (conv t true (.lit x)) && true) = evA a (.lit x)
    rw [eval_conv a t true _ h, and_t]
  | t + 1, false, .gor l, h => by
    show (evC a (conv t true (.gor l)) && true) = evA a (.gor l)
    rw [eval_conv a t true _ h, and_t]

/-! ## Leaves -/

theorem sz_pos : forall g : AC, 1 <= sz g
  | .lit _ => Nat.le_refl 1
  | .gor l => Nat.le_add_left 1 (szL l)
  | .gand l => Nat.le_add_left 1 (szL l)

theorem single_len (y : LC) : (lvDL [y]).length = (lvD y).length := len_app (lvD y) []

theorem lvL_map (h : AC -> LC) (hh : forall c, (lvD (h c)).length <= sz c) :
    forall l : List AC, (lvDL (mapL h l)).length <= szL l
  | [] => Nat.le_refl 0
  | c :: l => by
    show (lvD (h c) ++ lvDL (mapL h l)).length <= sz c + szL l
    rw [len_app]
    exact Nat.add_le_add (hh c) (lvL_map h hh l)

/-- At most sz g leaves. -/
theorem lv_conv : forall (t : Nat) (bb : Bool) (g : AC), (lvD (conv t bb g)).length <= sz g
  | 0, true, g => sz_pos g
  | 0, false, g => sz_pos g
  | t + 1, true, .gor (c :: l) => by
    show (lvD (conv t false c) ++ lvDL (mapL (fun c => conv t false c) l)).length <= sz c + szL l + 1
    rw [len_app]
    exact Nat.le_succ_of_le (Nat.add_le_add (lv_conv t false c)
      (lvL_map _ (fun x => lv_conv t false x) l))
  | t + 1, true, .gor [] => by
    show (lvDL [conv t false (.gor [])]).length <= _
    rw [single_len]; exact lv_conv t false _
  | t + 1, true, .lit x => by
    show (lvDL [conv t false (.lit x)]).length <= _
    rw [single_len]; exact lv_conv t false _
  | t + 1, true, .gand l => by
    show (lvDL [conv t false (.gand l)]).length <= _
    rw [single_len]; exact lv_conv t false _
  | t + 1, false, .gand (c :: l) => by
    show (lvD (conv t true c) ++ lvDL (mapL (fun c => conv t true c) l)).length <= sz c + szL l + 1
    rw [len_app]
    exact Nat.le_succ_of_le (Nat.add_le_add (lv_conv t true c)
      (lvL_map _ (fun x => lv_conv t true x) l))
  | t + 1, false, .gand [] => by
    show (lvDL [conv t true (.gand [])]).length <= _
    rw [single_len]; exact lv_conv t true _
  | t + 1, false, .lit x => by
    show (lvDL [conv t true (.lit x)]).length <= _
    rw [single_len]; exact lv_conv t true _
  | t + 1, false, .gor l => by
    show (lvDL [conv t true (.gor l)]).length <= _
    rw [single_len]; exact lv_conv t true _

/-! ## Layers and leaf terms -/

theorem mem_mapL (h : AC -> LC) : forall (l : List AC) (x : LC), x ∈ mapL h l ->
    Exists fun c => c ∈ l /\ x = h c
  | [], _, hx => nomatch hx
  | c :: l, x, hx => by
    cases hx with
    | head => exact ⟨c, List.Mem.head _, rfl⟩
    | tail _ h' =>
      have ⟨c', hc', e⟩ := mem_mapL h l x h'
      exact ⟨c', List.Mem.tail _ hc', e⟩

theorem varsL_mem (n : Nat) : forall (l : List AC) (c : AC), VarsLtL n l -> c ∈ l -> VarsLt n c
  | [], _, _, hc => nomatch hc
  | g :: l, c, hv, hc => by
    cases hc with
    | head => exact hv.1
    | tail _ h' => exact varsL_mem n l c hv.2 h'

theorem cvO_mem (n : Nat) (h : AC -> LC) : forall (g : AC) (x : LC), x ∈ cvO h g ->
    Exists fun c => x = h c /\ (VarsLt n g -> VarsLt n c)
  | .gor (c :: l), x, hx => by
    cases hx with
    | head => exact ⟨c, rfl, fun hv => hv.1⟩
    | tail _ h' =>
      have ⟨c', hc', e⟩ := mem_mapL h l x h'
      exact ⟨c', e, fun hv => varsL_mem n l c' hv.2 hc'⟩
  | .gor [], x, hx => by
    cases hx with
    | head => exact ⟨.gor [], rfl, fun hv => hv⟩
    | tail _ h' => exact nomatch h'
  | .lit y, x, hx => by
    cases hx with
    | head => exact ⟨.lit y, rfl, fun hv => hv⟩
    | tail _ h' => exact nomatch h'
  | .gand l, x, hx => by
    cases hx with
    | head => exact ⟨.gand l, rfl, fun hv => hv⟩
    | tail _ h' => exact nomatch h'

theorem cvA_mem (n : Nat) (h : AC -> LC) : forall (g : AC) (x : LC), x ∈ cvA h g ->
    Exists fun c => x = h c /\ (VarsLt n g -> VarsLt n c)
  | .gand (c :: l), x, hx => by
    cases hx with
    | head => exact ⟨c, rfl, fun hv => hv.1⟩
    | tail _ h' =>
      have ⟨c', hc', e⟩ := mem_mapL h l x h'
      exact ⟨c', e, fun hv => varsL_mem n l c' hv.2 hc'⟩
  | .gand [], x, hx => by
    cases hx with
    | head => exact ⟨.gand [], rfl, fun hv => hv⟩
    | tail _ h' => exact nomatch h'
  | .lit y, x, hx => by
    cases hx with
    | head => exact ⟨.lit y, rfl, fun hv => hv⟩
    | tail _ h' => exact nomatch h'
  | .gor l, x, hx => by
    cases hx with
    | head => exact ⟨.gor l, rfl, fun hv => hv⟩
    | tail _ h' => exact nomatch h'

theorem cvO_cons (h : AC -> LC) : forall g : AC, Exists fun y : LC => Exists fun L : List LC => cvO h g = y :: L
  | .gor (_ :: _) => ⟨_, _, rfl⟩
  | .gor [] => ⟨_, _, rfl⟩
  | .lit _ => ⟨_, _, rfl⟩
  | .gand _ => ⟨_, _, rfl⟩

theorem cvA_cons (h : AC -> LC) : forall g : AC, Exists fun y : LC => Exists fun L : List LC => cvA h g = y :: L
  | .gand (_ :: _) => ⟨_, _, rfl⟩
  | .gand [] => ⟨_, _, rfl⟩
  | .lit _ => ⟨_, _, rfl⟩
  | .gor _ => ⟨_, _, rfl⟩

/-- The layered form is layered. -/
theorem lay_conv : forall (t : Nat) (bb : Bool) (g : AC), Lay t bb (conv t bb g)
  | 0, true, g => ⟨dnfB g, rfl⟩
  | 0, false, g => ⟨cnfB g, rfl⟩
  | t + 1, true, g => by
    have ⟨y, L, e⟩ := cvO_cons (fun c => conv t false c) g
    refine ⟨y, L, congrArg LC.orL e, fun x hx => ?_⟩
    rw [← e] at hx
    have ⟨c, ec, _⟩ := cvO_mem 0 _ g x hx
    rw [ec]
    exact lay_conv t false c
  | t + 1, false, g => by
    have ⟨y, L, e⟩ := cvA_cons (fun c => conv t true c) g
    refine ⟨y, L, congrArg LC.andL e, fun x hx => ?_⟩
    rw [← e] at hx
    have ⟨c, ec, _⟩ := cvA_mem 0 _ g x hx
    rw [ec]
    exact lay_conv t true c

/-- Empty or a single literal on a variable below n. -/
def Good (n : Nat) (u : Term) : Prop := u = [] \/ Exists fun y : Lit => u = [y] /\ y.2 < n

theorem good_lw (n : Nat) (u : Term) (h : Good n u) : LW n 1 u := by
  cases h with
  | inl e =>
    rw [e]
    exact And.intro (fun _ _ hl => nomatch hl) (And.intro (fun _ hx => nomatch hx) (Nat.zero_le 1))
  | inr h =>
    have ⟨y, e, hy⟩ := h
    rw [e]
    refine And.intro (fun l l' hl hl' _ => ?_) (And.intro (fun x hx => ?_) (Nat.le_refl 1))
    · cases hl with
      | head =>
        cases hl' with
        | head => rfl
        | tail _ h' => exact nomatch h'
      | tail _ h' => exact nomatch h'
    · cases hx with
      | head => exact hy
      | tail _ h' => exact nomatch h'

theorem lits_lt (n : Nat) : forall (l : List AC) (y : Lit), VarsLtL n l -> y ∈ litsOf l -> y.2 < n
  | [], _, _, hy => nomatch hy
  | .lit x :: l, y, hv, hy => by
    cases hy with
    | head => exact hv.1
    | tail _ h' => exact lits_lt n l y hv.2 h'
  | .gor _ :: l, y, hv, hy => lits_lt n l y hv.2 hy
  | .gand _ :: l, y, hv, hy => lits_lt n l y hv.2 hy

theorem mem_sg : forall (L : List Lit) (u : Term), u ∈ sg L -> Exists fun y => y ∈ L /\ u = [y]
  | [], _, hu => nomatch hu
  | x :: L, u, hu => by
    cases hu with
    | head => exact ⟨x, List.Mem.head _, rfl⟩
    | tail _ h' =>
      have ⟨y, hy, e⟩ := mem_sg L u h'
      exact ⟨y, List.Mem.tail _ hy, e⟩

theorem good_dnfB (n : Nat) : forall (g : AC) (u : Term), VarsLt n g -> u ∈ dnfB g -> Good n u
  | .lit x, u, hv, hu => by
    cases hu with
    | head => exact Or.inr ⟨x, rfl, hv⟩
    | tail _ h' => exact nomatch h'
  | .gor l, u, hv, hu => by
    have ⟨y, hy, e⟩ := mem_sg (litsOf l) u hu
    exact Or.inr ⟨y, e, lits_lt n l y hv hy⟩
  | .gand _, u, _, hu => by
    cases hu with
    | head => exact Or.inl rfl
    | tail _ h' => exact nomatch h'

theorem good_cnfB (n : Nat) : forall (g : AC) (u : Term), VarsLt n g -> u ∈ cnfB g -> Good n (negT u)
  | .lit x, u, hv, hu => by
    cases hu with
    | head => exact Or.inr ⟨negL x, rfl, hv⟩
    | tail _ h' => exact nomatch h'
  | .gand l, u, hv, hu => by
    have ⟨y, hy, e⟩ := mem_sg (litsOf l) u hu
    rw [e]
    exact Or.inr ⟨negL y, rfl, lits_lt n l y hv hy⟩
  | .gor _, u, _, hu => by
    cases hu with
    | head => exact Or.inl rfl
    | tail _ h' => exact nomatch h'

/-- Leaf terms of width at most 1 on the variables below n. -/
theorem allT_conv (n : Nat) : forall (t : Nat) (bb : Bool) (g : AC), VarsLt n g -> AllT (LW n 1) (conv t bb g)
  | 0, true, g, hv => fun D hD u hu => by
    cases hD with
    | head => exact good_lw n u (good_dnfB n g u hv hu)
    | tail _ h' => exact nomatch h'
  | 0, false, g, hv => fun D hD u hu => by
    cases hD with
    | head =>
      have ⟨c, hc, e⟩ := mem_map_inv negT (cnfB g) u hu
      rw [e]
      exact good_lw n _ (good_cnfB n g c hv hc)
    | tail _ h' => exact nomatch h'
  | t + 1, true, g, hv => fun D hD u hu => by
    have ⟨y, hy, hD'⟩ := mem_lvL _ D hD
    have ⟨c, ec, hc⟩ := cvO_mem n _ g y hy
    rw [ec] at hD'
    exact allT_conv n t false c (hc hv) D hD' u hu
  | t + 1, false, g, hv => fun D hD u hu => by
    have ⟨y, hy, hD'⟩ := mem_lvL _ D hD
    have ⟨c, ec, hc⟩ := cvA_mem n _ g y hy
    rw [ec] at hD'
    exact allT_conv n t true c (hc hv) D hD' u hu

/-- No AND/OR formula of depth d + 1 and size at most 2^(r+1) computes parity of
  n = K r q 1 (2d + 2) + (r + 1) + e bits. -/
theorem parity_formula (r q d e : Nat) (g : AC) (hd : DpLe (d + 1) g) (hs : sz g <= 2 ^ (r + 1))
    (hv : VarsLt (K r q 1 (dbl d + 1 + 1) + (r + 1) + e) g)
    (hf : forall a, evA a g = parN a (K r q 1 (dbl d + 1 + 1) + (r + 1) + e)) : False :=
  parity_all r q (dbl d + 1) 1 e true (conv (dbl d + 1 + 1) true g)
    (lay_conv _ true g) (allT_conv _ _ true g hv) (Nat.le_trans (lv_conv _ true g) hs)
    (fun a => (eval_conv a _ true g (fits_depth (d + 1) g hd true)).trans (hf a))

end Found.Pnp417

#print axioms Found.Pnp417.allL_imp
#print axioms Found.Pnp417.fits_nil
#print axioms Found.Pnp417.lit_fits
#print axioms Found.Pnp417.fits_mono
#print axioms Found.Pnp417.fits_depth
#print axioms Found.Pnp417.and_t
#print axioms Found.Pnp417.or_f
#print axioms Found.Pnp417.dnf_lits
#print axioms Found.Pnp417.cnf_lits
#print axioms Found.Pnp417.evO_map
#print axioms Found.Pnp417.evA_map
#print axioms Found.Pnp417.eval_conv
#print axioms Found.Pnp417.sz_pos
#print axioms Found.Pnp417.single_len
#print axioms Found.Pnp417.lvL_map
#print axioms Found.Pnp417.lv_conv
#print axioms Found.Pnp417.mem_mapL
#print axioms Found.Pnp417.varsL_mem
#print axioms Found.Pnp417.cvO_mem
#print axioms Found.Pnp417.cvA_mem
#print axioms Found.Pnp417.cvO_cons
#print axioms Found.Pnp417.cvA_cons
#print axioms Found.Pnp417.lay_conv
#print axioms Found.Pnp417.good_lw
#print axioms Found.Pnp417.lits_lt
#print axioms Found.Pnp417.mem_sg
#print axioms Found.Pnp417.good_dnfB
#print axioms Found.Pnp417.good_cnfB
#print axioms Found.Pnp417.allT_conv
#print axioms Found.Pnp417.parity_formula

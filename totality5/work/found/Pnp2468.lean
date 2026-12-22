/-
  T330 piece 2468. found/Pnp2468 -- W37 tool (b), step 3: depth-2 MOD_3 of MOD_2 formulas cannot compute AND.
  Walls avoided: as Pnp2466 (B6/W38, W39, W8). A depth-2 formula topA G has a top MOD_3 gate over s bottom MOD_2 gates of
  literals (G lists the literals of each bottom gate). Over F_3 each bottom gate is exactly 2 + eps chi_S (gate_val:
  -1 is in F_3, so the parity of literals is a signed character), and the top gate is exactly the square of the sum
  (Fermat: c^2 = [c /= 0] in F_3, emb_top). So the table of the formula is the square of a sum of 2s characters, its
  Walsh support is at most (2s)^2 (Pnp2467.sq_bound), while AND_n has support 2^n (Pnp2466.nz_and): if topA G computes
  AND of x_0, ..., x_(n-1) and all variables are < n then 2^n <= (2s)^2 (dep2_and).
    * emb, pm, shx, cons, tab, tab_congr, tab_add, tab_mul, tab_sc, tab_zero, chiF, chiF_congr, chiF_nil, chiF_xor,
      chiF_ind, tab_chi, andB, andF, emb_and, tab_and, litA, gl, tl, topA, xorL, sumZ, nat3, cnt2, cnt3, ev_gate,
      emb_top, indL, epsL, pm_gate, gate_val, VL, VG, gather, tab_sum, len_gather, dep2_and.
  CIC dependence: none.
-/
import found.Pnp2467
import found.Pnp815
import lib.Semi
namespace Found.Pnp2468
set_option autoImplicit false
open Found.Pnp815 (AF AFL evA cntM wrapM)
open Found.Pnp2466
open Found.Pnp2466.Z3
open Found.Pnp2467 (tmul xorS z_scm sum_prod len_prod tadd_assoc)

def emb : Bool -> Z3
  | false => a0
  | true => a1

/-- (-1)^b in F_3. -/
def pm : Bool -> Z3
  | false => a1
  | true => a2

def shx (x : Nat -> Bool) (i : Nat) : Bool := x (i + 1)

def cons (b : Bool) (y : Nat -> Bool) : Nat -> Bool
  | 0 => b
  | i + 1 => y i

/-- The table of a function on n bits. -/
def tab : (n : Nat) -> ((Nat -> Bool) -> Z3) -> Tab n
  | 0, f => f (fun _ => false)
  | n + 1, f => (tab n (fun y => f (cons false y)), tab n (fun y => f (cons true y)))

theorem tab_congr : forall (n : Nat) (f g : (Nat -> Bool) -> Z3), (forall x, f x = g x) -> tab n f = tab n g
  | 0, _, _, h => h _
  | n + 1, f, g, h => by
    show (tab n (fun y => f (cons false y)), tab n (fun y => f (cons true y))) =
      (tab n (fun y => g (cons false y)), tab n (fun y => g (cons true y)))
    rw [tab_congr n _ _ (fun y => h (cons false y)), tab_congr n _ _ (fun y => h (cons true y))]

theorem tab_add : forall (n : Nat) (f g : (Nat -> Bool) -> Z3),
    tab n (fun x => zadd (f x) (g x)) = tadd n (tab n f) (tab n g)
  | 0, _, _ => rfl
  | n + 1, f, g => by
    show (tab n (fun y => zadd (f (cons false y)) (g (cons false y))), tab n (fun y => zadd (f (cons true y)) (g (cons true y)))) =
      (tadd n (tab n (fun y => f (cons false y))) (tab n (fun y => g (cons false y))),
        tadd n (tab n (fun y => f (cons true y))) (tab n (fun y => g (cons true y))))
    rw [tab_add n (fun y => f (cons false y)) (fun y => g (cons false y)),
      tab_add n (fun y => f (cons true y)) (fun y => g (cons true y))]

theorem tab_mul : forall (n : Nat) (f g : (Nat -> Bool) -> Z3),
    tab n (fun x => zmul (f x) (g x)) = tmul n (tab n f) (tab n g)
  | 0, _, _ => rfl
  | n + 1, f, g => by
    show (tab n (fun y => zmul (f (cons false y)) (g (cons false y))), tab n (fun y => zmul (f (cons true y)) (g (cons true y)))) =
      (tmul n (tab n (fun y => f (cons false y))) (tab n (fun y => g (cons false y))),
        tmul n (tab n (fun y => f (cons true y))) (tab n (fun y => g (cons true y))))
    rw [tab_mul n (fun y => f (cons false y)) (fun y => g (cons false y)),
      tab_mul n (fun y => f (cons true y)) (fun y => g (cons true y))]

theorem tab_sc (c : Z3) : forall (n : Nat) (f : (Nat -> Bool) -> Z3), tab n (fun x => zmul c (f x)) = tsc c n (tab n f)
  | 0, _ => rfl
  | n + 1, f => by
    show (tab n (fun y => zmul c (f (cons false y))), tab n (fun y => zmul c (f (cons true y)))) =
      (tsc c n (tab n (fun y => f (cons false y))), tsc c n (tab n (fun y => f (cons true y))))
    rw [tab_sc c n (fun y => f (cons false y)), tab_sc c n (fun y => f (cons true y))]

theorem tab_zero : forall n : Nat, tab n (fun _ => a0) = zero n
  | 0 => rfl
  | n + 1 => by show (tab n (fun _ => a0), tab n (fun _ => a0)) = (zero n, zero n); rw [tab_zero n]

/-- The character of S as a function of the first n bits. -/
def chiF : (n : Nat) -> (Nat -> Bool) -> (Nat -> Bool) -> Z3
  | 0, _, _ => a1
  | n + 1, S, x => zmul (cond (S 0) (pm (x 0)) a1) (chiF n (sh S) (shx x))

theorem chiF_congr : forall (n : Nat) (S T : Nat -> Bool) (x : Nat -> Bool), (forall j, S j = T j) -> chiF n S x = chiF n T x
  | 0, _, _, _, _ => rfl
  | n + 1, S, T, x, h => by
    show zmul (cond (S 0) (pm (x 0)) a1) (chiF n (sh S) (shx x)) = zmul (cond (T 0) (pm (x 0)) a1) (chiF n (sh T) (shx x))
    rw [h 0, chiF_congr n (sh S) (sh T) (shx x) (fun j => h (j + 1))]

theorem chiF_nil : forall (n : Nat) (x : Nat -> Bool), chiF n (fun _ => false) x = a1
  | 0, _ => rfl
  | n + 1, x => by
    show zmul a1 (chiF n (fun _ => false) (shx x)) = a1
    rw [chiF_nil n (shx x)]; rfl

theorem z4 : forall a b c d : Z3, zmul (zmul a b) (zmul c d) = zmul (zmul a c) (zmul b d) := by
  intro a b c d; cases a <;> cases b <;> cases c <;> cases d <;> rfl

theorem f_xor2 : forall s t b : Bool,
    cond (xor s t) (pm b) a1 = zmul (cond s (pm b) a1) (cond t (pm b) a1) := by
  intro s t b; cases s <;> cases t <;> cases b <;> rfl

theorem chiF_xor : forall (n : Nat) (S T : Nat -> Bool) (x : Nat -> Bool),
    chiF n (xorS S T) x = zmul (chiF n S x) (chiF n T x)
  | 0, _, _, _ => rfl
  | n + 1, S, T, x => by
    show zmul (cond (xor (S 0) (T 0)) (pm (x 0)) a1) (chiF n (xorS (sh S) (sh T)) (shx x)) =
      zmul (zmul (cond (S 0) (pm (x 0)) a1) (chiF n (sh S) (shx x))) (zmul (cond (T 0) (pm (x 0)) a1) (chiF n (sh T) (shx x)))
    rw [chiF_xor n (sh S) (sh T) (shx x), f_xor2, z4]

/-- The indicator of one index. -/
def ind (i : Nat) (j : Nat) : Bool := Nat.beq j i

theorem chiF_ind : forall (n i : Nat) (x : Nat -> Bool), i < n -> chiF n (ind i) x = pm (x i)
  | 0, _, _, h => nomatch h
  | n + 1, 0, x, _ => by
    show zmul (pm (x 0)) (chiF n (sh (ind 0)) (shx x)) = pm (x 0)
    rw [chiF_congr n (sh (ind 0)) (fun _ => false) (shx x) (fun j => rfl), chiF_nil]
    cases x 0 <;> rfl
  | n + 1, i + 1, x, h => by
    show zmul a1 (chiF n (sh (ind (i + 1))) (shx x)) = pm (x (i + 1))
    rw [chiF_congr n (sh (ind (i + 1))) (ind i) (shx x) (fun j => rfl), chiF_ind n i (shx x) (Nat.lt_of_succ_lt_succ h)]
    show zmul a1 (pm (x (i + 1))) = pm (x (i + 1))
    cases x (i + 1) <;> rfl

theorem tab_chi : forall (n : Nat) (S : Nat -> Bool), tab n (chiF n S) = chiT n S
  | 0, _ => rfl
  | n + 1, S => by
    show (tab n (fun y => chiF (n + 1) S (cons false y)), tab n (fun y => chiF (n + 1) S (cons true y))) =
      (chiT n (sh S), cond (S 0) (tsc a2 n (chiT n (sh S))) (chiT n (sh S)))
    cases h : S 0 with
    | false =>
      have e0 : forall b : Bool, forall y, chiF (n + 1) S (cons b y) = chiF n (sh S) y := by
        intro b y
        show zmul (cond (S 0) (pm b) a1) (chiF n (sh S) (fun i => y i)) = chiF n (sh S) y
        rw [h]; cases chiF n (sh S) y <;> rfl
      rw [tab_congr n _ _ (e0 false), tab_congr n _ _ (e0 true), tab_chi n (sh S)]; rfl
    | true =>
      have e0 : forall y, chiF (n + 1) S (cons false y) = chiF n (sh S) y := by
        intro y
        show zmul (cond (S 0) (pm false) a1) (chiF n (sh S) (fun i => y i)) = chiF n (sh S) y
        rw [h]; cases chiF n (sh S) y <;> rfl
      have e1 : forall y, chiF (n + 1) S (cons true y) = zmul a2 (chiF n (sh S) y) := by
        intro y
        show zmul (cond (S 0) (pm true) a1) (chiF n (sh S) (fun i => y i)) = zmul a2 (chiF n (sh S) y)
        rw [h]; rfl
      rw [tab_congr n _ _ e0, tab_congr n _ _ e1, tab_sc, tab_chi n (sh S)]; rfl

/-- AND of the first n bits. -/
def andB : (n : Nat) -> (Nat -> Bool) -> Bool
  | 0, _ => true
  | n + 1, x => x 0 && andB n (shx x)

def andF : (n : Nat) -> (Nat -> Bool) -> Z3
  | 0, _ => a1
  | n + 1, x => zmul (emb (x 0)) (andF n (shx x))

theorem emb_and : forall (n : Nat) (x : Nat -> Bool), emb (andB n x) = andF n x
  | 0, _ => rfl
  | n + 1, x => by
    show emb (x 0 && andB n (shx x)) = zmul (emb (x 0)) (andF n (shx x))
    rw [← emb_and n (shx x)]
    cases x 0 <;> cases andB n (shx x) <;> rfl

theorem tab_and : forall n : Nat, tab n (andF n) = andT n
  | 0 => rfl
  | n + 1 => by
    show (tab n (fun y => andF (n + 1) (cons false y)), tab n (fun y => andF (n + 1) (cons true y))) = (zero n, andT n)
    have e0 : forall y, andF (n + 1) (cons false y) = a0 := fun y => rfl
    have e1 : forall y, andF (n + 1) (cons true y) = andF n y := by
      intro y; show zmul a1 (andF n (fun i => y i)) = andF n y; cases andF n y <;> rfl
    rw [tab_congr n _ _ e0, tab_congr n _ _ e1, tab_zero, tab_and n]

/-- Literal formulas, bottom MOD_2 gates and the top MOD_3 gate. -/
def litA : Prod Bool Nat -> AF
  | (true, i) => .var i
  | (false, i) => .neg (.var i)

def gl : List (Prod Bool Nat) -> AFL
  | [] => .nil
  | l :: r => .cons (litA l) (gl r)

def tl : List (List (Prod Bool Nat)) -> AFL
  | [] => .nil
  | g :: G => .cons (.modG 2 (gl g)) (tl G)

def topA (G : List (List (Prod Bool Nat))) : AF := .modG 3 (tl G)

def xorL (x : Nat -> Bool) : AFL -> Bool
  | .nil => false
  | .cons f l => xor (evA x f) (xorL x l)

def sumZ (x : Nat -> Bool) : AFL -> Z3
  | .nil => a0
  | .cons f l => zadd (emb (evA x f)) (sumZ x l)

def nat3 : Z3 -> Nat
  | a0 => 0
  | a1 => 1
  | a2 => 2

theorem cnt2 (x : Nat -> Bool) : forall l : AFL, cntM x 2 l = cond (xorL x l) 1 0
  | .nil => rfl
  | .cons f l => by
    show (match evA x f with | true => wrapM 2 (cntM x 2 l + 1) | false => cntM x 2 l) = cond (xor (evA x f) (xorL x l)) 1 0
    rw [cnt2 x l]
    cases evA x f <;> cases xorL x l <;> rfl

theorem cnt3 (x : Nat -> Bool) : forall l : AFL, cntM x 3 l = nat3 (sumZ x l)
  | .nil => rfl
  | .cons f l => by
    show (match evA x f with | true => wrapM 3 (cntM x 3 l + 1) | false => cntM x 3 l) = nat3 (zadd (emb (evA x f)) (sumZ x l))
    rw [cnt3 x l]
    cases evA x f <;> cases sumZ x l <;> rfl

theorem ev_gate (x : Nat -> Bool) (l : AFL) : evA x (.modG 2 l) = xorL x l := by
  show (match cntM x 2 l with | 0 => false | _ + 1 => true) = xorL x l
  rw [cnt2]; cases xorL x l <;> rfl

/-- **Fermat**: the top MOD_3 gate is the square of the sum of its inputs. -/
theorem emb_top (x : Nat -> Bool) (l : AFL) : emb (evA x (.modG 3 l)) = zmul (sumZ x l) (sumZ x l) := by
  show emb (match cntM x 3 l with | 0 => false | _ + 1 => true) = zmul (sumZ x l) (sumZ x l)
  rw [cnt3]; cases sumZ x l <;> rfl

/-- The set and the sign of a bottom gate. -/
def indL : List (Prod Bool Nat) -> Nat -> Bool
  | [] => fun _ => false
  | l :: r => xorS (ind l.2) (indL r)

def epsL : List (Prod Bool Nat) -> Z3
  | [] => a1
  | l :: r => zmul (cond l.1 a1 a2) (epsL r)

def VL (n : Nat) : List (Prod Bool Nat) -> Prop
  | [] => True
  | l :: r => l.2 < n /\ VL n r

def VG (n : Nat) : List (List (Prod Bool Nat)) -> Prop
  | [] => True
  | g :: G => VL n g /\ VG n G

theorem pm_xor : forall a b : Bool, pm (xor a b) = zmul (pm a) (pm b) := by
  intro a b; cases a <;> cases b <;> rfl

theorem pm_lit (x : Nat -> Bool) : forall l : Prod Bool Nat, pm (evA x (litA l)) = zmul (cond l.1 a1 a2) (pm (x l.2))
  | (true, i) => by show pm (x i) = zmul a1 (pm (x i)); cases x i <;> rfl
  | (false, i) => by show pm (!x i) = zmul a2 (pm (x i)); cases x i <;> rfl

/-- **A bottom gate is a signed character.** -/
theorem pm_gate (n : Nat) (x : Nat -> Bool) : forall g : List (Prod Bool Nat), VL n g ->
    pm (xorL x (gl g)) = zmul (epsL g) (chiF n (indL g) x)
  | [], _ => by show a1 = zmul a1 (chiF n (fun _ => false) x); rw [chiF_nil]; rfl
  | l :: r, hv => by
    show pm (xor (evA x (litA l)) (xorL x (gl r))) = zmul (zmul (cond l.1 a1 a2) (epsL r)) (chiF n (xorS (ind l.2) (indL r)) x)
    rw [pm_xor, pm_lit, pm_gate n x r hv.2, chiF_xor, chiF_ind n l.2 x hv.1, z4]

theorem emb_pm : forall b : Bool, emb b = zadd a2 (pm b) := by intro b; cases b <;> rfl

/-- **Bottom gate value over F_3**: 2 + eps chi_S. -/
theorem gate_val (n : Nat) (x : Nat -> Bool) (g : List (Prod Bool Nat)) (hv : VL n g) :
    emb (evA x (.modG 2 (gl g))) = zadd (zmul a2 (chiF n (fun _ => false) x)) (zmul (epsL g) (chiF n (indL g) x)) := by
  rw [ev_gate, emb_pm, pm_gate n x g hv, chiF_nil]; rfl

/-- The 2s characters of the bottom gates. -/
def gather : List (List (Prod Bool Nat)) -> List (Prod Z3 (Nat -> Bool))
  | [] => []
  | g :: G => (a2, fun _ => false) :: (epsL g, indL g) :: gather G

theorem tab_sum (n : Nat) : forall G : List (List (Prod Bool Nat)), VG n G ->
    tab n (fun x => sumZ x (tl G)) = sumChi n (gather G)
  | [], _ => by show tab n (fun _ => a0) = zero n; exact tab_zero n
  | g :: G, hv => by
    have e : forall x, sumZ x (tl (g :: G)) =
        zadd (zadd (zmul a2 (chiF n (fun _ => false) x)) (zmul (epsL g) (chiF n (indL g) x))) (sumZ x (tl G)) := by
      intro x
      show zadd (emb (evA x (.modG 2 (gl g)))) (sumZ x (tl G)) = _
      rw [gate_val n x g hv.1]
    rw [tab_congr n _ _ e, tab_add, tab_add, tab_sc, tab_sc, tab_chi, tab_chi, tab_sum n G hv.2, tadd_assoc]
    rfl

theorem len_gather : forall G : List (List (Prod Bool Nat)), (gather G).length = 2 * G.length
  | [] => rfl
  | _ :: G => by
    show (gather G).length + 1 + 1 = 2 * (G.length + 1)
    rw [len_gather G]; generalize G.length = a; lib_nat

/-- **Depth-2 MOD_3 of MOD_2 formulas need 2^(n/2)/2 bottom gates for AND**: if the formula with s bottom gates
  computes AND of the first n bits, all its variables being < n, then 2^n <= (2s)^2. -/
theorem dep2_and (n : Nat) (G : List (List (Prod Bool Nat))) (hv : VG n G)
    (h : forall x, evA x (topA G) = andB n x) : 2 ^ n <= (2 * G.length) * (2 * G.length) := by
  have e1 : tab n (fun x => emb (evA x (topA G))) = andT n := by
    rw [tab_congr n _ _ (fun x => by rw [h x, emb_and]), tab_and]
  have e2 : tab n (fun x => emb (evA x (topA G))) = sumChi n (Found.Pnp2467.prodL (gather G) (gather G)) := by
    show tab n (fun x => emb (evA x (.modG 3 (tl G)))) = _
    rw [tab_congr n _ _ (fun x => emb_top x (tl G)), tab_mul, tab_sum n G hv, sum_prod]
  rw [e2] at e1
  have r := and_rank n _ e1
  rw [len_prod, len_gather] at r
  exact r

end Found.Pnp2468

#print axioms Found.Pnp2468.tab_congr
#print axioms Found.Pnp2468.tab_add
#print axioms Found.Pnp2468.tab_mul
#print axioms Found.Pnp2468.tab_sc
#print axioms Found.Pnp2468.tab_zero
#print axioms Found.Pnp2468.chiF_congr
#print axioms Found.Pnp2468.chiF_nil
#print axioms Found.Pnp2468.z4
#print axioms Found.Pnp2468.f_xor2
#print axioms Found.Pnp2468.chiF_xor
#print axioms Found.Pnp2468.chiF_ind
#print axioms Found.Pnp2468.tab_chi
#print axioms Found.Pnp2468.emb_and
#print axioms Found.Pnp2468.tab_and
#print axioms Found.Pnp2468.cnt2
#print axioms Found.Pnp2468.cnt3
#print axioms Found.Pnp2468.ev_gate
#print axioms Found.Pnp2468.emb_top
#print axioms Found.Pnp2468.pm_xor
#print axioms Found.Pnp2468.pm_lit
#print axioms Found.Pnp2468.pm_gate
#print axioms Found.Pnp2468.emb_pm
#print axioms Found.Pnp2468.gate_val
#print axioms Found.Pnp2468.tab_sum
#print axioms Found.Pnp2468.len_gather
#print axioms Found.Pnp2468.dep2_and

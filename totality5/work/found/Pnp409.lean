/-
  T330 piece 409. found/Pnp409 -- placing the input of a multi-tape machine on the register
  machine (direction TM -> RM of P_RM = P_TM).

  The register machine starts with the input x in register 13 (Pnp59.inpR). Loop 1 (tree L1 at a1)
  pops register 13 onto register 14 (reversing x); loop 2 (tree L2 at a2) pops register 14 and
  pushes the cell [true, a, 0, ..., 0] of each bit a on the right stack register rR 0 of tape 0, and
  at the end pushes the start state fixL m q0 on register 18 and jumps to root. Proved: from inpR x
  the two loops reach root in at most 3 |x| + 2 + (w + 4) |x| + (m + 2) steps with register 18 the
  start state, rR 0 the flat list of the cells of x and every other register empty (place); these
  registers encode the stack configuration sc0 M x (enc0), which represents the start
  configuration initM M x of the machine (srep0).
    * cellB, cells, rv, fl, B1, L1, B2, E2, L2, sc0, I1, I2;
    * brT_nil_eq, brT_cons_eq, app_assoc', fl_rv, flat_cells, rv_len, len0, nthd_zs, inp_cells,
      cellB_len, cells_len, step1, exit1, step2, exit2, place, enc0, srep0.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp408
import found.Pnp59
import found.Pnp329

namespace Found.Pnp409

open Found.Pnp7 (nthd)
open Found.Pnp20 (Ins Cfg upd upd_same upd_other)
open Found.Pnp21 (Runs runs_seq)
open Found.Pnp68 (Inside)
open Found.Pnp59 (inpR inpR_13 inpR_other)
open Found.Pnp386 (MTM MC sel inpBit initM fixL fixL_len)
open Found.Pnp388 (zs zs_len)
open Found.Pnp400 (TRep revC cellAt)
open Found.Pnp401 (SC selLL SRep)
open Found.Pnp402 (PT comp tgT rgT stT brT Sub tree_run)
open Found.Pnp403 (pushL push_sem)
open Found.Pnp404 (flat AllLen beq_symm)
open Found.Pnp405 (rL rR rLR rRR)
open Found.Pnp407 (Enc app_nil' r18L r18R)
open Found.Pnp408 (inside_seq loop_run)

/-- The cell of an input bit a: nonblank, then a, then w zeros. -/
def cellB (w : Nat) (a : Bool) : List Bool := true :: a :: zs w

def cells (w : Nat) : List Bool -> List (List Bool)
  | [] => []
  | a :: x => cellB w a :: cells w x

/-- Reverse u onto v. -/
def rv : List Bool -> List Bool -> List Bool
  | [], v => v
  | a :: u, v => rv u (a :: v)

/-- Push the cells of the bits of t, first bit first, onto acc. -/
def fl (w : Nat) : List Bool -> List Bool -> List Bool
  | [], acc => acc
  | a :: t, acc => fl w t (cellB w a ++ acc)

def B1 (a1 : Nat) (b : Bool) : PT := .push 14 b (.jmpTo a1)

/-- Loop 1: move register 13 onto register 14. -/
def L1 (a1 a2 : Nat) : PT := .pop 13 (.jmpTo a2) (B1 a1 false) (B1 a1 true)

def B2 (M : MTM) (a2 : Nat) (b : Bool) : PT := pushL (rR 0) (cellB M.w b) (.jmpTo a2)

def E2 (M : MTM) (root : Nat) : PT := pushL 18 (fixL M.m M.q0) (.jmpTo root)

/-- Loop 2: move register 14 as cells onto rR 0, then the start state, then root. -/
def L2 (M : MTM) (a2 root : Nat) : PT := .pop 14 (E2 M root) (B2 M a2 false) (B2 M a2 true)

/-- The start stack configuration: tape 0 holds the cells of x to the right of the head. -/
def sc0 (M : MTM) (x : List Bool) : SC :=
  SC.mk (fixL M.m M.q0) (fun _ => []) (fun i => selLL (Nat.beq i 0) (cells M.w x) [])

def I1 (x : List Bool) (k : Nat) (y : Nat -> List Bool) : Prop :=
  (y 13).length = k /\ rv (y 13) (y 14) = rv x [] /\
    (forall r, Nat.beq r 13 = false -> Nat.beq r 14 = false -> y r = [])

def I2 (w : Nat) (x : List Bool) (k : Nat) (y : Nat -> List Bool) : Prop :=
  (y 14).length = k /\ fl w (y 14) (y (rR 0)) = fl w (rv x []) [] /\
    (forall r, Nat.beq r 14 = false -> Nat.beq r (rR 0) = false -> y r = [])

theorem brT_nil_eq {α : Type} (l : List Bool) (h : l = []) (e : α) (f g : List Bool -> α) :
    brT l e f g = e := by
  subst h
  rfl

theorem brT_cons_eq {α : Type} (l : List Bool) (a : Bool) (u : List Bool) (h : l = a :: u) (e : α)
    (F : Bool -> List Bool -> α) : brT l e (F false) (F true) = F a u := by
  subst h
  cases a
  · rfl
  · rfl

theorem app_assoc' : forall (A B C : List Bool), (A ++ B) ++ C = A ++ (B ++ C)
  | [], _, _ => rfl
  | a :: A, B, C => congrArg (List.cons a) (app_assoc' A B C)

theorem fl_rv (w : Nat) : forall (x v acc : List Bool), fl w (rv x v) acc = fl w v (flat (cells w x) ++ acc)
  | [], _, _ => rfl
  | a :: x, v, acc =>
    (fl_rv w x (a :: v) acc).trans
      (congrArg (fl w v) (app_assoc' (cellB w a) (flat (cells w x)) acc).symm)

theorem flat_cells (w : Nat) (x : List Bool) : fl w (rv x []) [] = flat (cells w x) :=
  (fl_rv w x [] []).trans (app_nil' _)

theorem rv_len : forall (u v : List Bool), (rv u v).length = u.length + v.length
  | [], _ => (Nat.zero_add _).symm
  | _ :: u, v => (rv_len u _).trans (Nat.succ_add u.length v.length).symm

theorem len0 : forall (l : List Bool), l.length = 0 -> l = []
  | [], _ => rfl
  | _ :: _, h => by cases h

theorem nthd_zs : forall (n c : Nat), nthd (zs n) c = false
  | 0, _ => rfl
  | _ + 1, 0 => rfl
  | n + 1, c + 1 => nthd_zs n c

theorem inp_cells (w : Nat) : forall (x : List Bool) (j b : Nat), inpBit x j b = nthd (cellAt (cells w x) j) b
  | [], _, _ => rfl
  | _ :: _, 0, 0 => rfl
  | _ :: _, 0, 1 => rfl
  | _ :: _, 0, b + 2 => (nthd_zs w b).symm
  | _ :: x, j + 1, b => inp_cells w x j b

theorem cellB_len (w : Nat) (a : Bool) : (cellB w a).length = w + 2 :=
  congrArg (fun n => n + 1 + 1) (zs_len w)

theorem cells_len (w : Nat) : forall x : List Bool, AllLen (w + 2) (cells w x)
  | [] => True.intro
  | a :: x => ⟨cellB_len w a, cells_len w x⟩

/-- One round of loop 1. -/
theorem step1 (a1 a2 : Nat) (x : List Bool) : forall (k : Nat) (y : Nat -> List Bool), I1 x (k + 1) y ->
    Exists fun y' => I1 x k y' /\ tgT (L1 a1 a2) y = a1 /\ (forall r, rgT (L1 a1 a2) y r = y' r) /\
      stT (L1 a1 a2) y <= 3 := by
  intro k y hI
  have ⟨hl, hrv, ho⟩ := hI
  cases h13 : y 13 with
  | nil =>
    rw [h13] at hl
    cases hl
  | cons a u =>
    have hu : u.length = k := by
      rw [h13] at hl
      exact congrArg Nat.pred hl
    have e13 : upd (upd y 13 u) 14 (a :: upd y 13 u 14) 13 = u :=
      (upd_other _ 14 13 _ rfl).trans (upd_same y 13 u)
    have e14 : upd (upd y 13 u) 14 (a :: upd y 13 u 14) 14 = a :: y 14 :=
      (upd_same _ 14 _).trans (congrArg (List.cons a) (upd_other y 13 14 u rfl))
    refine ⟨upd (upd y 13 u) 14 (a :: upd y 13 u 14), ⟨?_, ?_, ?_⟩, ?_, fun r => ?_, ?_⟩
    · rw [e13]
      exact hu
    · rw [e13, e14]
      show rv (a :: u) (y 14) = rv x []
      rw [← h13]
      exact hrv
    · intro r h1 h2
      rw [upd_other _ 14 r _ h2, upd_other y 13 r u h1]
      exact ho r h1 h2
    · exact brT_cons_eq (y 13) a u h13 (tgT (PT.jmpTo a2) y) (fun b l => tgT (B1 a1 b) (upd y 13 l))
    · exact congrFun (brT_cons_eq (y 13) a u h13 (rgT (PT.jmpTo a2) y) (fun b l => rgT (B1 a1 b) (upd y 13 l))) r
    · exact Nat.le_of_eq (congrArg (fun n => n + 1)
        (brT_cons_eq (y 13) a u h13 (stT (PT.jmpTo a2) y) (fun b l => stT (B1 a1 b) (upd y 13 l))))

/-- Leaving loop 1 when register 13 is empty. -/
theorem exit1 (a1 a2 : Nat) (y : Nat -> List Bool) (h : y 13 = []) :
    tgT (L1 a1 a2) y = a2 /\ (forall r, rgT (L1 a1 a2) y r = y r) /\ stT (L1 a1 a2) y = 2 :=
  ⟨brT_nil_eq (y 13) h _ _ _,
   fun r => congrFun (brT_nil_eq (y 13) h (rgT (PT.jmpTo a2) y) _ _) r,
   congrArg (fun n => n + 1) (brT_nil_eq (y 13) h (stT (PT.jmpTo a2) y) _ _)⟩

/-- One round of loop 2. -/
theorem step2 (M : MTM) (a2 root : Nat) (x : List Bool) : forall (k : Nat) (y : Nat -> List Bool),
    I2 M.w x (k + 1) y ->
    Exists fun y' => I2 M.w x k y' /\ tgT (L2 M a2 root) y = a2 /\ (forall r, rgT (L2 M a2 root) y r = y' r) /\
      stT (L2 M a2 root) y <= 1 + (M.w + 2) + 1 := by
  intro k y hI
  have ⟨hl, hfl, ho⟩ := hI
  cases h14 : y 14 with
  | nil =>
    rw [h14] at hl
    cases hl
  | cons a t =>
    have hu : t.length = k := by
      rw [h14] at hl
      exact congrArg Nat.pred hl
    have ⟨p1, p2, p3⟩ := push_sem (rR 0) (cellB M.w a) (PT.jmpTo a2) (upd y 14 t)
    have e14 : upd (upd y 14 t) (rR 0) (cellB M.w a ++ upd y 14 t (rR 0)) 14 = t :=
      (upd_other _ (rR 0) 14 _ rfl).trans (upd_same y 14 t)
    have eR : upd (upd y 14 t) (rR 0) (cellB M.w a ++ upd y 14 t (rR 0)) (rR 0) = cellB M.w a ++ y (rR 0) :=
      (upd_same _ (rR 0) _).trans (congrArg (fun l => cellB M.w a ++ l) (upd_other y 14 (rR 0) t rfl))
    refine ⟨upd (upd y 14 t) (rR 0) (cellB M.w a ++ upd y 14 t (rR 0)), ⟨?_, ?_, ?_⟩, ?_, fun r => ?_, ?_⟩
    · rw [e14]
      exact hu
    · rw [e14, eR]
      show fl M.w (a :: t) (y (rR 0)) = fl M.w (rv x []) []
      rw [← h14]
      exact hfl
    · intro r h1 h2
      rw [upd_other _ (rR 0) r _ h2, upd_other y 14 r t h1]
      exact ho r h1 h2
    · exact (brT_cons_eq (y 14) a t h14 (tgT (E2 M root) y) (fun b l => tgT (B2 M a2 b) (upd y 14 l))).trans p1
    · exact (congrFun (brT_cons_eq (y 14) a t h14 (rgT (E2 M root) y)
        (fun b l => rgT (B2 M a2 b) (upd y 14 l))) r).trans (p2 r)
    · exact Nat.le_of_eq (congrArg (fun n => n + 1)
        ((brT_cons_eq (y 14) a t h14 (stT (E2 M root) y) (fun b l => stT (B2 M a2 b) (upd y 14 l))).trans
          (p3.trans (congrArg (fun n => 1 + n) (cellB_len M.w a)))))

/-- Leaving loop 2 when register 14 is empty: the start state goes to register 18. -/
theorem exit2 (M : MTM) (a2 root : Nat) (y : Nat -> List Bool) (h : y 14 = []) (h18 : y 18 = []) :
    tgT (L2 M a2 root) y = root /\ (forall r, rgT (L2 M a2 root) y r = upd y 18 (fixL M.m M.q0) r) /\
    stT (L2 M a2 root) y = 1 + M.m + 1 := by
  have ⟨p1, p2, p3⟩ := push_sem 18 (fixL M.m M.q0) (PT.jmpTo root) y
  refine ⟨(brT_nil_eq (y 14) h _ _ _).trans p1, fun r => ?_, ?_⟩
  · have q := p2 r
    rw [h18, app_nil'] at q
    exact (congrFun (brT_nil_eq (y 14) h (rgT (E2 M root) y) _ _) r).trans q
  · exact congrArg (fun n => n + 1) ((brT_nil_eq (y 14) h (stT (E2 M root) y) _ _).trans
      (p3.trans (congrArg (fun n => 1 + n) (fixL_len M.m M.q0))))

/-- The two loops place the input: from inpR x at a1 to root, with register 18 the start state,
  rR 0 the cells of x and every other register empty. -/
theorem place (M : MTM) (prog : List Ins) (a1 a2 root : Nat)
    (h1 : Sub prog a1 (comp (L1 a1 a2) a1)) (h2 : Sub prog a2 (comp (L2 M a2 root) a2)) (x : List Bool) :
    Exists fun y => Exists fun n => Runs prog n a1 (inpR x) root y /\ Inside prog n (Cfg.mk a1 (inpR x)) /\
      n <= 3 * x.length + 2 + (1 + (M.w + 2) + 1) * x.length + (1 + M.m + 1) /\
      y 18 = fixL M.m M.q0 /\ y (rR 0) = flat (cells M.w x) /\
      (forall r, Nat.beq r 18 = false -> Nat.beq r (rR 0) = false -> y r = []) := by
  -- loop 1
  have i0 : I1 x x.length (inpR x) := by
    refine ⟨congrArg List.length (inpR_13 x), ?_, fun r h _ => inpR_other x r h⟩
    rw [inpR_13, inpR_other x 14 rfl]
  have ⟨y1, n1, hy1, R1, in1, hn1⟩ :=
    loop_run prog a1 (L1 a1 a2) h1 (I1 x) 3 (step1 a1 a2 x) x.length (inpR x) i0
  have ⟨hl1, hrv1, ho1⟩ := hy1
  have e13 : y1 13 = [] := len0 _ hl1
  have ⟨x1t, x1r, x1s⟩ := exit1 a1 a2 y1 e13
  have ⟨Q1, in1'⟩ := tree_run prog (L1 a1 a2) a1 y1 h1
  have Q1' : Runs prog (stT (L1 a1 a2) y1) a1 y1 a2 y1 := ⟨Q1.1.trans x1t, fun i => (Q1.2 i).trans (x1r i)⟩
  -- loop 2
  have e14 : y1 14 = rv x [] := by
    rw [e13] at hrv1
    exact hrv1
  have j0 : I2 M.w x (y1 14).length y1 := by
    refine ⟨rfl, ?_, fun r h14 hR => ?_⟩
    · rw [ho1 (rR 0) rfl rfl, e14]
    · cases e : Nat.beq r 13 with
      | true =>
        rw [Found.Pnp329.beq_eq r 13 e]
        exact e13
      | false => exact ho1 r e h14
  have ⟨y2, n2, hy2, R2, in2, hn2⟩ :=
    loop_run prog a2 (L2 M a2 root) h2 (I2 M.w x) (1 + (M.w + 2) + 1) (step2 M a2 root x) (y1 14).length y1 j0
  have ⟨hl2, hfl2, ho2⟩ := hy2
  have f14 : y2 14 = [] := len0 _ hl2
  have f18 : y2 18 = [] := ho2 18 rfl rfl
  have ⟨x2t, x2r, x2s⟩ := exit2 M a2 root y2 f14 f18
  have ⟨Q2, in2'⟩ := tree_run prog (L2 M a2 root) a2 y2 h2
  have Q2' : Runs prog (stT (L2 M a2 root) y2) a2 y2 root (upd y2 18 (fixL M.m M.q0)) :=
    ⟨Q2.1.trans x2t, fun i => (Q2.2 i).trans (x2r i)⟩
  -- the whole run
  have Ra := runs_seq prog _ _ a1 a1 a2 (inpR x) y1 y1 R1 Q1'
  have Rb := runs_seq prog _ _ a1 a2 a2 (inpR x) y1 y2 Ra R2
  have Rc := runs_seq prog _ _ a1 a2 root (inpR x) y2 _ Rb Q2'
  have Ia := inside_seq prog _ _ (Cfg.mk a1 (inpR x)) a1 y1 in1 R1 in1'
  have Ib := inside_seq prog _ _ (Cfg.mk a1 (inpR x)) a2 y1 Ia Ra in2
  have Ic := inside_seq prog _ _ (Cfg.mk a1 (inpR x)) a2 y2 Ib Rb in2'
  have hk : (y1 14).length = x.length := by
    rw [e14, rv_len]
    rfl
  rw [hk] at hn2
  refine ⟨upd y2 18 (fixL M.m M.q0), _, Rc, Ic,
    Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hn1 (Nat.le_of_eq x1s)) hn2) (Nat.le_of_eq x2s),
    upd_same y2 18 _, ?_, fun r h18 hR => ?_⟩
  · rw [upd_other y2 18 (rR 0) _ rfl, ← flat_cells M.w x, ← hfl2, f14]
    rfl
  · rw [upd_other y2 18 r _ h18]
    cases e : Nat.beq r 14 with
    | true =>
      rw [Found.Pnp329.beq_eq r 14 e]
      exact f14
    | false => exact ho2 r e hR

/-- The registers after placing the input encode the start stack configuration. -/
theorem enc0 (M : MTM) (x : List Bool) (y : Nat -> List Bool) (h18 : y 18 = fixL M.m M.q0)
    (hR : y (rR 0) = flat (cells M.w x))
    (ho : forall r, Nat.beq r 18 = false -> Nat.beq r (rR 0) = false -> y r = []) :
    Enc M (sc0 M x) y := by
  refine ⟨h18, fixL_len M.m M.q0, fun i _ => ⟨True.intro, ?_, ho (rL i) (beq_symm _ _ (r18L i)) (rLR i 0), ?_⟩⟩
  · show AllLen (M.w + 2) (selLL (Nat.beq i 0) (cells M.w x) [])
    cases e : Nat.beq i 0 with
    | true => exact cells_len M.w x
    | false => exact True.intro
  · show y (rR i) = flat (selLL (Nat.beq i 0) (cells M.w x) [])
    cases e : Nat.beq i 0 with
    | true =>
      rw [Found.Pnp329.beq_eq i 0 e]
      exact hR
    | false => exact ho (rR i) (beq_symm _ _ (r18R i)) (rRR i 0 e)

/-- The start stack configuration represents the start configuration of the machine. -/
theorem srep0 (M : MTM) (x : List Bool) : SRep M (initM M x) (sc0 M x) := by
  refine ⟨rfl, fun i _ => ⟨rfl, fun j b _ => ?_⟩⟩
  show sel (Nat.beq i 0) (inpBit x j b) false = nthd (cellAt (selLL (Nat.beq i 0) (cells M.w x) []) j) b
  cases e : Nat.beq i 0 with
  | true => exact inp_cells M.w x j b
  | false => rfl

end Found.Pnp409

#print axioms Found.Pnp409.brT_nil_eq
#print axioms Found.Pnp409.brT_cons_eq
#print axioms Found.Pnp409.app_assoc'
#print axioms Found.Pnp409.fl_rv
#print axioms Found.Pnp409.flat_cells
#print axioms Found.Pnp409.rv_len
#print axioms Found.Pnp409.len0
#print axioms Found.Pnp409.nthd_zs
#print axioms Found.Pnp409.inp_cells
#print axioms Found.Pnp409.cellB_len
#print axioms Found.Pnp409.cells_len
#print axioms Found.Pnp409.step1
#print axioms Found.Pnp409.exit1
#print axioms Found.Pnp409.step2
#print axioms Found.Pnp409.exit2
#print axioms Found.Pnp409.place
#print axioms Found.Pnp409.enc0
#print axioms Found.Pnp409.srep0

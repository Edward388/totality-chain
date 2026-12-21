/-
  T330 piece 2319. found/Pnp2319 -- every ACC0 formula as a circuit with the same value (cell 3, ACC0 formulas as
  circuits 3).

  compA n f compiles the formula f into wires starting at index n and returns the circuit and its output wire; compL
  compiles a list of children one after another and returns their output wires. A variable, a negation, an AND and
  an OR take one wire each (andF, orF fold the children wires into one formula); a MOD_m gate takes an OR wire when
  m = 0 (the counter of Pnp815 does not wrap at 0) and the counting block modC of Pnp2318 when m >= 1. On every value
  list of length n the output wire holds evA x f (comp_ok), so the circuit value of Pnp968 on (x, encD C o)
  evaluates f (circ_of).
    * andF, orF, compA, compL, valsL, all_vals, any_vals, ntr_any, cB_incN, comp_ok, compL_ok, circ_of.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2318

namespace Found.Pnp2319

set_option autoImplicit false

open Found.Pnp314 (FmV evV)
open Found.Pnp679 (Circ rdW rdV accC accC_app len_accC nth_evalC evalC)
open Found.Pnp815 (AF AFL evA allA anyA cntM wrapM)
open Found.Pnp2316 (inc incN inc_incN ntr cntM_incN)
open Found.Pnp2317 (rdW_app_len)
open Found.Pnp2318 (vI modC endP stepC cB ltAll Chv ltAll_mono chv_keep mod_val)
open Found.Owf140 (lenB_app)

def andF : List Nat -> FmV (Sum Nat Nat)
  | [] => .cst true
  | o :: os => .and (vI o) (andF os)

def orF : List Nat -> FmV (Sum Nat Nat)
  | [] => .cst false
  | o :: os => .or (vI o) (orF os)

mutual
def compA : Nat -> AF -> Prod Circ Nat
  | n, .var i => ([.var (.inl i)], n)
  | n, .neg f => ((compA n f).1 ++ [FmV.neg (vI (compA n f).2)], n + (compA n f).1.length)
  | n, .andG l => ((compL n l).1 ++ [andF (compL n l).2], n + (compL n l).1.length)
  | n, .orG l => ((compL n l).1 ++ [orF (compL n l).2], n + (compL n l).1.length)
  | n, .modG 0 l => ((compL n l).1 ++ [orF (compL n l).2], n + (compL n l).1.length)
  | n, .modG (m + 1) l => ((compL n l).1 ++ modC (m + 1) (n + (compL n l).1.length) (compL n l).2,
      endP (m + 1) (n + (compL n l).1.length) (compL n l).2 + (m + 1))
def compL : Nat -> AFL -> Prod Circ (List Nat)
  | _, .nil => ([], [])
  | n, .cons f l => ((compA n f).1 ++ (compL (n + (compA n f).1.length) l).1,
      (compA n f).2 :: (compL (n + (compA n f).1.length) l).2)
end

def valsL (x : Nat -> Bool) : AFL -> List Bool
  | .nil => []
  | .cons f l => evA x f :: valsL x l

def allV : List Bool -> Bool
  | [] => true
  | b :: bs => b && allV bs

def anyV : List Bool -> Bool
  | [] => false
  | b :: bs => b || anyV bs

theorem andF_val (x : Nat -> Bool) (W : List Bool) : forall (os : List Nat) (bs : List Bool), Chv W os bs ->
    evV (rdV x W) (andF os) = allV bs
  | [], [], _ => rfl
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim
  | o :: os, _ :: bs, h => by
    show (rdW W o && evV (rdV x W) (andF os)) = _
    rw [h.1, andF_val x W os bs h.2]
    rfl

theorem orF_val (x : Nat -> Bool) (W : List Bool) : forall (os : List Nat) (bs : List Bool), Chv W os bs ->
    evV (rdV x W) (orF os) = anyV bs
  | [], [], _ => rfl
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim
  | o :: os, _ :: bs, h => by
    show (rdW W o || evV (rdV x W) (orF os)) = _
    rw [h.1, orF_val x W os bs h.2]
    rfl

theorem all_vals (x : Nat -> Bool) : forall l : AFL, allV (valsL x l) = allA x l
  | .nil => rfl
  | .cons f l => congrArg (fun b => evA x f && b) (all_vals x l)

theorem any_vals (x : Nat -> Bool) : forall l : AFL, anyV (valsL x l) = anyA x l
  | .nil => rfl
  | .cons f l => congrArg (fun b => evA x f || b) (any_vals x l)

theorem incN0 : forall k : Nat, incN 0 k 0 = k
  | 0 => rfl
  | k + 1 => by
    show wrapM 0 (incN 0 k 0 + 1) = k + 1
    rw [incN0 k]
    rfl

theorem ntr_any (x : Nat -> Bool) : forall l : AFL,
    (match ntr x l with | 0 => false | _ + 1 => true) = anyA x l
  | .nil => rfl
  | .cons f l => by
    show (match (match evA x f with | true => ntr x l + 1 | false => ntr x l) with | 0 => false | _ + 1 => true) =
      (evA x f || anyA x l)
    cases evA x f with
    | true => rfl
    | false => exact ntr_any x l

theorem cB_incN (x : Nat -> Bool) (m : Nat) : forall (l : AFL) (c : Nat), cB m c (valsL x l) = incN m (ntr x l) c
  | .nil, _ => rfl
  | .cons f l, c => by
    show cB m (stepC m c (evA x f)) (valsL x l) = incN m (match evA x f with | true => ntr x l + 1 | false => ntr x l) c
    cases evA x f with
    | true =>
      show cB m (inc m c) (valsL x l) = inc m (incN m (ntr x l) c)
      rw [cB_incN x m l, inc_incN]
    | false => exact cB_incN x m l c

theorem one_wire (x : Nat -> Bool) (W : List Bool) (g : FmV (Sum Nat Nat)) :
    rdW (accC x W [g]) W.length = evV (rdV x W) g := by
  show rdW (W ++ [evV (rdV x W) g]) (W.length + 0) = _
  rw [rdW_app_len]
  rfl

mutual
theorem comp_ok (x : Nat -> Bool) : forall (f : AF) (n : Nat) (vs : List Bool), vs.length = n ->
    (compA n f).2 < n + (compA n f).1.length /\ rdW (accC x vs (compA n f).1) (compA n f).2 = evA x f
  | .var i, n, vs, hv => by
    show n < n + 1 /\ rdW (accC x vs [.var (.inl i)]) n = x i
    rw [<- hv, one_wire]
    exact And.intro (Nat.lt_succ_self _) rfl
  | .neg f, n, vs, hv => by
    have ⟨h1, h2⟩ := comp_ok x f n vs hv
    have hl : (accC x vs (compA n f).1).length = n + (compA n f).1.length := by rw [len_accC, hv]
    refine And.intro ?_ ?_
    · show n + (compA n f).1.length < n + ((compA n f).1 ++ [FmV.neg (vI (compA n f).2)]).length
      rw [Found.Pnp650.len_app, <- Nat.add_assoc]
      exact Nat.lt_succ_self _
    · show rdW (accC x vs ((compA n f).1 ++ [FmV.neg (vI (compA n f).2)])) (n + (compA n f).1.length) = !(evA x f)
      rw [accC_app, <- hl, one_wire]
      show (!(rdW (accC x vs (compA n f).1) (compA n f).2)) = _
      rw [h2]
  | .andG l, n, vs, hv => by
    have ⟨h1, h2⟩ := compL_ok x l n vs hv
    have hl : (accC x vs (compL n l).1).length = n + (compL n l).1.length := by rw [len_accC, hv]
    refine And.intro ?_ ?_
    · show n + (compL n l).1.length < n + ((compL n l).1 ++ [andF (compL n l).2]).length
      rw [Found.Pnp650.len_app, <- Nat.add_assoc]
      exact Nat.lt_succ_self _
    · show rdW (accC x vs ((compL n l).1 ++ [andF (compL n l).2])) (n + (compL n l).1.length) = allA x l
      rw [accC_app, <- hl, one_wire, andF_val x _ _ _ h2, all_vals]
  | .orG l, n, vs, hv => by
    have ⟨h1, h2⟩ := compL_ok x l n vs hv
    have hl : (accC x vs (compL n l).1).length = n + (compL n l).1.length := by rw [len_accC, hv]
    refine And.intro ?_ ?_
    · show n + (compL n l).1.length < n + ((compL n l).1 ++ [orF (compL n l).2]).length
      rw [Found.Pnp650.len_app, <- Nat.add_assoc]
      exact Nat.lt_succ_self _
    · show rdW (accC x vs ((compL n l).1 ++ [orF (compL n l).2])) (n + (compL n l).1.length) = anyA x l
      rw [accC_app, <- hl, one_wire, orF_val x _ _ _ h2, any_vals]
  | .modG 0 l, n, vs, hv => by
    have ⟨h1, h2⟩ := compL_ok x l n vs hv
    have hl : (accC x vs (compL n l).1).length = n + (compL n l).1.length := by rw [len_accC, hv]
    refine And.intro ?_ ?_
    · show n + (compL n l).1.length < n + ((compL n l).1 ++ [orF (compL n l).2]).length
      rw [Found.Pnp650.len_app, <- Nat.add_assoc]
      exact Nat.lt_succ_self _
    · show rdW (accC x vs ((compL n l).1 ++ [orF (compL n l).2])) (n + (compL n l).1.length) =
        (match cntM x 0 l with | 0 => false | _ + 1 => true)
      rw [accC_app, <- hl, one_wire, orF_val x _ _ _ h2, any_vals, cntM_incN, incN0, ntr_any]
  | .modG (m + 1) l, n, vs, hv => by
    have ⟨h1, h2⟩ := compL_ok x l n vs hv
    have hl : (accC x vs (compL n l).1).length = n + (compL n l).1.length := by rw [len_accC, hv]
    have ⟨e1, e2⟩ := mod_val x (m + 1) (n + (compL n l).1.length) (Nat.succ_pos m) (compL n l).2 (valsL x l) _ hl h1 h2
    refine And.intro ?_ ?_
    · show endP (m + 1) (n + (compL n l).1.length) (compL n l).2 + (m + 1) <
        n + ((compL n l).1 ++ modC (m + 1) (n + (compL n l).1.length) (compL n l).2).length
      have t := len_accC x vs ((compL n l).1 ++ modC (m + 1) (n + (compL n l).1.length) (compL n l).2)
      rw [accC_app, e1, hv] at t
      rw [<- t]
      exact Nat.lt_succ_self _
    · show rdW (accC x vs ((compL n l).1 ++ modC (m + 1) (n + (compL n l).1.length) (compL n l).2))
        (endP (m + 1) (n + (compL n l).1.length) (compL n l).2 + (m + 1)) =
        (match cntM x (m + 1) l with | 0 => false | _ + 1 => true)
      rw [accC_app, e2, cB_incN, cntM_incN]
      cases incN (m + 1) (ntr x l) 0 with
      | zero => rfl
      | succ _ => rfl

theorem compL_ok (x : Nat -> Bool) : forall (l : AFL) (n : Nat) (vs : List Bool), vs.length = n ->
    ltAll (n + (compL n l).1.length) (compL n l).2 /\ Chv (accC x vs (compL n l).1) (compL n l).2 (valsL x l)
  | .nil, _, _, _ => And.intro True.intro True.intro
  | .cons f l, n, vs, hv => by
    have ⟨a1, a2⟩ := comp_ok x f n vs hv
    have hl : (accC x vs (compA n f).1).length = n + (compA n f).1.length := by rw [len_accC, hv]
    have ⟨b1, b2⟩ := compL_ok x l (n + (compA n f).1.length) (accC x vs (compA n f).1) hl
    have hlen : n + ((compA n f).1 ++ (compL (n + (compA n f).1.length) l).1).length =
        n + (compA n f).1.length + (compL (n + (compA n f).1.length) l).1.length := by
      rw [Found.Pnp650.len_app, Nat.add_assoc]
    show ltAll (n + ((compA n f).1 ++ (compL (n + (compA n f).1.length) l).1).length)
        ((compA n f).2 :: (compL (n + (compA n f).1.length) l).2) /\
      Chv (accC x vs ((compA n f).1 ++ (compL (n + (compA n f).1.length) l).1))
        ((compA n f).2 :: (compL (n + (compA n f).1.length) l).2) (evA x f :: valsL x l)
    rw [hlen, accC_app]
    refine And.intro (And.intro (Nat.lt_of_lt_of_le a1 (Nat.le_add_right _ _)) b1) (And.intro ?_ b2)
    rw [nth_evalC x _ _ _ (by rw [hl]; exact a1)]
    exact a2
end

/-- An ACC0 formula as a circuit: the circuit value on its description is the formula value. -/
theorem circ_of (x : Nat -> Bool) (f : AF) :
    rdW (evalC x (compA 0 f).1) (compA 0 f).2 = evA x f :=
  (comp_ok x f 0 [] rfl).2

end Found.Pnp2319
#print axioms Found.Pnp2319.andF
#print axioms Found.Pnp2319.orF
#print axioms Found.Pnp2319.compA
#print axioms Found.Pnp2319.compL
#print axioms Found.Pnp2319.valsL
#print axioms Found.Pnp2319.allV
#print axioms Found.Pnp2319.anyV
#print axioms Found.Pnp2319.andF_val
#print axioms Found.Pnp2319.orF_val
#print axioms Found.Pnp2319.all_vals
#print axioms Found.Pnp2319.any_vals
#print axioms Found.Pnp2319.incN0
#print axioms Found.Pnp2319.ntr_any
#print axioms Found.Pnp2319.cB_incN
#print axioms Found.Pnp2319.one_wire
#print axioms Found.Pnp2319.comp_ok
#print axioms Found.Pnp2319.compL_ok
#print axioms Found.Pnp2319.circ_of

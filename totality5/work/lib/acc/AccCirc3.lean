/-
  lib/acc/AccCirc3.lean — T46 shared library (round 1459): circuits with OR, AND and MOD_3 gates and their F_3
  gate polynomials. Cir d is a depth-d circuit (Cir 0 = literal (i, sign), Cir (d+1) = gate with a list of
  depth-d children); ev evaluates it. Given polynomials for the children that take their 0/1 values at x (AllVal),
  the gate polynomial gateP takes the gate's value at x unless the gate is OR/AND and the chosen tuple errs on the
  (possibly negated) child values (gate_ok); MOD_3 gates (value [sum /= 0 mod 3] = sum^2) are exact.
    Gt, Cir, mapE, unitV, litv, nots, andL, cntB, gateV, ev
    litP, tv_litP, negsP, catP, gateP, badG
    allVal_nots, tv_catP, gate_ok
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccOrCompose3

namespace LibAccCirc3
open LibAccAnf LibAccAnf3 LibAccAnfGates LibAccAnfOr LibAccAnfMod3 LibAccAnfLit3 LibAccAnfDeg3 LibAccSubsetSum3 LibAccOrApx3
  LibAccOrApxPoly3 LibAccOrCompose3

inductive Gt where
  | orG : Gt
  | andG : Gt
  | modG : Gt

def Cir : Nat → Type
  | 0 => Nat × Bool
  | d + 1 => Gt × List (Cir d)

def mapE {α : Type} (f : α → Bool) : List α → List Bool
  | [] => []
  | a :: A => f a :: mapE f A

def unitV : Nat → Nat → List Bool
  | 0, _ => []
  | n + 1, 0 => true :: zeroV n
  | n + 1, i + 1 => false :: unitV n i

def litv (n : Nat) (c : Nat × Bool) (x : List Bool) : Bool :=
  match c.2 with
  | true => leL (unitV n c.1) x
  | false => !(leL (unitV n c.1) x)

def nots : List Bool → List Bool
  | [] => []
  | b :: y => (!b) :: nots y

def andL (y : List Bool) : Bool := !(orL (nots y))

def cntB : List Bool → Z3
  | [] => .z0
  | b :: y => add3 (b3 b) (cntB y)

def gateV : Gt → List Bool → Bool
  | .orG, y => orL y
  | .andG, y => andL y
  | .modG, y => nz3 (cntB y)

def ev (n : Nat) : (d : Nat) → Cir d → List Bool → Bool
  | 0, c, x => litv n c x
  | d + 1, c, x => gateV c.1 (mapE (fun k => ev n d k x) c.2)

def litP (n : Nat) (c : Nat × Bool) : List Tm :=
  match c.2 with
  | true => [(.z1, unitV n c.1)]
  | false => oneMinus n [(.z1, unitV n c.1)]

theorem tv_unit (x u : List Bool) : tv x [(.z1, u)] = b3 (leL u x) := by
  show add3 (mul3 .z1 (b3 (leL u x))) .z0 = _
  cases leL u x <;> rfl

theorem tv_litP (x : List Bool) (c : Nat × Bool) : tv x (litP x.length c) = b3 (litv x.length c x) := by
  cases c with
  | mk i s =>
    cases s with
    | true => exact tv_unit x _
    | false =>
      show tv x (oneMinus x.length [(.z1, unitV x.length i)]) = b3 (!(leL (unitV x.length i) x))
      rw [tv_oneMinus, tv_unit]
      cases leL (unitV x.length i) x <;> rfl

theorem len_unitV : ∀ n i, (unitV n i).length = n
  | 0, _ => rfl
  | n + 1, 0 => congrArg Nat.succ (len_zeroV n)
  | n + 1, i + 1 => congrArg Nat.succ (len_unitV n i)

theorem ones_unitV : ∀ n i, ones (unitV n i) ≤ 1
  | 0, _ => Nat.zero_le 1
  | n + 1, 0 => by show ones (zeroV n) + 1 ≤ 1; rw [ones_zeroV]; exact Nat.le_refl 1
  | n + 1, i + 1 => ones_unitV n i

theorem litP_mem (n : Nat) (c : Nat × Bool) (Q : List Bool → Prop) (h0 : Q (zeroV n)) (hu : Q (unitV n c.1)) :
    ∀ s, s ∈ litP n c → Q s.2 := by
  cases c with
  | mk i s =>
    cases s with
    | true =>
      intro t ht
      cases ht with
      | head => exact hu
      | tail _ h' => exact absurd h' List.not_mem_nil
    | false =>
      exact oneMinus_mem n _ Q h0 (fun t ht => by
        cases ht with
        | head => exact hu
        | tail _ h' => exact absurd h' List.not_mem_nil)

def negsP (n : Nat) : List (List Tm) → List (List Tm)
  | [] => []
  | p :: P => oneMinus n p :: negsP n P

def catP : List (List Tm) → List Tm
  | [] => []
  | p :: P => p ++ catP P

def gateP (n : Nat) : Gt → List (List Tm) → List (List Bool) → List Tm
  | .orG, P, Rs => qP n P Rs
  | .andG, P, Rs => oneMinus n (qP n (negsP n P) Rs)
  | .modG, P, _ => pairsT (catP P) (catP P)

def badG : Gt → List (List Bool) → List Bool → Bool
  | .orG, Rs, y => allZ Rs y && orL y
  | .andG, Rs, y => allZ Rs (nots y) && orL (nots y)
  | .modG, _, _ => false

theorem allVal_nots (x : List Bool) : ∀ (P : List (List Tm)) (y : List Bool), AllVal x P y →
    AllVal x (negsP x.length P) (nots y)
  | [], [], _ => trivial
  | [], _ :: _, h => False.elim h
  | _ :: _, [], h => False.elim h
  | p :: P, b :: y, h => by
    refine ⟨?_, allVal_nots x P y h.2⟩
    show tv x (oneMinus x.length p) = b3 (!b)
    rw [tv_oneMinus, h.1]
    cases b <;> rfl

theorem tv_catP (x : List Bool) : ∀ (P : List (List Tm)) (y : List Bool), AllVal x P y → tv x (catP P) = cntB y
  | [], [], _ => rfl
  | [], _ :: _, h => False.elim h
  | _ :: _, [], h => False.elim h
  | p :: P, b :: y, h => by
    show tv x (p ++ catP P) = add3 (b3 b) (cntB y)
    rw [tv_app, h.1, tv_catP x P y h.2]

theorem allVal_len (x : List Bool) : ∀ (P : List (List Tm)) (y : List Bool), AllVal x P y → P.length = y.length
  | [], [], _ => rfl
  | [], _ :: _, h => False.elim h
  | _ :: _, [], h => False.elim h
  | _ :: P, _ :: y, h => congrArg Nat.succ (allVal_len x P y h.2)

theorem len_nots : ∀ y : List Bool, (nots y).length = y.length
  | [] => rfl
  | _ :: y => congrArg Nat.succ (len_nots y)

theorem negsP_mem (n : Nat) (Q : List Bool → Prop) (h0 : Q (zeroV n)) : ∀ P : List (List Tm),
    (∀ p, p ∈ P → ∀ s, s ∈ p → Q s.2) → ∀ p, p ∈ negsP n P → ∀ s, s ∈ p → Q s.2
  | [], _, _, h => absurd h List.not_mem_nil
  | p :: P, hP, q, h => by
    cases h with
    | head => exact oneMinus_mem n p Q h0 (hP p (List.Mem.head P))
    | tail _ h' => exact negsP_mem n Q h0 P (fun p' h'' => hP p' (List.Mem.tail p h'')) q h'

theorem catP_mem (Q : List Bool → Prop) : ∀ P : List (List Tm), (∀ p, p ∈ P → ∀ s, s ∈ p → Q s.2) →
    ∀ s, s ∈ catP P → Q s.2
  | [], _, _, h => absurd h List.not_mem_nil
  | p :: P, hP, s, h => by
    cases memT_app_inv s _ _ h with
    | inl h1 => exact hP p (List.Mem.head P) s h1
    | inr h1 => exact catP_mem Q P (fun p' h' => hP p' (List.Mem.tail p h')) s h1

theorem sq_cnt (z : Z3) : mul3 z z = b3 (nz3 z) := sq_nz z

/-- **a gate polynomial takes the gate's value unless the tuple errs.** -/
theorem gate_ok (x : List Bool) (g : Gt) (P : List (List Tm)) (hP : ∀ p, p ∈ P → ∀ s, s ∈ p → s.2.length = x.length)
    (y : List Bool) (hv : AllVal x P y) (Rs : List (List Bool)) (hR : ∀ R, R ∈ Rs → R.length = y.length)
    (hb : badG g Rs y = false) : tv x (gateP x.length g P Rs) = b3 (gateV g y) := by
  cases g with
  | orG =>
    refine qP_or x P hP y hv Rs hR ?_
    cases ha : allZ Rs y with
    | false => exact Or.inl rfl
    | true =>
      have : (allZ Rs y && orL y) = false := hb
      rw [ha] at this; exact Or.inr this
  | andG =>
    have hP' := negsP_mem x.length (fun m => m.length = x.length) (len_zeroV _) P hP
    have hR' : ∀ R, R ∈ Rs → R.length = (nots y).length := fun R h => (hR R h).trans (len_nots y).symm
    have e := qP_or x (negsP x.length P) hP' (nots y) (allVal_nots x P y hv) Rs hR' (by
      cases ha : allZ Rs (nots y) with
      | false => exact Or.inl rfl
      | true =>
        have : (allZ Rs (nots y) && orL (nots y)) = false := hb
        rw [ha] at this; exact Or.inr this)
    show tv x (oneMinus x.length (qP x.length (negsP x.length P) Rs)) = b3 (!(orL (nots y)))
    rw [tv_oneMinus, e]
    cases orL (nots y) <;> rfl
  | modG =>
    have hc := catP_mem (fun m => m.length = x.length) P hP
    show tv x (pairsT (catP P) (catP P)) = b3 (nz3 (cntB y))
    rw [tv_pairsT x _ hc _ hc, tv_catP x P y hv, sq_cnt]

end LibAccCirc3

#print axioms LibAccCirc3.tv_unit
#print axioms LibAccCirc3.tv_litP
#print axioms LibAccCirc3.len_unitV
#print axioms LibAccCirc3.ones_unitV
#print axioms LibAccCirc3.litP_mem
#print axioms LibAccCirc3.allVal_nots
#print axioms LibAccCirc3.tv_catP
#print axioms LibAccCirc3.allVal_len
#print axioms LibAccCirc3.len_nots
#print axioms LibAccCirc3.negsP_mem
#print axioms LibAccCirc3.catP_mem
#print axioms LibAccCirc3.sq_cnt
#print axioms LibAccCirc3.gate_ok

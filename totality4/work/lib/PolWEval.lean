/-
  lib/PolWEval.lean — T46 shared library: evaluation of normalised integer polynomial lists (the representation of
  window 1's lang/WittPoly, definitions repeated here verbatim) respects sums: first step of the open step L-WITTPOLY.
    MonW, PolW, monEq, trimM, isZeroI, insertT, normW, addW, natK, intK, powK, monK, evalW     as in lang/WittPoly
    natK_castN, intK_castZ, intK_add                 the integer map
    monEq_eq, monK_trim                              monomials
    eval_insertT, eval_normW, eval_addW              evalW (insertT t f) = term t + evalW f,  evalW (addW f g) = evalW f + evalW g
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.CastZ

namespace LibPolWEval
open DetChain LibRing LibCastZ

abbrev MonW := List Nat
abbrev PolW := List (MonW × Int)

def monEq : MonW → MonW → Bool
  | [], [] => true
  | [], _ :: _ => false
  | _ :: _, [] => false
  | a :: s, b :: t => a == b && monEq s t

def trimM (m : MonW) : MonW := (m.reverse.dropWhile (fun a => a == 0)).reverse

def isZeroI : Int → Bool
  | Int.ofNat 0 => true
  | Int.ofNat (_ + 1) => false
  | Int.negSucc _ => false

def insertT (t : MonW × Int) : PolW → PolW
  | [] => if isZeroI t.2 then [] else [t]
  | s :: rest =>
    if monEq s.1 t.1 then (if isZeroI (s.2 + t.2) then rest else (s.1, s.2 + t.2) :: rest)
    else s :: insertT t rest

def normW (p : PolW) : PolW := p.foldl (fun acc t => insertT (trimM t.1, t.2) acc) []

def addW (p q : PolW) : PolW := normW (p ++ q)

section
variable {R : Type} (K : CRing R)

def natK : Nat → R
  | 0 => K.zero
  | n + 1 => K.add (natK n) K.one

def intK : Int → R
  | Int.ofNat n => natK K n
  | Int.negSucc n => K.neg (natK K (n + 1))

def powK (r : R) : Nat → R
  | 0 => K.one
  | e + 1 => K.mul (powK r e) r

def monK (x : Nat → R) : MonW → Nat → R
  | [], _ => K.one
  | e :: es, k => K.mul (powK K (x k) e) (monK x es (k + 1))

def evalW (x : Nat → R) : PolW → R
  | [] => K.zero
  | t :: l => K.add (K.mul (intK K t.2) (monK K x t.1 0)) (evalW x l)

/-! ## The integer map -/

theorem natK_castN : ∀ n, natK K n = castN K n
  | 0 => rfl
  | n + 1 => by
    show K.add (natK K n) K.one = K.add K.one (castN K n)
    rw [natK_castN n]; exact K.add_comm _ _

theorem intK_castZ : ∀ c, intK K c = castZ K c
  | Int.ofNat n => natK_castN K n
  | Int.negSucc n => congrArg K.neg (natK_castN K (n + 1))

theorem intK_add (a b : Int) : intK K (a + b) = K.add (intK K a) (intK K b) := by
  rw [intK_castZ, intK_castZ, intK_castZ]; exact castZ_add K a b

theorem isZeroI_eq : ∀ c, isZeroI c = true → c = 0
  | Int.ofNat 0, _ => rfl
  | Int.ofNat (_ + 1), h => Bool.noConfusion h
  | Int.negSucc _, h => Bool.noConfusion h

theorem intK_zero_of (c : Int) (h : isZeroI c = true) : intK K c = K.zero := by
  rw [isZeroI_eq c h]; rfl

/-! ## Monomials -/

theorem monEq_eq : ∀ a b : MonW, monEq a b = true → a = b
  | [], [], _ => rfl
  | [], _ :: _, h => Bool.noConfusion h
  | _ :: _, [], h => Bool.noConfusion h
  | a :: s, b :: t, h => by
    cases h1 : (a == b) with
    | false => rw [show monEq (a :: s) (b :: t) = (a == b && monEq s t) from rfl, h1] at h; exact Bool.noConfusion h
    | true =>
      rw [show monEq (a :: s) (b :: t) = (a == b && monEq s t) from rfl, h1] at h
      rw [Nat.eq_of_beq_eq_true h1, monEq_eq s t h]

theorem revAux_app {A : Type} : ∀ (r acc t : List A), List.reverseAux r (acc ++ t) = List.reverseAux r acc ++ t
  | [], _, _ => rfl
  | a :: r, acc, t => revAux_app r (a :: acc) t

theorem app_nil' {A : Type} : ∀ l : List A, l ++ [] = l
  | [] => rfl
  | a :: l => congrArg (List.cons a) (app_nil' l)

theorem revAux_rev {A : Type} : ∀ (l acc r : List A), List.reverseAux (List.reverseAux l acc) r = List.reverseAux acc (l ++ r)
  | [], _, _ => rfl
  | a :: l, acc, r => revAux_rev l (a :: acc) r

theorem rev_rev {A : Type} (l : List A) : List.reverse (List.reverse l) = l :=
  (revAux_rev l [] []).trans (app_nil' l)

theorem monK_app_zero (x : Nat → R) : ∀ (m : MonW) k, monK K x (m ++ [0]) k = monK K x m k
  | [], k => by show K.mul K.one K.one = K.one; exact K.one_mul _
  | e :: es, k => congrArg (K.mul (powK K (x k) e)) (monK_app_zero x es (k + 1))

theorem monK_drop (x : Nat → R) (k : Nat) : ∀ r : List Nat,
    monK K x (List.reverseAux (List.dropWhile (fun a => a == 0) r) []) k = monK K x (List.reverseAux r []) k
  | [] => rfl
  | a :: r => by
    cases h : (a == 0) with
    | true =>
      have e1 : List.dropWhile (fun a => a == 0) (a :: r) = List.dropWhile (fun a => a == 0) r := by
        show (match a == 0 with | true => List.dropWhile (fun a => a == 0) r | false => a :: r) = _
        rw [h]
      rw [e1, monK_drop x k r]
      show _ = monK K x (List.reverseAux r ([] ++ [a])) k
      rw [revAux_app, Nat.eq_of_beq_eq_true h, monK_app_zero]
    | false =>
      have e1 : List.dropWhile (fun a => a == 0) (a :: r) = a :: r := by
        show (match a == 0 with | true => List.dropWhile (fun a => a == 0) r | false => a :: r) = _
        rw [h]
      rw [e1]

theorem monK_trim (x : Nat → R) (m : MonW) (k : Nat) : monK K x (trimM m) k = monK K x m k := by
  show monK K x (List.reverseAux (List.dropWhile (fun a => a == 0) (List.reverseAux m [])) []) k = _
  rw [monK_drop]
  exact congrArg (fun l => monK K x l k) (rev_rev m)

/-! ## Sums -/

/-- the value of one term. -/
def termK (x : Nat → R) (t : MonW × Int) : R := K.mul (intK K t.2) (monK K x t.1 0)

theorem ite_tt {A : Type} (a b : A) : (if (true = true) then a else b) = a := rfl
theorem ite_ft {A : Type} (a b : A) : (if (false = true) then a else b) = b := rfl

/-- **Inserting a term adds its value.** -/
theorem eval_insertT (x : Nat → R) (t : MonW × Int) : ∀ f : PolW, evalW K x (insertT t f) = K.add (termK K x t) (evalW K x f)
  | [] => by
    cases h : isZeroI t.2 with
    | true =>
      show evalW K x (if isZeroI t.2 = true then [] else [t]) = _
      rw [h, ite_tt]
      show K.zero = K.add (K.mul (intK K t.2) _) K.zero
      rw [intK_zero_of K _ h]; generalize monK K x t.1 0 = u; lib_ring
    | false =>
      show evalW K x (if isZeroI t.2 = true then [] else [t]) = _
      rw [h, ite_ft]; rfl
  | s :: rest => by
    cases hm : monEq s.1 t.1 with
    | true =>
      have e : s.1 = t.1 := monEq_eq s.1 t.1 hm
      cases hz : isZeroI (s.2 + t.2) with
      | true =>
        show evalW K x (if monEq s.1 t.1 = true then (if isZeroI (s.2 + t.2) = true then rest else (s.1, s.2 + t.2) :: rest)
          else s :: insertT t rest) = _
        rw [hm, ite_tt, hz, ite_tt]
        have z := intK_zero_of K _ hz
        rw [intK_add] at z
        show _ = K.add (K.mul (intK K t.2) (monK K x t.1 0)) (K.add (K.mul (intK K s.2) (monK K x s.1 0)) (evalW K x rest))
        rw [e]
        have z2 : K.add (K.mul (intK K t.2) (monK K x t.1 0)) (K.mul (intK K s.2) (monK K x t.1 0)) = K.zero := by
          rw [show K.add (K.mul (intK K t.2) (monK K x t.1 0)) (K.mul (intK K s.2) (monK K x t.1 0))
            = K.mul (K.add (intK K s.2) (intK K t.2)) (monK K x t.1 0) by
              generalize intK K t.2 = a; generalize intK K s.2 = b; generalize monK K x t.1 0 = u; lib_ring, z]
          generalize monK K x t.1 0 = u; lib_ring
        revert z2
        generalize K.mul (intK K t.2) (monK K x t.1 0) = A; generalize K.mul (intK K s.2) (monK K x t.1 0) = B
        intro z2
        rw [show K.add A (K.add B (evalW K x rest)) = K.add (K.add A B) (evalW K x rest) by
          generalize evalW K x rest = w; lib_ring, z2]
        generalize evalW K x rest = w; lib_ring
      | false =>
        show evalW K x (if monEq s.1 t.1 = true then (if isZeroI (s.2 + t.2) = true then rest else (s.1, s.2 + t.2) :: rest)
          else s :: insertT t rest) = _
        rw [hm, ite_tt, hz, ite_ft]
        show K.add (K.mul (intK K (s.2 + t.2)) (monK K x s.1 0)) (evalW K x rest) =
          K.add (K.mul (intK K t.2) (monK K x t.1 0)) (K.add (K.mul (intK K s.2) (monK K x s.1 0)) (evalW K x rest))
        rw [intK_add, e]
        generalize intK K t.2 = a; generalize intK K s.2 = b; generalize monK K x t.1 0 = u
        generalize evalW K x rest = w; lib_ring
    | false =>
      show evalW K x (if monEq s.1 t.1 = true then (if isZeroI (s.2 + t.2) = true then rest else (s.1, s.2 + t.2) :: rest)
        else s :: insertT t rest) = _
      rw [hm, ite_ft]
      show K.add (termK K x s) (evalW K x (insertT t rest)) = K.add (termK K x t) (K.add (termK K x s) (evalW K x rest))
      rw [eval_insertT x t rest]
      generalize termK K x s = a; generalize termK K x t = b; generalize evalW K x rest = w; lib_ring

theorem eval_foldl (x : Nat → R) : ∀ (p : PolW) (acc : PolW),
    evalW K x (p.foldl (fun acc t => insertT (trimM t.1, t.2) acc) acc) = K.add (evalW K x p) (evalW K x acc)
  | [], acc => by show evalW K x acc = K.add K.zero _; generalize evalW K x acc = w; lib_ring
  | t :: p, acc => by
    show evalW K x (p.foldl (fun acc t => insertT (trimM t.1, t.2) acc) (insertT (trimM t.1, t.2) acc)) = _
    rw [eval_foldl x p, eval_insertT]
    show _ = K.add (K.add (K.mul (intK K t.2) (monK K x t.1 0)) (evalW K x p)) _
    show K.add _ (K.add (K.mul (intK K t.2) (monK K x (trimM t.1) 0)) _) = _
    rw [monK_trim]
    generalize K.mul (intK K t.2) (monK K x t.1 0) = a; generalize evalW K x p = b; generalize evalW K x acc = c; lib_ring

/-- **Normal form keeps the value.** -/
theorem eval_normW (x : Nat → R) (p : PolW) : evalW K x (normW p) = evalW K x p := by
  show evalW K x (p.foldl _ []) = _
  rw [eval_foldl]; show K.add _ K.zero = _; generalize evalW K x p = w; lib_ring

theorem eval_append (x : Nat → R) : ∀ p q : PolW, evalW K x (p ++ q) = K.add (evalW K x p) (evalW K x q)
  | [], q => by show evalW K x q = K.add K.zero _; generalize evalW K x q = w; lib_ring
  | t :: p, q => by
    show K.add _ (evalW K x (p ++ q)) = K.add (K.add _ (evalW K x p)) _
    rw [eval_append x p q]
    generalize K.mul (intK K t.2) (monK K x t.1 0) = a; generalize evalW K x p = b; generalize evalW K x q = c; lib_ring

/-- **evalW (addW f g) = evalW f + evalW g.** -/
theorem eval_addW (x : Nat → R) (p q : PolW) : evalW K x (addW p q) = K.add (evalW K x p) (evalW K x q) := by
  show evalW K x (normW (p ++ q)) = _
  rw [eval_normW, eval_append]

end
end LibPolWEval

#print axioms LibPolWEval.MonW
#print axioms LibPolWEval.PolW
#print axioms LibPolWEval.monEq
#print axioms LibPolWEval.trimM
#print axioms LibPolWEval.isZeroI
#print axioms LibPolWEval.insertT
#print axioms LibPolWEval.normW
#print axioms LibPolWEval.addW
#print axioms LibPolWEval.natK
#print axioms LibPolWEval.intK
#print axioms LibPolWEval.powK
#print axioms LibPolWEval.monK
#print axioms LibPolWEval.evalW
#print axioms LibPolWEval.natK_castN
#print axioms LibPolWEval.intK_castZ
#print axioms LibPolWEval.intK_add
#print axioms LibPolWEval.isZeroI_eq
#print axioms LibPolWEval.intK_zero_of
#print axioms LibPolWEval.monEq_eq
#print axioms LibPolWEval.revAux_app
#print axioms LibPolWEval.app_nil'
#print axioms LibPolWEval.revAux_rev
#print axioms LibPolWEval.rev_rev
#print axioms LibPolWEval.monK_app_zero
#print axioms LibPolWEval.monK_drop
#print axioms LibPolWEval.monK_trim
#print axioms LibPolWEval.termK
#print axioms LibPolWEval.ite_tt
#print axioms LibPolWEval.ite_ft
#print axioms LibPolWEval.eval_insertT
#print axioms LibPolWEval.eval_foldl
#print axioms LibPolWEval.eval_normW
#print axioms LibPolWEval.eval_append
#print axioms LibPolWEval.eval_addW

/-
  lib/acc/AccOrCompose3.lean — T46 shared library (round 1458): the OR approximation applied to the outputs of other
  approximations (one step of the depth-d composition). Inner polynomials p_1..p_m in x (term lists, monomials of
  length n, degree <= d) are put into q = 1 - prod_j (1 - (sum_{i in R_j} p_i)^2) (qP). If every p_i takes the 0/1
  value y_i at x then q(x) = [some sum_{i in R_j} y_i is nonzero mod 3] (tv_qP), and q has degree <= t * 2d (qP_deg).
  For any list X of nonzero 0/1 vectors of length m (the gate inputs that occur), some t-tuple errs on at most |X|/2^t
  of them (apx_list); so the composed polynomial computes OR(y) for all listed y except at most |X|/2^t.
    apx_list                      averaging over an arbitrary list of nonzero vectors
    linP, tv_linP, linP_len, linP_deg
    factorP, prodP, qP, tv_qP, qP_len, qP_deg, qP_or
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccOrApxPoly3

namespace LibAccOrCompose3
open LibAccAnf LibAccAnf3 LibAccAnfGates LibAccAnfOr LibAccAnfMod3 LibAccAnfLit3 LibAccAnfDeg3 LibAccSubsetSum3 LibAccOrApx3
  LibAccOrApxPoly3

/-- **averaging over any list X of nonzero vectors of length m.** -/
theorem apx_list (m t : Nat) (X : List (List Bool)) (hX : ∀ y, y ∈ X → y.length = m ∧ orL y = true) :
    Exists fun Rs => Rs ∈ tuples m t ∧ 2 ^ t * sumL (fun y => ind (allZ Rs y)) X ≤ X.length := by
  have hsum : sumL (fun Rs => 2 ^ t * sumL (fun y => ind (allZ Rs y)) X) (tuples m t) ≤ (tuples m t).length * X.length := by
    have e1 : sumL (fun Rs => 2 ^ t * sumL (fun y => ind (allZ Rs y)) X) (tuples m t) =
        sumL (fun Rs => sumL (fun y => ind (allZ Rs y)) X * 2 ^ t) (tuples m t) :=
      sumL_congr _ _ (fun Rs => Nat.mul_comm _ _) _
    rw [e1, sumL_mulc, sumL_swap, Nat.mul_comm]
    have hb : ∀ y, y ∈ X → 2 ^ t * sumL (fun Rs => ind (allZ Rs y)) (tuples m t) ≤ (tuples m t).length := by
      intro y hy
      have p := hX y hy
      have hb := B_bound y p.2 t
      rw [p.1] at hb
      rw [len_tuples]; exact hb
    have gen : ∀ Y : List (List Bool), (∀ y, y ∈ Y → 2 ^ t * sumL (fun Rs => ind (allZ Rs y)) (tuples m t) ≤ (tuples m t).length) →
        2 ^ t * sumL (fun y => sumL (fun Rs => ind (allZ Rs y)) (tuples m t)) Y ≤ (tuples m t).length * Y.length := by
      intro Y
      induction Y with
      | nil => intro _; exact Nat.zero_le _
      | cons z Y ih =>
        intro hY
        show 2 ^ t * (sumL (fun Rs => ind (allZ Rs z)) (tuples m t) + sumL (fun y => sumL (fun Rs => ind (allZ Rs y)) (tuples m t)) Y) ≤ (tuples m t).length * (Y.length + 1)
        have e : ∀ p q : Nat, 2 ^ t * (p + q) = 2 ^ t * p + 2 ^ t * q := fun p q => by generalize 2 ^ t = w; lib_nat
        have e' : (tuples m t).length * (Y.length + 1) = (tuples m t).length + (tuples m t).length * Y.length := by
          generalize (tuples m t).length = w; generalize Y.length = k; lib_nat
        rw [e, e']
        exact Nat.add_le_add (hY z (List.Mem.head Y)) (ih (fun y hy => hY y (List.Mem.tail z hy)))
    exact gen X hb
  exact exists_le _ _ (tuples m t) (tuples_ne m t) hsum

/-- sum of the inner polynomials selected by R. -/
def linP : List Bool → List (List Tm) → List Tm
  | [], _ => []
  | _ :: _, [] => []
  | false :: R, _ :: P => linP R P
  | true :: R, p :: P => p ++ linP R P

/-- the values of the inner polynomials are the 0/1 vector y. -/
def AllVal (x : List Bool) : List (List Tm) → List Bool → Prop
  | [], [] => True
  | [], _ :: _ => False
  | _ :: _, [] => False
  | p :: P, b :: y => tv x p = b3 b ∧ AllVal x P y

theorem tv_linP (x : List Bool) : ∀ (R : List Bool) (P : List (List Tm)) (y : List Bool),
    R.length = y.length → AllVal x P y → tv x (linP R P) = dot R y
  | [], _, _, _, _ => rfl
  | _ :: _, [], [], h, _ => Nat.noConfusion h
  | _ :: _, [], _ :: _, _, hv => False.elim hv
  | _ :: _, _ :: _, [], h, _ => Nat.noConfusion h
  | false :: R, _ :: P, _ :: y, h, hv => tv_linP x R P y (Nat.succ.inj h) hv.2
  | true :: R, p :: P, b :: y, h, hv => by
    show tv x (p ++ linP R P) = add3 (b3 b) (dot R y)
    rw [tv_app, hv.1, tv_linP x R P y (Nat.succ.inj h) hv.2]

theorem linP_mem (Q : List Bool → Prop) : ∀ (R : List Bool) (P : List (List Tm)),
    (∀ p, p ∈ P → ∀ s, s ∈ p → Q s.2) → ∀ s, s ∈ linP R P → Q s.2
  | [], _, _, _, h => absurd h List.not_mem_nil
  | _ :: _, [], _, _, h => absurd h List.not_mem_nil
  | false :: R, p :: P, hP, s, h => linP_mem Q R P (fun p' h' => hP p' (List.Mem.tail p h')) s h
  | true :: R, p :: P, hP, s, h => by
    cases memT_app_inv s _ _ h with
    | inl h1 => exact hP p (List.Mem.head P) s h1
    | inr h1 => exact linP_mem Q R P (fun p' h' => hP p' (List.Mem.tail p h')) s h1

def factorP (n : Nat) (P : List (List Tm)) (R : List Bool) : List Tm := oneMinus n (pairsT (linP R P) (linP R P))

def prodP (n : Nat) (P : List (List Tm)) : List (List Bool) → List Tm
  | [] => oneT n
  | R :: Rs => pairsT (prodP n P Rs) (factorP n P R)

def qP (n : Nat) (P : List (List Tm)) (Rs : List (List Bool)) : List Tm := oneMinus n (prodP n P Rs)

theorem factorP_mem (n : Nat) (P : List (List Tm)) (R : List Bool) (Q : List Bool → Prop) (h0 : Q (zeroV n))
    (hsq : ∀ s, s ∈ pairsT (linP R P) (linP R P) → Q s.2) : ∀ s, s ∈ factorP n P R → Q s.2 :=
  oneMinus_mem n _ Q h0 hsq

theorem lenP (n : Nat) (P : List (List Tm)) (hP : ∀ p, p ∈ P → ∀ s, s ∈ p → s.2.length = n) (R : List Bool) :
    ∀ s, s ∈ factorP n P R → s.2.length = n :=
  factorP_mem n P R (fun m => m.length = n) (len_zeroV n) (fun s hs => by
    have hl := linP_mem (fun m => m.length = n) R P hP
    exact pairsT_len n _ hl _ hl s hs)

theorem prodP_len (n : Nat) (P : List (List Tm)) (hP : ∀ p, p ∈ P → ∀ s, s ∈ p → s.2.length = n) :
    ∀ Rs : List (List Bool), ∀ s, s ∈ prodP n P Rs → s.2.length = n
  | [], s, h => by
    cases h with
    | head => exact len_zeroV n
    | tail _ h' => exact absurd h' List.not_mem_nil
  | R :: Rs, s, h => pairsT_len n _ (prodP_len n P hP Rs) _ (lenP n P hP R) s h

theorem qP_len (n : Nat) (P : List (List Tm)) (hP : ∀ p, p ∈ P → ∀ s, s ∈ p → s.2.length = n) (Rs : List (List Bool)) :
    ∀ s, s ∈ qP n P Rs → s.2.length = n :=
  oneMinus_mem n _ (fun m => m.length = n) (len_zeroV n) (prodP_len n P hP Rs)

theorem prodP_deg (n d : Nat) (P : List (List Tm)) (hP : ∀ p, p ∈ P → ∀ s, s ∈ p → ones s.2 ≤ d) :
    ∀ Rs : List (List Bool), ∀ s, s ∈ prodP n P Rs → ones s.2 ≤ Rs.length * (d + d)
  | [], s, h => by
    cases h with
    | head => show ones (zeroV n) ≤ 0 * (d + d); rw [ones_zeroV]; exact Nat.zero_le _
    | tail _ h' => exact absurd h' List.not_mem_nil
  | R :: Rs, s, h => by
    have hl := linP_mem (fun m => ones m ≤ d) R P hP
    have hf : ∀ s, s ∈ factorP n P R → ones s.2 ≤ d + d :=
      factorP_mem n P R (fun m => ones m ≤ d + d) (by show ones (zeroV n) ≤ d + d; rw [ones_zeroV]; exact Nat.zero_le _)
        (pairsT_deg d d _ hl _ hl)
    have := pairsT_deg (d + d) (Rs.length * (d + d)) (prodP n P Rs) (prodP_deg n d P hP Rs) (factorP n P R) hf s h
    have e : d + d + Rs.length * (d + d) = (Rs.length + 1) * (d + d) := by
      generalize Rs.length = k; generalize d + d = w; lib_nat
    rw [e] at this; exact this

/-- **the composed polynomial has degree at most t * 2d.** -/
theorem qP_deg (n d : Nat) (P : List (List Tm)) (hP : ∀ p, p ∈ P → ∀ s, s ∈ p → ones s.2 ≤ d) (Rs : List (List Bool)) :
    ∀ s, s ∈ qP n P Rs → ones s.2 ≤ Rs.length * (d + d) :=
  oneMinus_mem n _ (fun m => ones m ≤ Rs.length * (d + d))
    (by show ones (zeroV n) ≤ _; rw [ones_zeroV]; exact Nat.zero_le _) (prodP_deg n d P hP Rs)

theorem tv_prodP (x : List Bool) (P : List (List Tm)) (hP : ∀ p, p ∈ P → ∀ s, s ∈ p → s.2.length = x.length)
    (y : List Bool) (hv : AllVal x P y) : ∀ Rs : List (List Bool), (∀ R, R ∈ Rs → R.length = y.length) →
    tv x (prodP x.length P Rs) = b3 (allZ Rs y)
  | [], _ => by
    show add3 (mul3 .z1 (b3 (leL (zeroV x.length) x))) .z0 = b3 true
    rw [le_zeroV]; rfl
  | R :: Rs, hR => by
    have hR' : ∀ R', R' ∈ Rs → R'.length = y.length := fun R' h' => hR R' (List.Mem.tail R h')
    have hl := linP_mem (fun m => m.length = x.length) R P hP
    show tv x (pairsT (prodP x.length P Rs) (factorP x.length P R)) =
      b3 (eq3 (dot R y) .z0 && allZ Rs y)
    rw [tv_pairsT x _ (prodP_len x.length P hP Rs) _ (lenP x.length P hP R)]
    show mul3 (tv x (oneMinus x.length (pairsT (linP R P) (linP R P)))) _ = _
    rw [tv_oneMinus,
      tv_pairsT x _ hl _ hl, tv_linP x R P y (hR R (List.Mem.head Rs)) hv, sq_ind, tv_prodP x P hP y hv Rs hR', mul_b3]

/-- **value of the composed polynomial where the inner polynomials are 0/1-valued.** -/
theorem tv_qP (x : List Bool) (P : List (List Tm)) (hP : ∀ p, p ∈ P → ∀ s, s ∈ p → s.2.length = x.length)
    (y : List Bool) (hv : AllVal x P y) (Rs : List (List Bool)) (hR : ∀ R, R ∈ Rs → R.length = y.length) :
    tv x (qP x.length P Rs) = b3 (!(allZ Rs y)) := by
  show tv x (oneMinus x.length (prodP x.length P Rs)) = _
  rw [tv_oneMinus, tv_prodP x P hP y hv Rs hR]
  cases allZ Rs y <;> rfl

/-- **the composed polynomial computes OR(y) when y = 0 or the tuple does not err on y.** -/
theorem qP_or (x : List Bool) (P : List (List Tm)) (hP : ∀ p, p ∈ P → ∀ s, s ∈ p → s.2.length = x.length)
    (y : List Bool) (hv : AllVal x P y) (Rs : List (List Bool)) (hR : ∀ R, R ∈ Rs → R.length = y.length)
    (hc : allZ Rs y = false ∨ orL y = false) : tv x (qP x.length P Rs) = b3 (orL y) := by
  rw [tv_qP x P hP y hv Rs hR]
  cases hc with
  | inl hz => rw [hz]; cases ho : orL y with
    | true => rfl
    | false => rw [allZ_zero y ho Rs] at hz; exact Bool.noConfusion hz
  | inr h0 => rw [allZ_zero y h0 Rs, h0]; rfl

end LibAccOrCompose3

#print axioms LibAccOrCompose3.apx_list
#print axioms LibAccOrCompose3.tv_linP
#print axioms LibAccOrCompose3.linP_mem
#print axioms LibAccOrCompose3.factorP_mem
#print axioms LibAccOrCompose3.lenP
#print axioms LibAccOrCompose3.prodP_len
#print axioms LibAccOrCompose3.qP_len
#print axioms LibAccOrCompose3.prodP_deg
#print axioms LibAccOrCompose3.qP_deg
#print axioms LibAccOrCompose3.tv_prodP
#print axioms LibAccOrCompose3.tv_qP
#print axioms LibAccOrCompose3.qP_or

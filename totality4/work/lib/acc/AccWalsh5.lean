import lib.acc.AccWin5
/-
  lib/acc/AccWalsh5.lean — T46 shared library, P vs NP cell 5' (round 304, W37). Bridge from AccWin5 to Walsh sums.
  For T ⊆ [n] given by its membership list ts and x ∈ {0,1}^n, term ts x = X^(|x| mod 5) · (−1)^|x ∧ T| in
  R = F_3[X]/(X^5 − 1); the coefficient of X^r in Σ_x term ts x is Σ_{|x| ≡ r mod 5} χ_T(x) mod 3. wsum_eq: this sum equals
  (1 + X)^(n − |T|) (1 − X)^|T| (in the it-form Q a b). walsh_win5: for any a, b the residue-0 Walsh sums at levels
  b + 1, …, b + 4 (with a + 3, …, a non-members) are not all zero mod 3 — the Walsh coefficient of [|x| ≢ 0 mod 5] at a
  nonempty T is minus this sum, so no 4 consecutive nonempty Walsh levels vanish.
    Z5, succ5, w5, neg, sg, pos, addR, zero, sumR, allX, term, Q, fac, sh, cntF, cntT, neg_add, mul_shF, mul_shT,
    addR_shF, addR_shT, add_fac, pos_sh, term_true, term_false, sumR_app, sumR_shift, sumR_term, swap, it_gm_comm,
    G, G_Q, Q_succ, wsum_eq, walsh_win5
  Lean 4 core only, proofs by hand, no axioms.
-/
namespace LibAccWalsh5
open LibAccWin5
open LibAccWin5.Z3

inductive Z5 | r0 | r1 | r2 | r3 | r4
deriving DecidableEq

open Z5

def succ5 : Z5 → Z5
  | r0 => r1
  | r1 => r2
  | r2 => r3
  | r3 => r4
  | r4 => r0

/-- |x| mod 5. -/
def w5 : List Bool → Z5
  | [] => r0
  | true :: x => succ5 (w5 x)
  | false :: x => w5 x

def neg : Z3 → Z3
  | z0 => z0
  | z1 => z2
  | z2 => z1

/-- (−1)^|x ∧ T| in F_3. -/
def sg : List Bool → List Bool → Z3
  | [], _ => z1
  | _ :: _, [] => z1
  | t :: ts, b :: x => cond (t && b) (neg (sg ts x)) (sg ts x)

/-- c · X^k. -/
def pos : Z5 → Z3 → R5
  | r0, c => ⟨c, z0, z0, z0, z0⟩
  | r1, c => ⟨z0, c, z0, z0, z0⟩
  | r2, c => ⟨z0, z0, c, z0, z0⟩
  | r3, c => ⟨z0, z0, z0, c, z0⟩
  | r4, c => ⟨z0, z0, z0, z0, c⟩

def addR (x y : R5) : R5 := ⟨add x.a0 y.a0, add x.a1 y.a1, add x.a2 y.a2, add x.a3 y.a3, add x.a4 y.a4⟩

def zero : R5 := ⟨z0, z0, z0, z0, z0⟩

def sumR : List R5 → R5
  | [] => zero
  | y :: ys => addR y (sumR ys)

/-- all x ∈ {0,1}^n, n = length of the membership list. -/
def allX : List Bool → List (List Bool)
  | [] => [[]]
  | _ :: ts => (allX ts).map (fun x => false :: x) ++ (allX ts).map (fun x => true :: x)

def term (ts x : List Bool) : R5 := pos (w5 x) (sg ts x)

/-- Q a b = (1 + X)^a (1 − X)^b. -/
def Q (a b : Nat) : R5 := it gp a (it gm b one)

def fac : Bool → R5
  | false => gp
  | true => gm

/-- X and −X. -/
def sh : Bool → R5
  | false => ⟨z0, z1, z0, z0, z0⟩
  | true => ⟨z0, z2, z0, z0, z0⟩

def cntF : List Bool → Nat
  | [] => 0
  | true :: ts => cntF ts
  | false :: ts => cntF ts + 1

def cntT : List Bool → Nat
  | [] => 0
  | true :: ts => cntT ts + 1
  | false :: ts => cntT ts

theorem neg_add (a b : Z3) : neg (add a b) = add (neg a) (neg b) := by
  cases a <;> cases b <;> rfl

theorem mul_shF (x : R5) : mulR x (sh false) = ⟨x.a4, x.a0, x.a1, x.a2, x.a3⟩ := by
  cases x with
  | mk a0 a1 a2 a3 a4 => cases a0 <;> cases a1 <;> cases a2 <;> cases a3 <;> cases a4 <;> rfl

theorem mul_shT (x : R5) : mulR x (sh true) = ⟨neg x.a4, neg x.a0, neg x.a1, neg x.a2, neg x.a3⟩ := by
  cases x with
  | mk a0 a1 a2 a3 a4 => cases a0 <;> cases a1 <;> cases a2 <;> cases a3 <;> cases a4 <;> rfl

theorem addR_shF (x y : R5) : mulR (addR x y) (sh false) = addR (mulR x (sh false)) (mulR y (sh false)) := by
  rw [mul_shF, mul_shF, mul_shF]; rfl

theorem addR_shT (x y : R5) : mulR (addR x y) (sh true) = addR (mulR x (sh true)) (mulR y (sh true)) := by
  rw [mul_shT, mul_shT, mul_shT]
  show (⟨neg (add x.a4 y.a4), neg (add x.a0 y.a0), neg (add x.a1 y.a1), neg (add x.a2 y.a2), neg (add x.a3 y.a3)⟩ : R5) = _
  rw [neg_add, neg_add, neg_add, neg_add, neg_add]; rfl

theorem add_fac (t : Bool) (x : R5) : addR x (mulR x (sh t)) = mulR x (fac t) := by
  cases x with
  | mk a0 a1 a2 a3 a4 => cases t <;> cases a0 <;> cases a1 <;> cases a2 <;> cases a3 <;> cases a4 <;> rfl

theorem pos_sh (t : Bool) (k : Z5) (c : Z3) : mulR (pos k c) (sh t) = pos (succ5 k) (cond t (neg c) c) := by
  cases t <;> cases k <;> cases c <;> rfl

theorem term_true (t : Bool) (ts x : List Bool) : term (t :: ts) (true :: x) = mulR (term ts x) (sh t) := by
  show pos (succ5 (w5 x)) (cond (t && true) (neg (sg ts x)) (sg ts x)) = mulR (pos (w5 x) (sg ts x)) (sh t)
  rw [pos_sh]
  cases t <;> rfl

theorem term_false (t : Bool) (ts x : List Bool) : term (t :: ts) (false :: x) = term ts x := by
  show pos (w5 x) (cond (t && false) (neg (sg ts x)) (sg ts x)) = pos (w5 x) (sg ts x)
  cases t <;> rfl

theorem sumR_app : ∀ A B : List R5, sumR (A ++ B) = addR (sumR A) (sumR B)
  | [], B => by
    show sumR B = addR zero (sumR B)
    cases (sumR B) with
    | mk a0 a1 a2 a3 a4 => rfl
  | y :: A, B => by
    show addR y (sumR (A ++ B)) = addR (addR y (sumR A)) (sumR B)
    rw [sumR_app A B]
    generalize sumR A = u
    generalize sumR B = v
    cases y with
    | mk a0 a1 a2 a3 a4 =>
      cases u with
      | mk u0 u1 u2 u3 u4 =>
        cases v with
        | mk v0 v1 v2 v3 v4 =>
          show (⟨add a0 (add u0 v0), add a1 (add u1 v1), add a2 (add u2 v2), add a3 (add u3 v3), add a4 (add u4 v4)⟩ : R5)
            = ⟨add (add a0 u0) v0, add (add a1 u1) v1, add (add a2 u2) v2, add (add a3 u3) v3, add (add a4 u4) v4⟩
          rw [z_assoc a0, z_assoc a1, z_assoc a2, z_assoc a3, z_assoc a4]
where
  z_assoc : ∀ a b c : Z3, add a (add b c) = add (add a b) c := by
    intro a b c; cases a <;> cases b <;> cases c <;> rfl

theorem sh_zero (t : Bool) : mulR zero (sh t) = zero := by cases t <;> rfl

theorem sumR_shift (t : Bool) (f : List Bool → R5) :
    ∀ L : List (List Bool), sumR (L.map (fun x => mulR (f x) (sh t))) = mulR (sumR (L.map f)) (sh t)
  | [] => (sh_zero t).symm
  | x :: L => by
    show addR (mulR (f x) (sh t)) (sumR (L.map (fun x => mulR (f x) (sh t)))) = mulR (addR (f x) (sumR (L.map f))) (sh t)
    rw [sumR_shift t f L]
    cases t
    · exact (addR_shF _ _).symm
    · exact (addR_shT _ _).symm

theorem map_congr' {α β : Type} (f g : α → β) (h : ∀ a, f a = g a) : ∀ L : List α, L.map f = L.map g
  | [] => rfl
  | a :: L => by
    show f a :: L.map f = g a :: L.map g
    rw [h a, map_congr' f g h L]

theorem map_map' {α β γ : Type} (f : α → β) (g : β → γ) : ∀ L : List α, (L.map f).map g = L.map (fun a => g (f a))
  | [] => rfl
  | a :: L => by
    show g (f a) :: (L.map f).map g = g (f a) :: L.map (fun a => g (f a))
    rw [map_map' f g L]

/-- the Walsh-sum vector of T obeys the product recursion. -/
def G : List Bool → R5
  | [] => one
  | t :: ts => mulR (G ts) (fac t)

theorem sumR_term : ∀ ts : List Bool, sumR ((allX ts).map (term ts)) = G ts
  | [] => rfl
  | t :: ts => by
    show sumR (((allX ts).map (fun x => false :: x) ++ (allX ts).map (fun x => true :: x)).map (term (t :: ts)))
      = mulR (G ts) (fac t)
    have e : ∀ A B : List (List Bool), (A ++ B).map (term (t :: ts)) = A.map (term (t :: ts)) ++ B.map (term (t :: ts)) := by
      intro A B
      induction A with
      | nil => rfl
      | cons a A ih => exact congrArg (List.cons (term (t :: ts) a)) ih
    rw [e, sumR_app, map_map', map_map',
      map_congr' (fun x => term (t :: ts) (false :: x)) (term ts) (fun x => term_false t ts x),
      map_congr' (fun x => term (t :: ts) (true :: x)) (fun x => mulR (term ts x) (sh t)) (fun x => term_true t ts x),
      sumR_shift, sumR_term ts, add_fac]

theorem swap (x : R5) : mulR (mulR x gm) gp = mulR (mulR x gp) gm := by
  cases x with
  | mk a0 a1 a2 a3 a4 => cases a0 <;> cases a1 <;> cases a2 <;> cases a3 <;> cases a4 <;> rfl

theorem it_gm_comm (y : R5) : ∀ a, mulR (it gp a y) gm = it gp a (mulR y gm)
  | 0 => rfl
  | a + 1 => by
    show mulR (mulR (it gp a y) gp) gm = mulR (it gp a (mulR y gm)) gp
    rw [← swap, it_gm_comm y a]

theorem G_Q : ∀ ts : List Bool, G ts = Q (cntF ts) (cntT ts)
  | [] => rfl
  | true :: ts => by
    show mulR (G ts) gm = it gp (cntF ts) (mulR (it gm (cntT ts) one) gm)
    rw [G_Q ts]; exact it_gm_comm _ _
  | false :: ts => by
    show mulR (G ts) gp = mulR (it gp (cntF ts) (it gm (cntT ts) one)) gp
    rw [G_Q ts]; rfl

/-- **Walsh sums of T are (1 + X)^(n − |T|) (1 − X)^|T| modulo X^5 − 1 over F_3.** -/
theorem wsum_eq (ts : List Bool) : sumR ((allX ts).map (term ts)) = Q (cntF ts) (cntT ts) :=
  (sumR_term ts).trans (G_Q ts)

theorem gm_one : ∀ k, it gm (k + 1) one = it gm k gm
  | 0 => rfl
  | k + 1 => by
    show mulR (it gm (k + 1) one) gm = mulR (it gm k gm) gm
    rw [gm_one k]

theorem Q_succ (a b : Nat) : Q a (b + 1) = P a b := by
  show it gp a (it gm (b + 1) one) = it gp a (it gm b gm)
  rw [gm_one]

/-- **No four consecutive nonempty Walsh levels of [|x| ≡ 0 mod 5] vanish mod 3.** -/
theorem walsh_win5 (a b : Nat) :
    (nz (L (Q (a + 3) (b + 1))) || nz (L (Q (a + 2) (b + 1 + 1))) || nz (L (Q (a + 1) (b + 2 + 1)))
      || nz (L (Q a (b + 3 + 1)))) = true := by
  rw [Q_succ, Q_succ, Q_succ, Q_succ]
  exact win5 a b

end LibAccWalsh5

#print axioms LibAccWalsh5.neg_add
#print axioms LibAccWalsh5.mul_shF
#print axioms LibAccWalsh5.mul_shT
#print axioms LibAccWalsh5.addR_shF
#print axioms LibAccWalsh5.addR_shT
#print axioms LibAccWalsh5.add_fac
#print axioms LibAccWalsh5.pos_sh
#print axioms LibAccWalsh5.term_true
#print axioms LibAccWalsh5.term_false
#print axioms LibAccWalsh5.sumR_app
#print axioms LibAccWalsh5.sh_zero
#print axioms LibAccWalsh5.sumR_shift
#print axioms LibAccWalsh5.map_congr'
#print axioms LibAccWalsh5.map_map'
#print axioms LibAccWalsh5.sumR_term
#print axioms LibAccWalsh5.swap
#print axioms LibAccWalsh5.it_gm_comm
#print axioms LibAccWalsh5.G_Q
#print axioms LibAccWalsh5.wsum_eq
#print axioms LibAccWalsh5.gm_one
#print axioms LibAccWalsh5.Q_succ
#print axioms LibAccWalsh5.walsh_win5

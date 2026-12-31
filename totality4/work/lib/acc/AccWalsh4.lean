/-
  lib/acc/AccWalsh4.lean — T46 shared library, P vs NP cell 5' (round 1409, wall W67 route V2). **F_3 Walsh sums of the
  second count bit.** In R = F_3[X]/(X^4 − 1), term ts x = X^(|x| mod 4) · (−1)^|x ∧ T| (T given by its membership list
  ts); wsum_eq: Σ_x term ts x = (1 + X)^(n − |T|) (1 − X)^|T|. The F_3 Walsh sum Σ_x b2(|x|) (−1)^|x ∧ T| of the second
  count bit b2(w) = [w mod 4 ∈ {2, 3}] is L2 of this sum (coefficients of X^2 and X^3). walsh_b2_win: for all a, b, one of
  L2((1+X)^(a+1) (1−X)^(b+1)), L2((1+X)^a (1−X)^(b+2)) is nonzero — no two consecutive nonempty Walsh levels of b2
  vanish mod 3 (so at least about half of all T carry a nonzero coefficient; round 1407). Proof: (1 ± X)^9 = (1 ± X), so the
  window is periodic (period 8 in each exponent once it is at least 1); the 72 base cases are checked by decide.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccWalsh5
namespace LibAccWalsh4
set_option autoImplicit false
open LibAccWin5 (Z3 add mul nz per_ind allB allB_spec)
open LibAccWin5.Z3
open LibAccWalsh5 (neg allX cntF cntT neg_add map_congr' map_map')

inductive Z4 | r0 | r1 | r2 | r3
deriving DecidableEq

open Z4

def succ4 : Z4 → Z4
  | r0 => r1
  | r1 => r2
  | r2 => r3
  | r3 => r0

/-- |x| mod 4. -/
def w4 : List Bool → Z4
  | [] => r0
  | b :: x => cond b (succ4 (w4 x)) (w4 x)

structure R4 where
  a0 : Z3
  a1 : Z3
  a2 : Z3
  a3 : Z3
deriving DecidableEq

def s4 (a b c d : Z3) : Z3 := add (add (add a b) c) d

/-- multiplication modulo X^4 − 1. -/
def mulR (x y : R4) : R4 :=
  ⟨s4 (mul x.a0 y.a0) (mul x.a1 y.a3) (mul x.a2 y.a2) (mul x.a3 y.a1),
   s4 (mul x.a0 y.a1) (mul x.a1 y.a0) (mul x.a2 y.a3) (mul x.a3 y.a2),
   s4 (mul x.a0 y.a2) (mul x.a1 y.a1) (mul x.a2 y.a0) (mul x.a3 y.a3),
   s4 (mul x.a0 y.a3) (mul x.a1 y.a2) (mul x.a2 y.a1) (mul x.a3 y.a0)⟩

def one : R4 := ⟨z1, z0, z0, z0⟩
def gp : R4 := ⟨z1, z1, z0, z0⟩
def gm : R4 := ⟨z1, z2, z0, z0⟩

def it (g : R4) : Nat → R4 → R4
  | 0, x => x
  | k + 1, x => mulR (it g k x) g

theorem it_add (g : R4) (p : Nat) (x : R4) : ∀ k, it g (p + k) x = it g k (it g p x)
  | 0 => rfl
  | k + 1 => by
    show mulR (it g (p + k) x) g = mulR (it g k (it g p x)) g
    rw [it_add g p x k]

def sg : List Bool → List Bool → Z3
  | [], _ => z1
  | _ :: _, [] => z1
  | t :: ts, b :: x => cond (t && b) (neg (sg ts x)) (sg ts x)

def pos : Z4 → Z3 → R4
  | r0, c => ⟨c, z0, z0, z0⟩
  | r1, c => ⟨z0, c, z0, z0⟩
  | r2, c => ⟨z0, z0, c, z0⟩
  | r3, c => ⟨z0, z0, z0, c⟩

def addR (x y : R4) : R4 := ⟨add x.a0 y.a0, add x.a1 y.a1, add x.a2 y.a2, add x.a3 y.a3⟩

def zero : R4 := ⟨z0, z0, z0, z0⟩

def sumR : List R4 → R4
  | [] => zero
  | y :: ys => addR y (sumR ys)

def term (ts x : List Bool) : R4 := pos (w4 x) (sg ts x)

/-- Q a b = (1 + X)^a (1 − X)^b. -/
def Q (a b : Nat) : R4 := it gp a (it gm b one)

def fac : Bool → R4
  | false => gp
  | true => gm

def sh : Bool → R4
  | false => ⟨z0, z1, z0, z0⟩
  | true => ⟨z0, z2, z0, z0⟩

theorem mul_shF (x : R4) : mulR x (sh false) = ⟨x.a3, x.a0, x.a1, x.a2⟩ := by
  cases x with
  | mk a0 a1 a2 a3 => cases a0 <;> cases a1 <;> cases a2 <;> cases a3 <;> rfl

theorem mul_shT (x : R4) : mulR x (sh true) = ⟨neg x.a3, neg x.a0, neg x.a1, neg x.a2⟩ := by
  cases x with
  | mk a0 a1 a2 a3 => cases a0 <;> cases a1 <;> cases a2 <;> cases a3 <;> rfl

theorem addR_shF (x y : R4) : mulR (addR x y) (sh false) = addR (mulR x (sh false)) (mulR y (sh false)) := by
  rw [mul_shF, mul_shF, mul_shF]; rfl

theorem addR_shT (x y : R4) : mulR (addR x y) (sh true) = addR (mulR x (sh true)) (mulR y (sh true)) := by
  rw [mul_shT, mul_shT, mul_shT]
  show (⟨neg (add x.a3 y.a3), neg (add x.a0 y.a0), neg (add x.a1 y.a1), neg (add x.a2 y.a2)⟩ : R4) = _
  rw [neg_add, neg_add, neg_add, neg_add]; rfl

theorem add_fac (t : Bool) (x : R4) : addR x (mulR x (sh t)) = mulR x (fac t) := by
  cases x with
  | mk a0 a1 a2 a3 => cases t <;> cases a0 <;> cases a1 <;> cases a2 <;> cases a3 <;> rfl

theorem pos_sh (t : Bool) (k : Z4) (c : Z3) : mulR (pos k c) (sh t) = pos (succ4 k) (cond t (neg c) c) := by
  cases t <;> cases k <;> cases c <;> rfl

theorem term_true (t : Bool) (ts x : List Bool) : term (t :: ts) (true :: x) = mulR (term ts x) (sh t) := by
  show pos (succ4 (w4 x)) (cond (t && true) (neg (sg ts x)) (sg ts x)) = mulR (pos (w4 x) (sg ts x)) (sh t)
  rw [pos_sh]
  cases t <;> rfl

theorem term_false (t : Bool) (ts x : List Bool) : term (t :: ts) (false :: x) = term ts x := by
  show pos (w4 x) (cond (t && false) (neg (sg ts x)) (sg ts x)) = pos (w4 x) (sg ts x)
  cases t <;> rfl

theorem z_assoc (a b c : Z3) : add a (add b c) = add (add a b) c := by
  cases a <;> cases b <;> cases c <;> rfl

theorem sumR_app : ∀ A B : List R4, sumR (A ++ B) = addR (sumR A) (sumR B)
  | [], B => by
    show sumR B = addR zero (sumR B)
    cases (sumR B) with
    | mk a0 a1 a2 a3 => rfl
  | y :: A, B => by
    show addR y (sumR (A ++ B)) = addR (addR y (sumR A)) (sumR B)
    rw [sumR_app A B]
    generalize sumR A = u
    generalize sumR B = v
    cases y with
    | mk a0 a1 a2 a3 =>
      cases u with
      | mk u0 u1 u2 u3 =>
        cases v with
        | mk v0 v1 v2 v3 =>
          show (⟨add a0 (add u0 v0), add a1 (add u1 v1), add a2 (add u2 v2), add a3 (add u3 v3)⟩ : R4)
            = ⟨add (add a0 u0) v0, add (add a1 u1) v1, add (add a2 u2) v2, add (add a3 u3) v3⟩
          rw [z_assoc a0, z_assoc a1, z_assoc a2, z_assoc a3]

theorem sh_zero (t : Bool) : mulR zero (sh t) = zero := by cases t <;> rfl

theorem sumR_shift (t : Bool) (f : List Bool → R4) :
    ∀ L : List (List Bool), sumR (L.map (fun x => mulR (f x) (sh t))) = mulR (sumR (L.map f)) (sh t)
  | [] => (sh_zero t).symm
  | x :: L => by
    show addR (mulR (f x) (sh t)) (sumR (L.map (fun x => mulR (f x) (sh t)))) = mulR (addR (f x) (sumR (L.map f))) (sh t)
    rw [sumR_shift t f L]
    cases t
    · exact (addR_shF _ _).symm
    · exact (addR_shT _ _).symm

def G : List Bool → R4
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

theorem swap (x : R4) : mulR (mulR x gm) gp = mulR (mulR x gp) gm := by
  cases x with
  | mk a0 a1 a2 a3 => cases a0 <;> cases a1 <;> cases a2 <;> cases a3 <;> rfl

theorem it_gm_comm (y : R4) : ∀ a, mulR (it gp a y) gm = it gp a (mulR y gm)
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

/-- **wsum_eq**: the Walsh-sum vector of T is (1 + X)^(n − |T|) (1 − X)^|T| modulo X^4 − 1 over F_3. -/
theorem wsum_eq (ts : List Bool) : sumR ((allX ts).map (term ts)) = Q (cntF ts) (cntT ts) :=
  (sumR_term ts).trans (G_Q ts)

/-- The second-count-bit functional: coefficients of X^2 and X^3. -/
def L2 (x : R4) : Z3 := add x.a2 x.a3

theorem gp9 (y : R4) : it gp 9 y = it gp 1 y := by
  cases y with
  | mk a0 a1 a2 a3 => cases a0 <;> cases a1 <;> cases a2 <;> cases a3 <;> rfl

theorem gm9 (y : R4) : it gm 9 y = it gm 1 y := by
  cases y with
  | mk a0 a1 a2 a3 => cases a0 <;> cases a1 <;> cases a2 <;> cases a3 <;> rfl

theorem Q_a (a b : Nat) : Q (a + 1 + 8) b = Q (a + 1) b := by
  show it gp (a + 1 + 8) (it gm b one) = it gp (a + 1) (it gm b one)
  rw [show a + 1 + 8 = 9 + a by lib_nat, show a + 1 = 1 + a by lib_nat, it_add, it_add, gp9]

theorem Q_b (a b : Nat) : Q a (b + 1 + 8) = Q a (b + 1) := by
  show it gp a (it gm (b + 1 + 8) one) = it gp a (it gm (b + 1) one)
  rw [show b + 1 + 8 = 9 + b by lib_nat, show b + 1 = 1 + b by lib_nat, it_add gm 9, it_add gm 1, gm9]

def wn2 (a b : Nat) : Bool := nz (L2 (Q (a + 1) (b + 1))) || nz (L2 (Q a (b + 2)))

theorem wn2_b (a b : Nat) : wn2 a (b + 8) = wn2 a b := by
  unfold wn2
  rw [show b + 8 + 1 = b + 1 + 8 by lib_nat, show b + 8 + 2 = (b + 1) + 1 + 8 by lib_nat, Q_b, Q_b]

theorem wn2_a (a b : Nat) : wn2 (a + 1 + 8) b = wn2 (a + 1) b := by
  unfold wn2
  rw [show a + 1 + 8 + 1 = (a + 1) + 1 + 8 by lib_nat, Q_a, Q_a]

theorem base_ok : allB (fun a => allB (fun b => wn2 a b) 8) 9 = true := by decide

theorem wn2_small (a : Nat) (ha : a < 9) : ∀ b, wn2 a b = true :=
  per_ind (fun b => wn2 a b = true) 8 (by decide)
    (fun b hb => allB_spec _ 8 (allB_spec _ 9 base_ok a ha) b hb)
    (fun b h => by rw [wn2_b]; exact h)

theorem wn2_all (b : Nat) : ∀ a, wn2 a b = true := by
  intro a
  match Nat.lt_or_ge a 9 with
  | .inl h => exact wn2_small a h b
  | .inr h =>
    have key : ∀ c, wn2 (c + 1) b = true :=
      per_ind (fun c => wn2 (c + 1) b = true) 8 (by decide)
        (fun c hc => wn2_small (c + 1) (Nat.succ_lt_succ hc) b)
        (fun c hc => by
          rw [show c + 8 + 1 = c + 1 + 8 by lib_nat, wn2_a]; exact hc)
    obtain ⟨d, hd⟩ := Nat.le.dest h
    rw [← hd, show 9 + d = (d + 8) + 1 by lib_nat]
    exact key (d + 8)

/-- **walsh_b2_win**: no two consecutive nonempty F_3 Walsh levels of the second count bit vanish. -/
theorem walsh_b2_win (a b : Nat) : (nz (L2 (Q (a + 1) (b + 1))) || nz (L2 (Q a (b + 2)))) = true := wn2_all b a

end LibAccWalsh4

#print axioms LibAccWalsh4.w4
#print axioms LibAccWalsh4.mulR
#print axioms LibAccWalsh4.mul_shF
#print axioms LibAccWalsh4.mul_shT
#print axioms LibAccWalsh4.addR_shF
#print axioms LibAccWalsh4.addR_shT
#print axioms LibAccWalsh4.add_fac
#print axioms LibAccWalsh4.pos_sh
#print axioms LibAccWalsh4.term_true
#print axioms LibAccWalsh4.term_false
#print axioms LibAccWalsh4.z_assoc
#print axioms LibAccWalsh4.sumR_app
#print axioms LibAccWalsh4.sh_zero
#print axioms LibAccWalsh4.sumR_shift
#print axioms LibAccWalsh4.sumR_term
#print axioms LibAccWalsh4.swap
#print axioms LibAccWalsh4.it_gm_comm
#print axioms LibAccWalsh4.G_Q
#print axioms LibAccWalsh4.wsum_eq
#print axioms LibAccWalsh4.gp9
#print axioms LibAccWalsh4.gm9
#print axioms LibAccWalsh4.Q_a
#print axioms LibAccWalsh4.Q_b
#print axioms LibAccWalsh4.wn2_b
#print axioms LibAccWalsh4.wn2_a
#print axioms LibAccWalsh4.base_ok
#print axioms LibAccWalsh4.wn2_small
#print axioms LibAccWalsh4.wn2_all
#print axioms LibAccWalsh4.walsh_b2_win

#print axioms LibAccWalsh4.it_add

import lib.acc.AccDeg3
/-
  lib/acc/AccDegMul.lean — T46 shared library, P vs NP cell 5' (round 429, exact degree mod 3, part 2). Fixing an
  input (Rs j b f: f with x_j = b) does not raise the degree (deg_res): for i ≠ j the derivative commutes with the
  restriction (upd_swap), and D_j of a function that ignores x_j is 0 (upd_same). Product rule mod 3:
  D_i(fg) = D_i f * g(x_i = 1) + f(x_i = 0) * D_i g (prod_rule), so deg(fg) ≤ deg f + deg g (deg_mul).
  Functions are assumed to respect pointwise equal inputs (Resp), which replaces funext.
    upd_swap, upd_same, resp_upd, md_D, resp_D, resp_Rs, resp_mul, D_res_ne, D_res_eq, deg_res, md_lin, prod_rule, zero_mul_deg, mul_zero_deg, deg_mul
  Lean 4 core only, proofs by hand, no axioms.
-/
namespace LibAccDegMul
open LibMod
open LibAccDeg3 (upd D Deg Resp deg_congr deg_add deg_zero_fun)

/-- f with input j fixed to b. -/
def Rs (j : Nat) (b : Bool) (f : (Nat → Bool) → Nat) : (Nat → Bool) → Nat := fun x => f (upd x j b)

theorem upd_swap (x : Nat → Bool) (i j : Nat) (a b : Bool) (h : Nat.beq i j = false) (k : Nat) :
    upd (upd x i a) j b k = upd (upd x j b) i a k := by
  show cond (Nat.beq k j) b (cond (Nat.beq k i) a (x k)) = cond (Nat.beq k i) a (cond (Nat.beq k j) b (x k))
  cases hj : Nat.beq k j with
  | false => rfl
  | true =>
    cases hi : Nat.beq k i with
    | false => rfl
    | true =>
      have hij : i = j := (Nat.eq_of_beq_eq_true hi).symm.trans (Nat.eq_of_beq_eq_true hj)
      subst hij
      exact Bool.noConfusion (h.symm.trans (beq_self i))

theorem upd_same (x : Nat → Bool) (j : Nat) (a b : Bool) (k : Nat) : upd (upd x j a) j b k = upd x j b k := by
  show cond (Nat.beq k j) b (cond (Nat.beq k j) a (x k)) = cond (Nat.beq k j) b (x k)
  cases Nat.beq k j <;> rfl

theorem resp_upd (x y : Nat → Bool) (h : ∀ k, x k = y k) (i : Nat) (b : Bool) (k : Nat) : upd x i b k = upd y i b k := by
  show cond (Nat.beq k i) b (x k) = cond (Nat.beq k i) b (y k)
  rw [h k]

theorem resp_D (i : Nat) (f : (Nat → Bool) → Nat) (hf : Resp f) : Resp (D i f) := fun x y h => by
  show md 3 (f (upd x i true) + 2 * f (upd x i false)) = md 3 (f (upd y i true) + 2 * f (upd y i false))
  rw [hf _ _ (resp_upd x y h i true), hf _ _ (resp_upd x y h i false)]

theorem resp_Rs (j : Nat) (b : Bool) (f : (Nat → Bool) → Nat) (hf : Resp f) : Resp (Rs j b f) := fun x y h =>
  hf _ _ (resp_upd x y h j b)

theorem resp_mul (f g : (Nat → Bool) → Nat) (hf : Resp f) (hg : Resp g) : Resp (fun x => f x * g x) := fun x y h => by
  show f x * g x = f y * g y
  rw [hf x y h, hg x y h]

theorem md_D (i : Nat) (f : (Nat → Bool) → Nat) (x : Nat → Bool) : md 3 (D i f x) = D i f x :=
  md_md (by decide : 0 < 3) _

theorem D_res_ne (i j : Nat) (b : Bool) (f : (Nat → Bool) → Nat) (hf : Resp f) (h : Nat.beq i j = false) (x : Nat → Bool) :
    D i (Rs j b f) x = Rs j b (D i f) x := by
  show md 3 (f (upd (upd x i true) j b) + 2 * f (upd (upd x i false) j b))
    = md 3 (f (upd (upd x j b) i true) + 2 * f (upd (upd x j b) i false))
  rw [hf _ _ (upd_swap x i j true b h), hf _ _ (upd_swap x i j false b h)]

theorem D_res_eq (j : Nat) (b : Bool) (f : (Nat → Bool) → Nat) (hf : Resp f) (x : Nat → Bool) :
    md 3 (D j (Rs j b f) x) = 0 := by
  show md 3 (md 3 (f (upd (upd x j true) j b) + 2 * f (upd (upd x j false) j b))) = 0
  rw [hf _ _ (upd_same x j true b), hf _ _ (upd_same x j false b), md_md (by decide : 0 < 3)]
  generalize f (upd x j b) = c
  have : c + 2 * c = 0 + 3 * c := by lib_nat
  rw [this, md_add_mul (by decide : 0 < 3)]; rfl

/-- **Fixing an input does not raise the degree.** -/
theorem deg_res (j : Nat) (b : Bool) : ∀ (k : Nat) (f : (Nat → Bool) → Nat), Resp f → Deg k f → Deg k (Rs j b f)
  | 0, f, hf, hd => fun i x => by
    cases h : Nat.beq i j with
    | false => rw [D_res_ne i j b f hf h x]; exact hd i (upd x j b)
    | true =>
      rw [Nat.eq_of_beq_eq_true h]
      exact (md_D j (Rs j b f) x).symm.trans (D_res_eq j b f hf x)
  | k + 1, f, hf, hd => fun i => by
    cases h : Nat.beq i j with
    | false =>
      exact deg_congr k (Rs j b (D i f)) (D i (Rs j b f)) (fun x => by rw [D_res_ne i j b f hf h x])
        (deg_res j b k (D i f) (resp_D i f hf) (hd i))
    | true =>
      rw [Nat.eq_of_beq_eq_true h]
      exact deg_zero_fun k _ (fun x => D_res_eq j b f hf x)

theorem md_lin (A B c d : Nat) : md 3 (md 3 A * c + d * md 3 B) = md 3 (A * c + d * B) := by
  rw [md_add (by decide : 0 < 3), md_mul_l (by decide : 0 < 3), md_mul_r (by decide : 0 < 3),
    ← md_add (by decide : 0 < 3)]

/-- **Product rule mod 3.** -/
theorem prod_rule (i : Nat) (f g : (Nat → Bool) → Nat) (x : Nat → Bool) :
    md 3 (D i (fun y => f y * g y) x) = md 3 (D i f x * Rs i true g x + Rs i false f x * D i g x) := by
  show md 3 (md 3 (f (upd x i true) * g (upd x i true) + 2 * (f (upd x i false) * g (upd x i false))))
    = md 3 (md 3 (f (upd x i true) + 2 * f (upd x i false)) * g (upd x i true)
        + f (upd x i false) * md 3 (g (upd x i true) + 2 * g (upd x i false)))
  rw [md_md (by decide : 0 < 3), md_lin]
  generalize f (upd x i true) = f1
  generalize g (upd x i true) = g1
  generalize f (upd x i false) = f0
  generalize g (upd x i false) = g0
  have : (f1 + 2 * f0) * g1 + f0 * (g1 + 2 * g0) = f1 * g1 + 2 * (f0 * g0) + 3 * (f0 * g1) := by lib_nat
  rw [this, md_add_mul (by decide : 0 < 3)]

theorem zero_mul_deg (k : Nat) (f g : (Nat → Bool) → Nat) (h : ∀ x, md 3 (f x) = 0) : Deg k (fun x => f x * g x) :=
  deg_zero_fun k _ (fun x => by rw [← md_mul_l (by decide : 0 < 3) (f x) (g x), h, Nat.zero_mul]; rfl)

theorem mul_zero_deg (k : Nat) (f g : (Nat → Bool) → Nat) (h : ∀ x, md 3 (g x) = 0) : Deg k (fun x => f x * g x) :=
  deg_zero_fun k _ (fun x => by rw [← md_mul_r (by decide : 0 < 3) (f x) (g x), h, Nat.mul_zero]; rfl)

/-- **Degree of a product.** -/
theorem deg_mul : ∀ (s a b : Nat) (f g : (Nat → Bool) → Nat), a + b = s → Resp f → Resp g → Deg a f → Deg b g →
    Deg s (fun x => f x * g x)
  | 0, a, b, f, g, hs, hf, hg, df, dg => by
    cases a with
    | succ a => rw [Nat.succ_add] at hs; exact Nat.noConfusion hs
    | zero =>
      cases b with
      | succ b => exact Nat.noConfusion hs
      | zero =>
        intro i x
        have p := prod_rule i f g x
        rw [df i x, dg i x, Nat.zero_mul, Nat.mul_zero] at p
        exact (md_D i _ x).symm.trans p
  | s + 1, a, b, f, g, hs, hf, hg, df, dg => fun i => by
    have t1 : Deg s (fun x => D i f x * Rs i true g x) := by
      cases a with
      | zero => exact zero_mul_deg s _ _ (fun x => by rw [df i x]; rfl)
      | succ a =>
        exact deg_mul s a b (D i f) (Rs i true g) (Nat.succ.inj (by rw [← Nat.succ_add]; exact hs))
          (resp_D i f hf) (resp_Rs i true g hg) (df i) (deg_res i true b g hg dg)
    have t2 : Deg s (fun x => Rs i false f x * D i g x) := by
      cases b with
      | zero => exact mul_zero_deg s _ _ (fun x => by rw [dg i x]; rfl)
      | succ b =>
        exact deg_mul s a b (Rs i false f) (D i g) (Nat.succ.inj hs)
          (resp_Rs i false f hf) (resp_D i g hg) (deg_res i false a f hf df) (dg i)
    exact deg_congr s _ _ (fun x => (prod_rule i f g x).symm) (deg_add s _ _ t1 t2)

end LibAccDegMul

#print axioms LibAccDegMul.upd_swap
#print axioms LibAccDegMul.upd_same
#print axioms LibAccDegMul.resp_upd
#print axioms LibAccDegMul.resp_D
#print axioms LibAccDegMul.resp_Rs
#print axioms LibAccDegMul.resp_mul
#print axioms LibAccDegMul.md_D
#print axioms LibAccDegMul.D_res_ne
#print axioms LibAccDegMul.D_res_eq
#print axioms LibAccDegMul.deg_res
#print axioms LibAccDegMul.md_lin
#print axioms LibAccDegMul.prod_rule
#print axioms LibAccDegMul.zero_mul_deg
#print axioms LibAccDegMul.mul_zero_deg
#print axioms LibAccDegMul.deg_mul

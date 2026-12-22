import lib.ModN
/-
  lib/acc/AccDeg3.lean — T46 shared library, P vs NP cell 5' (round 428, exact degree mod 3, part 1). Functions on
  0/1 inputs with values read mod 3. upd x i b sets input i to b; D i f x = f(x with x_i = 1) - f(x with x_i = 0)
  mod 3 (written f1 + 2 f0). Deg k f: every (k+1)-fold derivative vanishes, defined by recursion on k
  (Deg 0 f: all first derivatives are 0; Deg (k+1) f: every D i f has Deg k). Resp f: f respects pointwise equal
  inputs (used instead of funext). Basic facts: D only sees f mod 3 (D_md), D is additive and homogeneous
  (D_add, D_smul), so Deg is closed under sums and multiples (deg_add, deg_smul) and under raising k (deg_mono);
  constants have degree 0 (deg_const).
    D_md, D_add, D_smul, deg_congr, deg_add, deg_smul, deg_mono, deg_const
  Lean 4 core only, proofs by hand, no axioms.
-/
namespace LibAccDeg3
open LibMod

def upd (x : Nat → Bool) (i : Nat) (b : Bool) : Nat → Bool := fun k => cond (Nat.beq k i) b (x k)

/-- the discrete derivative mod 3. -/
def D (i : Nat) (f : (Nat → Bool) → Nat) : (Nat → Bool) → Nat := fun x => md 3 (f (upd x i true) + 2 * f (upd x i false))

/-- degree at most k mod 3. -/
def Deg : Nat → ((Nat → Bool) → Nat) → Prop
  | 0, f => ∀ i x, D i f x = 0
  | k + 1, f => ∀ i, Deg k (D i f)

def Resp (f : (Nat → Bool) → Nat) : Prop := ∀ x y, (∀ k, x k = y k) → f x = f y

theorem D_md (i : Nat) (f g : (Nat → Bool) → Nat) (h : ∀ x, md 3 (f x) = md 3 (g x)) (x : Nat → Bool) :
    D i f x = D i g x := by
  show md 3 (f (upd x i true) + 2 * f (upd x i false)) = md 3 (g (upd x i true) + 2 * g (upd x i false))
  rw [md_add (by decide : 0 < 3), md_mul (by decide : 0 < 3) 2 (f _), h, h, ← md_mul (by decide : 0 < 3),
    ← md_add (by decide : 0 < 3)]

theorem D_add (i : Nat) (f g : (Nat → Bool) → Nat) (x : Nat → Bool) :
    D i (fun y => f y + g y) x = md 3 (D i f x + D i g x) := by
  show md 3 (f (upd x i true) + g (upd x i true) + 2 * (f (upd x i false) + g (upd x i false)))
    = md 3 (md 3 (f (upd x i true) + 2 * f (upd x i false)) + md 3 (g (upd x i true) + 2 * g (upd x i false)))
  rw [← md_add (by decide : 0 < 3)]
  generalize f (upd x i true) = a
  generalize g (upd x i true) = b
  generalize f (upd x i false) = c
  generalize g (upd x i false) = d
  have : a + b + 2 * (c + d) = a + 2 * c + (b + 2 * d) := by lib_nat
  rw [this]

theorem D_smul (i c : Nat) (f : (Nat → Bool) → Nat) (x : Nat → Bool) :
    D i (fun y => c * f y) x = md 3 (c * D i f x) := by
  show md 3 (c * f (upd x i true) + 2 * (c * f (upd x i false)))
    = md 3 (c * md 3 (f (upd x i true) + 2 * f (upd x i false)))
  rw [md_mul_r (by decide : 0 < 3)]
  generalize f (upd x i true) = a
  generalize f (upd x i false) = b
  have : c * a + 2 * (c * b) = c * (a + 2 * b) := by lib_nat
  rw [this]

theorem deg_congr : ∀ (k : Nat) (f g : (Nat → Bool) → Nat), (∀ x, md 3 (f x) = md 3 (g x)) → Deg k f → Deg k g
  | 0, f, g, h, hf => fun i x => (D_md i g f (fun y => (h y).symm) x).trans (hf i x)
  | k + 1, f, g, h, hf => fun i =>
    deg_congr k (D i f) (D i g) (fun x => by rw [D_md i f g h x]) (hf i)

theorem deg_add : ∀ (k : Nat) (f g : (Nat → Bool) → Nat), Deg k f → Deg k g → Deg k (fun y => f y + g y)
  | 0, f, g, hf, hg => fun i x => by rw [D_add, hf i x, hg i x]; rfl
  | k + 1, f, g, hf, hg => fun i =>
    deg_congr k (fun y => D i f y + D i g y) (D i (fun y => f y + g y))
      (fun x => by rw [D_add, md_md (by decide : 0 < 3)]) (deg_add k _ _ (hf i) (hg i))

theorem deg_smul : ∀ (k c : Nat) (f : (Nat → Bool) → Nat), Deg k f → Deg k (fun y => c * f y)
  | 0, c, f, hf => fun i x => by rw [D_smul, hf i x, Nat.mul_zero]; rfl
  | k + 1, c, f, hf => fun i =>
    deg_congr k (fun y => c * D i f y) (D i (fun y => c * f y))
      (fun x => by rw [D_smul, md_md (by decide : 0 < 3)]) (deg_smul k c _ (hf i))

theorem deg_zero_fun : ∀ (k : Nat) (f : (Nat → Bool) → Nat), (∀ x, md 3 (f x) = 0) → Deg k f
  | 0, f, h => fun i x => by
    show md 3 (f (upd x i true) + 2 * f (upd x i false)) = 0
    rw [md_add (by decide : 0 < 3), md_mul (by decide : 0 < 3) 2, h, h]; rfl
  | k + 1, f, h => fun i => deg_zero_fun k (D i f) (fun x => by
    show md 3 (md 3 (f (upd x i true) + 2 * f (upd x i false))) = 0
    rw [md_md (by decide : 0 < 3), md_add (by decide : 0 < 3), md_mul (by decide : 0 < 3) 2, h, h]; rfl)

theorem deg_mono : ∀ (k : Nat) (f : (Nat → Bool) → Nat), Deg k f → Deg (k + 1) f
  | 0, f, hf => fun i => deg_zero_fun 0 (D i f) (fun x => by
    show md 3 (D i f x) = 0
    rw [hf i x]; rfl)
  | k + 1, f, hf => fun i => deg_mono k (D i f) (hf i)

theorem deg_const (c : Nat) : ∀ k, Deg k (fun _ => c)
  | 0 => fun i x => by
    show md 3 (c + 2 * c) = 0
    have : c + 2 * c = 3 * c := by lib_nat
    rw [this, ← Nat.add_zero (3 * c), Nat.add_comm, md_add_mul (by decide : 0 < 3)]; rfl
  | k + 1 => deg_mono k _ (deg_const c k)

end LibAccDeg3

#print axioms LibAccDeg3.D_md
#print axioms LibAccDeg3.D_add
#print axioms LibAccDeg3.D_smul
#print axioms LibAccDeg3.deg_congr
#print axioms LibAccDeg3.deg_add
#print axioms LibAccDeg3.deg_smul
#print axioms LibAccDeg3.deg_zero_fun
#print axioms LibAccDeg3.deg_mono
#print axioms LibAccDeg3.deg_const

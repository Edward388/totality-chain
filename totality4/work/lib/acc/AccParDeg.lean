import lib.acc.AccDegCirc
import lib.acc.AccMod2Affine
/-
  lib/acc/AccParDeg.lean — T46 shared library, P vs NP cell 5' (round 432, exact degree mod 3, part 5: parity).
  gp n x = prod_{j<n} (2 if x_j else 1) ≡ (-1)^{x_0+...+x_{n-1}} mod 3, and md 3 (gp n x) = 1 + par n x where par is
  the parity of the first n bits (gp_par). Differentiating in direction n removes the last factor: D n (gp (n+1)) ≡ gp n
  (D_gp), so the iterated derivative Ditr n (directions n-1, ..., 0) of gp n is ≡ 1 (ditr_gp), while every
  function of degree ≤ m has Ditr (m+1) ≡ 0 (ditr_deg). Hence parity of n bits does not have degree < n mod 3
  (par_not_deg), and a pure MOD_3 circuit of depth d computing it satisfies n ≤ 2^d (mod3_parity).
    gp_upd, D_gp, ditr_md, ditr_gp, ditr_deg, par_le1, par_lt3, gp_par, par_not_deg, mod3_parity
  Lean 4 core only, proofs by hand, no axioms.
-/
namespace LibAccParDeg
open LibMod
open LibAccDeg3 (upd D Deg D_md deg_congr deg_add deg_const)
open LibAccDegGate (deg_up)
open LibAccDegCirc (Lay3 up3 mod3_deg)
open LibAccDegGate (var)

def gp : Nat → (Nat → Bool) → Nat
  | 0, _ => 1
  | n + 1, x => gp n x * cond (x n) 2 1

def par : Nat → (Nat → Bool) → Nat
  | 0, _ => 0
  | n + 1, x => cond (x n) (cond (Nat.beq (par n x) 0) 1 0) (par n x)

/-- iterated derivative in directions n-1, ..., 0. -/
def Ditr : Nat → ((Nat → Bool) → Nat) → (Nat → Bool) → Nat
  | 0, f => f
  | n + 1, f => Ditr n (D n f)

theorem gp_upd (i : Nat) (b : Bool) (x : Nat → Bool) : ∀ m, m ≤ i → gp m (upd x i b) = gp m x
  | 0, _ => rfl
  | m + 1, h => by
    show gp m (upd x i b) * cond (cond (Nat.beq m i) b (x m)) 2 1 = gp m x * cond (x m) 2 1
    rw [gp_upd i b x m (Nat.le_of_succ_le h), LibAccMod2Affine.beq_ne (Nat.ne_of_lt h)]
    rfl

theorem D_gp (n : Nat) (x : Nat → Bool) : D n (gp (n + 1)) x = md 3 (gp n x) := by
  show md 3 (gp n (upd x n true) * cond (cond (Nat.beq n n) true (x n)) 2 1
      + 2 * (gp n (upd x n false) * cond (cond (Nat.beq n n) false (x n)) 2 1)) = md 3 (gp n x)
  rw [beq_self n, gp_upd n true x n (Nat.le_refl n), gp_upd n false x n (Nat.le_refl n)]
  show md 3 (gp n x * 2 + 2 * (gp n x * 1)) = md 3 (gp n x)
  generalize gp n x = G
  have : G * 2 + 2 * (G * 1) = G + 3 * G := by lib_nat
  rw [this, md_add_mul (by decide : 0 < 3)]

theorem ditr_md : ∀ (n : Nat) (f g : (Nat → Bool) → Nat), (∀ x, md 3 (f x) = md 3 (g x)) →
    ∀ x, md 3 (Ditr n f x) = md 3 (Ditr n g x)
  | 0, _, _, h => h
  | n + 1, f, g, h => ditr_md n (D n f) (D n g) (fun x => by rw [D_md n f g h x])

theorem ditr_gp : ∀ n x, md 3 (Ditr n (gp n) x) = 1
  | 0, _ => rfl
  | n + 1, x => by
    show md 3 (Ditr n (D n (gp (n + 1))) x) = 1
    rw [ditr_md n (D n (gp (n + 1))) (gp n) (fun y => by rw [D_gp, md_md (by decide : 0 < 3)]) x]
    exact ditr_gp n x

theorem ditr_deg : ∀ (m : Nat) (f : (Nat → Bool) → Nat), Deg m f → ∀ x, md 3 (Ditr (m + 1) f x) = 0
  | 0, f, hf, x => by
    show md 3 (D 0 f x) = 0
    rw [hf 0 x]; rfl
  | m + 1, f, hf, x => ditr_deg m (D (m + 1) f) (hf (m + 1)) x

theorem par_le1 : ∀ n x, par n x ≤ 1
  | 0, _ => Nat.zero_le 1
  | n + 1, x => by
    show cond (x n) (cond (Nat.beq (par n x) 0) 1 0) (par n x) ≤ 1
    cases x n with
    | true =>
      cases Nat.beq (par n x) 0 with
      | true => exact Nat.le_refl 1
      | false => exact Nat.zero_le 1
    | false => exact par_le1 n x

theorem par_lt3 (n : Nat) (x : Nat → Bool) : 1 + par n x < 3 :=
  Nat.lt_of_le_of_lt (Nat.add_le_add_left (par_le1 n x) 1) (by decide)

theorem gp_par : ∀ n x, md 3 (gp n x) = 1 + par n x
  | 0, _ => rfl
  | n + 1, x => by
    show md 3 (gp n x * cond (x n) 2 1) = 1 + cond (x n) (cond (Nat.beq (par n x) 0) 1 0) (par n x)
    have ih := gp_par n x
    have hl := par_le1 n x
    cases x n with
    | false =>
      show md 3 (gp n x * 1) = 1 + par n x
      rw [Nat.mul_one]; exact ih
    | true =>
      show md 3 (gp n x * 2) = 1 + cond (Nat.beq (par n x) 0) 1 0
      rw [← md_mul_l (by decide : 0 < 3), ih]
      match hk : par n x, hl with
      | 0, _ => rfl
      | 1, _ => rfl
      | j + 2, h => exact absurd (Nat.le_of_succ_le_succ h) (Nat.not_succ_le_zero j)

/-- **Parity of n bits does not have degree < n mod 3.** -/
theorem par_not_deg (m : Nat) (h : Deg m (par (m + 1))) : False := by
  have dg : Deg m (gp (m + 1)) :=
    deg_congr m (fun x => 1 + par (m + 1) x) (gp (m + 1))
      (fun x => by rw [gp_par, md_of_lt (by decide : 0 < 3) (par_lt3 (m + 1) x)])
      (deg_add m _ _ (deg_const 1 m) h)
  have z := ditr_deg m (gp (m + 1)) dg (fun _ => false)
  rw [ditr_gp] at z
  exact Nat.noConfusion z

/-- **A pure MOD_3 circuit of depth d computing parity of n bits has n ≤ 2^d.** -/
theorem mod3_parity (L : List Lay3) (i n : Nat) (hc : ∀ x, md 3 (up3 L var i x) = par n x) : n ≤ 2 ^ L.length := by
  match Nat.lt_or_ge (2 ^ L.length) n with
  | .inr g => exact g
  | .inl l =>
    match Nat.le.dest l with
    | ⟨e, he⟩ =>
      have hd := deg_up _ _ (mod3_deg L i) e
      have hp : Deg (2 ^ L.length + e) (par n) :=
        deg_congr _ (up3 L var i) (par n) (fun x => by
          rw [hc x, md_of_lt (by decide : 0 < 3) (Nat.lt_of_le_of_lt (par_le1 n x) (by decide : 1 < 3))]) hd
      rw [← he, Nat.succ_add] at hp
      exact (par_not_deg _ hp).elim

end LibAccParDeg

#print axioms LibAccParDeg.gp_upd
#print axioms LibAccParDeg.D_gp
#print axioms LibAccParDeg.ditr_md
#print axioms LibAccParDeg.ditr_gp
#print axioms LibAccParDeg.ditr_deg
#print axioms LibAccParDeg.par_le1
#print axioms LibAccParDeg.par_lt3
#print axioms LibAccParDeg.gp_par
#print axioms LibAccParDeg.par_not_deg
#print axioms LibAccParDeg.mod3_parity

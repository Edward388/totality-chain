/-
  lib/acc/AccM3Joint.lean — T46 shared library, P vs NP cell 5' (round 943, joint kill rule of round 939, MOD_3 case).
  **The product functional kills every function of several MOD_3 gates at once.** LfV is the F4-valued version of
  AccM3Lf.Lf (Lf_V). Twisting by a character of one gate shifts J (twist): Lf of w^(c s) * phi is a constant times
  Lf with J_i + 2 c a_i. Expanding the indicator of the last gate's residue in characters (ind3) and inducting on
  the number of gates gives joint_zero: if KillAll holds (for every j in Z_3^r some i has J_i = sum_g j_g a_(g,i)
  mod 3, unrolled gate by gate), then Lf J n of y -> F (residues of the r gates) is 0 for every F. Lean 4 core only,
  proofs by hand, no axioms.
-/
import lib.acc.AccM3Lf
namespace LibAccM3Joint
set_option autoImplicit false
open LibAccF4
open LibAccM3Lf (Lf Lf_congr sw_upd pw_add3)
open LibMod (md)
open LibAccMod2Affine (sw)
open LibAccSubXor (upd)

/-- F4-valued product functional. -/
def LfV (J : Nat → Nat) : Nat → ((Nat → Bool) → F4) → F4
  | 0, φ => φ (fun _ => false)
  | m + 1, φ => add (mul (pw (J m)) (LfV J m (fun y => φ (upd y m false)))) (LfV J m (fun y => φ (upd y m true)))

theorem LfV_congr (J : Nat → Nat) : ∀ (m : Nat) (φ ψ : (Nat → Bool) → F4), (∀ y, φ y = ψ y) → LfV J m φ = LfV J m ψ
  | 0, φ, ψ, h => h _
  | m + 1, φ, ψ, h => by
    show add (mul (pw (J m)) (LfV J m (fun y => φ (upd y m false)))) (LfV J m (fun y => φ (upd y m true)))
      = add (mul (pw (J m)) (LfV J m (fun y => ψ (upd y m false)))) (LfV J m (fun y => ψ (upd y m true)))
    rw [LfV_congr J m (fun y => φ (upd y m false)) (fun y => ψ (upd y m false)) (fun y => h _),
      LfV_congr J m (fun y => φ (upd y m true)) (fun y => ψ (upd y m true)) (fun y => h _)]

theorem LfV_congrJ (J J' : Nat → Nat) (hJ : ∀ i, pw (J i) = pw (J' i)) :
    ∀ (m : Nat) (φ : (Nat → Bool) → F4), LfV J m φ = LfV J' m φ
  | 0, _ => rfl
  | m + 1, φ => by
    show add (mul (pw (J m)) (LfV J m (fun y => φ (upd y m false)))) (LfV J m (fun y => φ (upd y m true)))
      = add (mul (pw (J' m)) (LfV J' m (fun y => φ (upd y m false)))) (LfV J' m (fun y => φ (upd y m true)))
    rw [hJ m, LfV_congrJ J J' hJ m, LfV_congrJ J J' hJ m]

theorem Lf_V (J : Nat → Nat) : ∀ (m : Nat) (f : (Nat → Bool) → Bool), Lf J m f = LfV J m (fun y => bf (f y))
  | 0, _ => rfl
  | m + 1, f => by
    show add (mul (pw (J m)) (Lf J m (fun y => f (upd y m false)))) (Lf J m (fun y => f (upd y m true))) = _
    rw [Lf_V J m, Lf_V J m]; rfl

theorem alg2 (c a b a' b' : F4) :
    add (mul c (add a b)) (add a' b') = add (add (mul c a) a') (add (mul c b) b') := by
  cases c <;> cases a <;> cases b <;> cases a' <;> cases b' <;> rfl

theorem LfV_add (J : Nat → Nat) : ∀ (m : Nat) (φ ψ : (Nat → Bool) → F4),
    LfV J m (fun y => add (φ y) (ψ y)) = add (LfV J m φ) (LfV J m ψ)
  | 0, _, _ => rfl
  | m + 1, φ, ψ => by
    show add (mul (pw (J m)) (LfV J m (fun y => add (φ (upd y m false)) (ψ (upd y m false)))))
      (LfV J m (fun y => add (φ (upd y m true)) (ψ (upd y m true)))) = _
    rw [LfV_add J m, LfV_add J m]
    exact alg2 _ _ _ _ _

theorem alg3 (p c x y : F4) : add (mul p (mul c x)) (mul c y) = mul c (add (mul p x) y) := by
  cases p <;> cases c <;> cases x <;> cases y <;> rfl

theorem LfV_smul (J : Nat → Nat) (c : F4) : ∀ (m : Nat) (φ : (Nat → Bool) → F4),
    LfV J m (fun y => mul c (φ y)) = mul c (LfV J m φ)
  | 0, _ => rfl
  | m + 1, φ => by
    show add (mul (pw (J m)) (LfV J m (fun y => mul c (φ (upd y m false)))))
      (LfV J m (fun y => mul c (φ (upd y m true)))) = _
    rw [LfV_smul J c m, LfV_smul J c m]
    exact alg3 _ _ _ _

theorem mul_w (x : F4) : mul x .w = mul .w x := by cases x <;> rfl

theorem pw_succ : ∀ a, pw (a + 1) = mul (pw a) .w
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | a + 3 => pw_succ a

theorem mul_assoc' (x y u : F4) : mul (mul x y) u = mul x (mul y u) := by
  cases x <;> cases y <;> cases u <;> rfl

theorem pw_add (a : Nat) : ∀ b, pw (a + b) = mul (pw a) (pw b)
  | 0 => by
    show pw a = mul (pw a) .o
    cases pw a <;> rfl
  | b + 1 => by
    show pw (a + b + 1) = mul (pw a) (pw (b + 1))
    rw [pw_succ, pw_succ b, pw_add a b, mul_assoc']

theorem pw_md (t : Nat) : pw (md 3 t) = pw t := by
  have e := LibMod.spec 3 t
  have q : pw (md 3 t + 3 * LibMod.dv 3 t) = pw (md 3 t) := pw_add3 _ _
  rw [Nat.add_comm] at q
  rw [← q, ← e]


theorem alg5 (P pca pJ' X0 X1 : F4) :
    add (mul (mul pca pJ') (mul P X0)) (mul P (mul pca X1)) = mul (mul P pca) (add (mul pJ' X0) X1) := by
  cases P <;> cases pca <;> cases pJ' <;> cases X0 <;> cases X1 <;> rfl

/-- **Twisting by a gate character shifts J.** -/
theorem twist (J : Nat → Nat) (a : Nat → Nat) (c : Nat) : ∀ (m : Nat) (φ : (Nat → Bool) → F4),
    LfV J m (fun y => mul (pw (c * sw a y m)) (φ y))
      = mul (pw (c * sw a (fun _ => true) m)) (LfV (fun i => J i + 2 * c * a i) m φ)
  | 0, φ => by
    show mul (pw (c * 0)) (φ (fun _ => false)) = mul (pw (c * 0)) (φ (fun _ => false))
    rfl
  | m + 1, φ => by
    show add (mul (pw (J m)) (LfV J m (fun y => mul (pw (c * sw a (upd y m false) (m + 1))) (φ (upd y m false)))))
      (LfV J m (fun y => mul (pw (c * sw a (upd y m true) (m + 1))) (φ (upd y m true))))
      = mul (pw (c * (sw a (fun _ => true) m + a m)))
        (add (mul (pw (J m + 2 * c * a m)) (LfV (fun i => J i + 2 * c * a i) m (fun y => φ (upd y m false))))
          (LfV (fun i => J i + 2 * c * a i) m (fun y => φ (upd y m true))))
    have e0 : ∀ y, mul (pw (c * sw a (upd y m false) (m + 1))) (φ (upd y m false))
        = mul (pw (c * sw a y m)) ((fun y => φ (upd y m false)) y) := fun y => by rw [sw_upd]; rfl
    have e1 : ∀ y, mul (pw (c * sw a (upd y m true) (m + 1))) (φ (upd y m true))
        = mul (pw (c * sw a y m)) ((fun y => mul (pw (c * a m)) (φ (upd y m true))) y) := fun y => by
      rw [sw_upd]
      show mul (pw (c * (sw a y m + a m))) _ = _
      rw [Nat.mul_add, pw_add, mul_assoc']
    rw [LfV_congr J m _ _ e0, LfV_congr J m _ _ e1, twist J a c m (fun y => φ (upd y m false)),
      twist J a c m (fun y => mul (pw (c * a m)) (φ (upd y m true))),
      LfV_smul (fun i => J i + 2 * c * a i) (pw (c * a m)) m (fun y => φ (upd y m true))]
    have k1 : pw (c * (sw a (fun _ => true) m + a m)) = mul (pw (c * sw a (fun _ => true) m)) (pw (c * a m)) := by
      rw [Nat.mul_add, pw_add]
    have k2 : pw (J m) = mul (pw (c * a m)) (pw (J m + 2 * c * a m)) := by
      rw [← pw_add]
      have e : c * a m + (J m + 2 * c * a m) = J m + 3 * (c * a m) := by lib_nat
      rw [e, pw_add3]
    rw [k1, k2]
    exact alg5 _ _ _ _ _

/-- residues of the first r gates, gate r - 1 first. -/
def svL (a : Nat → Nat → Nat) (y : Nat → Bool) (n : Nat) : Nat → List Nat
  | 0 => []
  | r + 1 => md 3 (sw (a r) y n) :: svL a y n r

/-- J kills: for every j in Z_3^r some i < n has J_i = sum_g j_g a_(g,i) mod 3 (unrolled). -/
def KillAll (a : Nat → Nat → Nat) (n : Nat) : Nat → (Nat → Nat) → Prop
  | 0, J => ∃ i, i < n ∧ pw (J i) = .o
  | r + 1, J => ∀ c, c < 3 → KillAll a n r (fun i => J i + 2 * c * a r i)

theorem const_zero (J : Nat → Nat) (κ : F4) : ∀ n, (∃ i, i < n ∧ pw (J i) = .o) → LfV J n (fun _ => κ) = .z
  | 0, ⟨i, hi, _⟩ => absurd hi (Nat.not_lt_zero i)
  | m + 1, ⟨i, hi, hk⟩ => by
    show add (mul (pw (J m)) (LfV J m (fun _ => κ))) (LfV J m (fun _ => κ)) = .z
    match Nat.lt_or_ge i m with
    | .inl hlt =>
      rw [const_zero J κ m ⟨i, hlt, hk⟩]
      cases pw (J m) <;> rfl
    | .inr hge =>
      have e : i = m := Nat.le_antisymm (Nat.le_of_lt_succ hi) hge
      rw [e] at hk
      rw [hk]
      generalize LfV J m (fun _ => κ) = X
      cases X <;> rfl

theorem ind3 (t v : Nat) (ht : t < 3) (hv : v < 3) :
    bf (Nat.beq t v) = add (add .o (pw (t + 2 * v))) (pw (2 * t + v)) := by
  match t, v, ht, hv with
  | 0, 0, _, _ => rfl
  | 0, 1, _, _ => rfl
  | 0, 2, _, _ => rfl
  | 1, 0, _, _ => rfl
  | 1, 1, _, _ => rfl
  | 1, 2, _, _ => rfl
  | 2, 0, _, _ => rfl
  | 2, 1, _, _ => rfl
  | 2, 2, _, _ => rfl
  | t + 3, _, h, _ => exact absurd h (Nat.not_lt_of_ge (Nat.le_add_left 3 t))
  | _, v + 3, _, h => exact absurd h (Nat.not_lt_of_ge (Nat.le_add_left 3 v))

theorem split3 (F : List Nat → Bool) (L : List Nat) (t : Nat) (ht : t < 3) :
    bf (F (t :: L)) = add (add (mul (bf (Nat.beq t 0)) (bf (F (0 :: L)))) (mul (bf (Nat.beq t 1)) (bf (F (1 :: L)))))
      (mul (bf (Nat.beq t 2)) (bf (F (2 :: L)))) := by
  match t, ht with
  | 0, _ => cases F (0 :: L) <;> rfl
  | 1, _ => cases F (1 :: L) <;> rfl
  | 2, _ => cases F (2 :: L) <;> rfl
  | t + 3, h => exact absurd h (Nat.not_lt_of_ge (Nat.le_add_left 3 t))

theorem alg6 (G p1 p2 : F4) : mul (add (add .o p1) p2) G = add (add G (mul p1 G)) (mul p2 G) := by
  cases G <;> cases p1 <;> cases p2 <;> rfl

/-- One residue class of the last gate. -/
theorem piece (J : Nat → Nat) (a : Nat → Nat → Nat) (n r v : Nat) (hv : v < 3) (G : (Nat → Bool) → F4)
    (h0 : LfV J n G = .z) (h1 : LfV (fun i => J i + 2 * 1 * a r i) n G = .z)
    (h2 : LfV (fun i => J i + 2 * 2 * a r i) n G = .z) :
    LfV J n (fun y => mul (bf (Nat.beq (md 3 (sw (a r) y n)) v)) (G y)) = .z := by
  have e : ∀ y, mul (bf (Nat.beq (md 3 (sw (a r) y n)) v)) (G y)
      = add (add (G y) (mul (pw (2 * v)) (mul (pw (1 * sw (a r) y n)) (G y))))
          (mul (pw v) (mul (pw (2 * sw (a r) y n)) (G y))) := fun y => by
    rw [ind3 _ v (LibMod.md_lt (by decide) _) hv, alg6]
    have q1 : pw (md 3 (sw (a r) y n) + 2 * v) = mul (pw (2 * v)) (pw (1 * sw (a r) y n)) := by
      rw [pw_add, pw_md, Nat.one_mul]
      generalize pw (sw (a r) y n) = A
      generalize pw (2 * v) = B
      cases A <;> cases B <;> rfl
    have q2 : pw (2 * md 3 (sw (a r) y n) + v) = mul (pw v) (pw (2 * sw (a r) y n)) := by
      rw [pw_add, Nat.two_mul, pw_add, pw_md, ← pw_add, ← Nat.two_mul]
      generalize pw (2 * sw (a r) y n) = A
      generalize pw v = B
      cases A <;> cases B <;> rfl
    rw [q1, q2, mul_assoc', mul_assoc']
  rw [LfV_congr J n _ _ e, LfV_add, LfV_add, LfV_smul, LfV_smul, twist J (a r) 1 n G, twist J (a r) 2 n G, h0, h1, h2]
  generalize pw (2 * v) = A
  generalize pw v = B
  generalize pw (1 * sw (a r) (fun _ => true) n) = C
  generalize pw (2 * sw (a r) (fun _ => true) n) = D
  cases A <;> cases B <;> cases C <;> cases D <;> rfl

/-- **Joint kill: every function of the residues of r MOD_3 gates is killed.** -/
theorem joint_zero (a : Nat → Nat → Nat) (n : Nat) : ∀ (r : Nat) (J : Nat → Nat) (F : List Nat → Bool),
    KillAll a n r J → LfV J n (fun y => bf (F (svL a y n r))) = .z
  | 0, J, F, hK => const_zero J (bf (F [])) n hK
  | r + 1, J, F, hK => by
    have e : ∀ y, bf (F (svL a y n (r + 1)))
        = add (add (mul (bf (Nat.beq (md 3 (sw (a r) y n)) 0)) (bf (F (0 :: svL a y n r))))
            (mul (bf (Nat.beq (md 3 (sw (a r) y n)) 1)) (bf (F (1 :: svL a y n r)))))
          (mul (bf (Nat.beq (md 3 (sw (a r) y n)) 2)) (bf (F (2 :: svL a y n r)))) := fun y =>
      split3 F (svL a y n r) _ (LibMod.md_lt (by decide) _)
    rw [LfV_congr J n _ _ e, LfV_add, LfV_add]
    have pc : ∀ v, v < 3 → LfV J n (fun y => mul (bf (Nat.beq (md 3 (sw (a r) y n)) v)) (bf (F (v :: svL a y n r)))) = .z :=
      fun v hv => piece J a n r v hv (fun y => bf (F (v :: svL a y n r)))
        (by
          rw [LfV_congrJ J (fun i => J i + 2 * 0 * a r i) (fun i => by
            show pw (J i) = pw (J i + 2 * 0 * a r i)
            rw [Nat.mul_zero, Nat.zero_mul]; rfl)]
          exact joint_zero a n r _ (fun L => F (v :: L)) (hK 0 (by decide)))
        (joint_zero a n r _ (fun L => F (v :: L)) (hK 1 (by decide)))
        (joint_zero a n r _ (fun L => F (v :: L)) (hK 2 (by decide)))
    rw [pc 0 (by decide), pc 1 (by decide), pc 2 (by decide)]
    rfl

/-- **Boolean form.** -/
theorem joint_zeroB (a : Nat → Nat → Nat) (n r : Nat) (J : Nat → Nat) (F : List Nat → Bool) (hK : KillAll a n r J) :
    Lf J n (fun y => F (svL a y n r)) = .z := by
  rw [Lf_V]; exact joint_zero a n r J F hK

end LibAccM3Joint

#print axioms LibAccM3Joint.LfV_congr
#print axioms LibAccM3Joint.LfV_congrJ
#print axioms LibAccM3Joint.Lf_V
#print axioms LibAccM3Joint.alg2
#print axioms LibAccM3Joint.LfV_add
#print axioms LibAccM3Joint.alg3
#print axioms LibAccM3Joint.LfV_smul
#print axioms LibAccM3Joint.mul_w
#print axioms LibAccM3Joint.pw_succ
#print axioms LibAccM3Joint.mul_assoc'
#print axioms LibAccM3Joint.pw_add
#print axioms LibAccM3Joint.pw_md
#print axioms LibAccM3Joint.alg5
#print axioms LibAccM3Joint.twist
#print axioms LibAccM3Joint.const_zero
#print axioms LibAccM3Joint.ind3
#print axioms LibAccM3Joint.split3
#print axioms LibAccM3Joint.alg6
#print axioms LibAccM3Joint.piece
#print axioms LibAccM3Joint.joint_zero
#print axioms LibAccM3Joint.joint_zeroB

/-
  lib/acc/AccM3Lf.lean — T46 shared library, P vs NP cell 5' (round 923, MOD_2 o MOD_3 AND bound, part 2). **A product
  functional that kills MOD_3 gates.** For J : Nat -> Nat (values < 3), Lf J m f = sum over y in {0,1}^m of bf (f y)
  times prod_i w_(J i)(y_i), with w_j(0) = w^j and w_j(1) = 1 (recursion on the top coordinate). Lf is additive under
  XOR (Lf_xor), Lf of the constant false is 0, Lf of the constant true is 0 when J 0 = 0 (Lf_true), Lf of the AND
  of the first m inputs is 1 (Lf_and). gate_zero: for a gate y -> h (md 3 (sum_i a_i y_i)), if for every j < 3 some
  i < m has w^(J i) = w^(2 j a_i), then Lf of the gate is 0 (the Fourier coefficients of the gate's vector are
  multiplied by w^(J i) + w^(2 j a_i) at each step, AccF4.four_step; then AccF4.four_inj). Lean 4 core only, proofs
  by hand, no axioms.
-/
import lib.acc.AccF4
import lib.acc.AccW3Pair
import lib.acc.AccBlockRule
namespace LibAccM3Lf
set_option autoImplicit false
open LibAccF4
open LibMod (md)
open LibAccMod2Affine (sw sw_congr)
open LibAccSubXor (upd)
open LibAccW3Pair (upd_at upd_off)
open LibAccBlockRule (anyN)

/-- The product functional. -/
def Lf (J : Nat → Nat) : Nat → ((Nat → Bool) → Bool) → F4
  | 0, f => bf (f (fun _ => false))
  | m + 1, f => add (mul (pw (J m)) (Lf J m (fun y => f (upd y m false)))) (Lf J m (fun y => f (upd y m true)))

theorem Lf_congr (J : Nat → Nat) : ∀ (m : Nat) (f g : (Nat → Bool) → Bool), (∀ y, f y = g y) → Lf J m f = Lf J m g
  | 0, f, g, h => by
    show bf (f (fun _ => false)) = bf (g (fun _ => false))
    rw [h]
  | m + 1, f, g, h => by
    show add (mul (pw (J m)) (Lf J m (fun y => f (upd y m false)))) (Lf J m (fun y => f (upd y m true)))
      = add (mul (pw (J m)) (Lf J m (fun y => g (upd y m false)))) (Lf J m (fun y => g (upd y m true)))
    rw [Lf_congr J m (fun y => f (upd y m false)) (fun y => g (upd y m false)) (fun y => h _),
      Lf_congr J m (fun y => f (upd y m true)) (fun y => g (upd y m true)) (fun y => h _)]

theorem alg (c a b a' b' : F4) :
    add (mul c (add a b)) (add a' b') = add (add (mul c a) a') (add (mul c b) b') := by
  cases c <;> cases a <;> cases b <;> cases a' <;> cases b' <;> rfl

/-- Lf is additive under XOR. -/
theorem Lf_xor (J : Nat → Nat) : ∀ (m : Nat) (f g : (Nat → Bool) → Bool),
    Lf J m (fun y => xor (f y) (g y)) = add (Lf J m f) (Lf J m g)
  | 0, f, g => bf_xor _ _
  | m + 1, f, g => by
    show add (mul (pw (J m)) (Lf J m (fun y => xor (f (upd y m false)) (g (upd y m false)))))
        (Lf J m (fun y => xor (f (upd y m true)) (g (upd y m true))))
      = add (add (mul (pw (J m)) (Lf J m (fun y => f (upd y m false)))) (Lf J m (fun y => f (upd y m true))))
        (add (mul (pw (J m)) (Lf J m (fun y => g (upd y m false)))) (Lf J m (fun y => g (upd y m true))))
    rw [Lf_xor J m, Lf_xor J m, alg]

theorem Lf_false (J : Nat → Nat) : ∀ m, Lf J m (fun _ => false) = .z
  | 0 => rfl
  | m + 1 => by
    show add (mul (pw (J m)) (Lf J m (fun _ => false))) (Lf J m (fun _ => false)) = .z
    rw [Lf_false J m, mul_z]; rfl

/-- The constant true is killed once J 0 = 0. -/
theorem Lf_true (J : Nat → Nat) (hJ : J 0 = 0) : ∀ m, Lf J (m + 1) (fun _ => true) = .z
  | 0 => by
    show add (mul (pw (J 0)) (bf true)) (bf true) = .z
    rw [hJ]; rfl
  | m + 1 => by
    show add (mul (pw (J (m + 1))) (Lf J (m + 1) (fun _ => true))) (Lf J (m + 1) (fun _ => true)) = .z
    rw [Lf_true J hJ m, mul_z]; rfl

/-- AND of the first k inputs. -/
def andB : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | k + 1, y => andB k y && y k

theorem andB_upd (y : Nat → Bool) (m : Nat) (b : Bool) : ∀ k, k ≤ m → andB k (upd y m b) = andB k y
  | 0, _ => rfl
  | k + 1, h => by
    show (andB k (upd y m b) && upd y m b k) = (andB k y && y k)
    rw [andB_upd y m b k (Nat.le_of_succ_le h),
      upd_off y m k b (fun e => absurd h (by rw [e]; exact Nat.not_succ_le_self m))]

theorem Lf_and (J : Nat → Nat) : ∀ m, Lf J m (andB m) = .o
  | 0 => rfl
  | m + 1 => by
    have e0 : ∀ y, andB (m + 1) (upd y m false) = false := fun y => by
      show (andB m (upd y m false) && upd y m false m) = false
      rw [upd_at]; cases andB m (upd y m false) <;> rfl
    have e1 : ∀ y, andB (m + 1) (upd y m true) = andB m y := fun y => by
      show (andB m (upd y m true) && upd y m true m) = andB m y
      rw [andB_upd y m true m (Nat.le_refl m), upd_at]; cases andB m y <;> rfl
    show add (mul (pw (J m)) (Lf J m (fun y => andB (m + 1) (upd y m false))))
      (Lf J m (fun y => andB (m + 1) (upd y m true))) = .o
    rw [Lf_congr J m _ (fun _ => false) e0, Lf_congr J m _ (andB m) e1, Lf_false, Lf_and J m, mul_z]
    rfl

/-- The gate, shifted by s. -/
def gateF (h : Nat → Bool) (a : Nat → Nat) (m s : Nat) : (Nat → Bool) → Bool := fun y => h (md 3 (s + sw a y m))

def G (J : Nat → Nat) (h : Nat → Bool) (a : Nat → Nat) (m s : Nat) : F4 := Lf J m (gateF h a m s)

def Gv (J : Nat → Nat) (h : Nat → Bool) (a : Nat → Nat) (m : Nat) : V3 := ⟨G J h a m 0, G J h a m 1, G J h a m 2⟩

theorem three_pos : 0 < 3 := Nat.succ_pos 2

theorem G_mod (J : Nat → Nat) (h : Nat → Bool) (a : Nat → Nat) (m s : Nat) : G J h a m (s + 3) = G J h a m s :=
  Lf_congr J m _ _ (fun y => by
    show h (md 3 (s + 3 + sw a y m)) = h (md 3 (s + sw a y m))
    rw [Nat.add_right_comm s 3 (sw a y m)]
    exact congrArg h (LibMod.md_add_mul three_pos (s + sw a y m) 1))

theorem get_G (J : Nat → Nat) (h : Nat → Bool) (a : Nat → Nat) (m : Nat) : ∀ k, (Gv J h a m).get k = G J h a m k
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | k + 3 => by
    show (Gv J h a m).get k = G J h a m (k + 3)
    rw [get_G J h a m k, G_mod]

theorem sw_upd (a : Nat → Nat) (y : Nat → Bool) (m : Nat) (b : Bool) :
    sw a (upd y m b) (m + 1) = sw a y m + cond b (a m) 0 := by
  show sw a (upd y m b) m + cond (upd y m b m) (a m) 0 = sw a y m + cond b (a m) 0
  rw [upd_at, sw_congr a (upd y m b) y m (fun k hk => upd_off y m k b (fun e => by
    rw [e] at hk; exact Nat.lt_irrefl m hk))]

theorem G_succ (J : Nat → Nat) (h : Nat → Bool) (a : Nat → Nat) (m s : Nat) :
    G J h a (m + 1) s = add (mul (pw (J m)) (G J h a m s)) (G J h a m (s + a m)) := by
  show add (mul (pw (J m)) (Lf J m (fun y => gateF h a (m + 1) s (upd y m false))))
    (Lf J m (fun y => gateF h a (m + 1) s (upd y m true))) = _
  rw [Lf_congr J m (fun y => gateF h a (m + 1) s (upd y m false)) (gateF h a m s) (fun y => by
      show h (md 3 (s + sw a (upd y m false) (m + 1))) = h (md 3 (s + sw a y m))
      rw [sw_upd]; rfl),
    Lf_congr J m (fun y => gateF h a (m + 1) s (upd y m true)) (gateF h a m (s + a m)) (fun y => by
      show h (md 3 (s + sw a (upd y m true) (m + 1))) = h (md 3 (s + a m + sw a y m))
      rw [sw_upd, Nat.add_right_comm s (a m) (sw a y m)]
      exact congrArg (fun t => h (md 3 t)) (Nat.add_assoc s (sw a y m) (a m)).symm)]
  rfl

theorem pw_add3 (x : Nat) : ∀ k, pw (x + 3 * k) = pw x
  | 0 => rfl
  | k + 1 => by
    show pw (x + 3 * k + 3) = pw x
    exact pw_add3 x k

theorem four_step_all (J j : Nat) (hJ : J < 3) (hj : j < 3) : ∀ (a : Nat) (u : V3),
    four (stepV (pw J) a u) j = mul (add (pw J) (pw (2 * j * a))) (four u j)
  | 0, u => four_step J 0 j hJ (by decide) hj u
  | 1, u => four_step J 1 j hJ (by decide) hj u
  | 2, u => four_step J 2 j hJ (by decide) hj u
  | a + 3, u => by
    have e : 2 * j * (a + 3) = 2 * j * a + 3 * (2 * j) := by lib_nat
    rw [e, pw_add3]
    exact four_step_all J j hJ hj a u

theorem Gv_succ (J : Nat → Nat) (h : Nat → Bool) (a : Nat → Nat) (m : Nat) :
    Gv J h a (m + 1) = stepV (pw (J m)) (a m) (Gv J h a m) := by
  show (⟨G J h a (m + 1) 0, G J h a (m + 1) 1, G J h a (m + 1) 2⟩ : V3)
    = ⟨add (mul (pw (J m)) ((Gv J h a m).get 0)) ((Gv J h a m).get (a m)),
      add (mul (pw (J m)) ((Gv J h a m).get 1)) ((Gv J h a m).get (1 + a m)),
      add (mul (pw (J m)) ((Gv J h a m).get 2)) ((Gv J h a m).get (2 + a m))⟩
  rw [G_succ, G_succ, G_succ, get_G, get_G, get_G, get_G, get_G, get_G, Nat.zero_add]

theorem four_kill (J : Nat → Nat) (h : Nat → Bool) (a : Nat → Nat) (j : Nat) (hj : j < 3) : ∀ m,
    (∀ i, i < m → J i < 3) → (∃ i, i < m ∧ pw (J i) = pw (2 * j * a i)) → four (Gv J h a m) j = .z
  | 0, _, ⟨i, hi, _⟩ => absurd hi (Nat.not_lt_zero i)
  | m + 1, hJ, ⟨i, hi, e⟩ => by
    rw [Gv_succ, four_step_all (J m) j (hJ m (Nat.lt_succ_self m)) hj]
    match Nat.lt_or_ge i m with
    | Or.inl l =>
      rw [four_kill J h a j hj m (fun k hk => hJ k (Nat.lt_succ_of_lt hk)) ⟨i, l, e⟩, mul_z]
    | Or.inr g =>
      have ei : i = m := Nat.le_antisymm (Nat.le_of_lt_succ hi) g
      rw [ei] at e
      rw [e, add_self]; rfl

/-- **gate_zero.** -/
theorem gate_zero (J : Nat → Nat) (h : Nat → Bool) (a : Nat → Nat) (m : Nat) (hJ : ∀ i, i < m → J i < 3)
    (hk : ∀ j, j < 3 → ∃ i, i < m ∧ pw (J i) = pw (2 * j * a i)) :
    Lf J m (fun y => h (md 3 (sw a y m))) = .z := by
  have z := four_inj (Gv J h a m) (four_kill J h a 0 (by decide) m hJ (hk 0 (by decide)))
    (four_kill J h a 1 (by decide) m hJ (hk 1 (by decide))) (four_kill J h a 2 (by decide) m hJ (hk 2 (by decide)))
  have e : Lf J m (fun y => h (md 3 (sw a y m))) = G J h a m 0 :=
    Lf_congr J m _ _ (fun y => by show h (md 3 (sw a y m)) = h (md 3 (0 + sw a y m)); rw [Nat.zero_add])
  rw [e]
  exact z.1

/-- The kill test as a Boolean. -/
def killB (J : Nat → Nat) (a : Nat → Nat) (m j : Nat) : Bool := anyN (fun i => beqF (pw (J i)) (pw (2 * j * a i))) m

theorem any_true (g : Nat → Bool) : ∀ n, anyN g n = true → ∃ k, k < n ∧ g k = true
  | 0, h => absurd h (fun e => Bool.noConfusion e)
  | n + 1, h => by
    have h' : (anyN g n || g n) = true := h
    cases e : g n
    · rw [e] at h'
      have h'' : anyN g n = true := by
        cases e2 : anyN g n
        · rw [e2] at h'; exact absurd h' (fun x => Bool.noConfusion x)
        · rfl
      obtain ⟨k, hk, gk⟩ := any_true g n h''
      exact ⟨k, Nat.lt_succ_of_lt hk, gk⟩
    · exact ⟨n, Nat.lt_succ_self n, e⟩

theorem gate_zeroB (J : Nat → Nat) (h : Nat → Bool) (a : Nat → Nat) (m : Nat) (hJ : ∀ i, i < m → J i < 3)
    (h0 : killB J a m 0 = true) (h1 : killB J a m 1 = true) (h2 : killB J a m 2 = true) :
    Lf J m (fun y => h (md 3 (sw a y m))) = .z := by
  have cv : ∀ j, killB J a m j = true → ∃ i, i < m ∧ pw (J i) = pw (2 * j * a i) := fun j hb => by
    obtain ⟨i, hi, e⟩ := any_true _ m hb
    exact ⟨i, hi, beqF_eq _ _ e⟩
  refine gate_zero J h a m hJ (fun j hj => ?_)
  match j, hj with
  | 0, _ => exact cv 0 h0
  | 1, _ => exact cv 1 h1
  | 2, _ => exact cv 2 h2
  | j + 3, hj => exact absurd hj (Nat.not_lt_of_ge (Nat.le_add_left 3 j))

end LibAccM3Lf

#print axioms LibAccM3Lf.Lf
#print axioms LibAccM3Lf.Lf_congr
#print axioms LibAccM3Lf.alg
#print axioms LibAccM3Lf.Lf_xor
#print axioms LibAccM3Lf.Lf_false
#print axioms LibAccM3Lf.Lf_true
#print axioms LibAccM3Lf.andB
#print axioms LibAccM3Lf.andB_upd
#print axioms LibAccM3Lf.Lf_and
#print axioms LibAccM3Lf.gateF
#print axioms LibAccM3Lf.G
#print axioms LibAccM3Lf.Gv
#print axioms LibAccM3Lf.three_pos
#print axioms LibAccM3Lf.G_mod
#print axioms LibAccM3Lf.get_G
#print axioms LibAccM3Lf.sw_upd
#print axioms LibAccM3Lf.G_succ
#print axioms LibAccM3Lf.pw_add3
#print axioms LibAccM3Lf.four_step_all
#print axioms LibAccM3Lf.Gv_succ
#print axioms LibAccM3Lf.four_kill
#print axioms LibAccM3Lf.gate_zero
#print axioms LibAccM3Lf.killB
#print axioms LibAccM3Lf.any_true
#print axioms LibAccM3Lf.gate_zeroB

/-
  lib/acc/AccB2Forms6.lean — T46 shared library, P vs NP cell 5' (round 645, ladder Y11b). **The second count bit needs
  linearly many forms mod 6, and MOD_6 circuits of any depth need linearly many gates for it.** If r linear forms
  mod 6 determine bit 1 of the input count on {0,1}^n then 16^n <= 2 * 6^r * 15^n (b2_forms6) and n < 28 (r + 1)
  (b2_forms6_lin). Consequently a circuit of r MOD_6 gates (each a table of its weighted input sum plus weighted
  earlier gate values mod 6, any depth, any output function of the gate values) computing the second count bit has
  n < 28 (r + 1) (cc6_b2). Proof as AccB2Forms with sixth roots of unity (AccEis6) and orthogonality on Z_6^r
  (orth6: sum over b in Z_6^r of zeta^(b.t) = 6^r [6 | t_g for all g]).
    vals, lsP, lsI, lsN, bsP, bsI, bsN, lsP_congr, lsI_congr, bsP_congr, bsI_congr, lsP_mul, bsP_mul, lsP_mul_l,
    lam_lsP, lam_bsP, e6, ind6, pw6_jt, hex, orth6P, orth6, lsN_congr, lsI_add, lsI_mul, bsI_add, bsI_mul,
    bsI_isum, comb5, S6, tt6, sum_form6, e6_cases, ind6_01, md6_eq, sum_same6, lsN_cast, cast_bsN, bsN_ge,
    lsN_le, bsN_le, lsN_mul, bsN_mul, S6_zero, S6_T, b2_forms6, base28, regroup6, c28, step28, b2_forms6_lin,
    gl6, gl6_eq, cc6_b2
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccEis6
import lib.acc.AccB2Forms
namespace LibAccB2Forms6
set_option autoImplicit false
open LibAccEisQ (padd n4 nI n4_cast cast_eq)
open LibAccEisSum (pmul psc lam csum isum pmul_comm)
open LibAccEisRun (fI cnt lf csum_congr pmul_padd)
open LibAccEis6 (pw6 pw6_add pw6_mul6 c6 lam_pw6 nI_csum6 T6 T6_bound)
open LibAccZ3Orth (upd upd_lt upd_self gs gs_congr pmul_padd_r lam_padd)
open LibAccB2Forms (gs_add gs_mul gs_zero comb_lf isum_congr fI_sq bit1 fI_bit csum_one n4_const pw2 pw4 pow_add'
  one_pow' stepGen)
open LibMod (md)

def vals : List Nat := [0, 1, 2, 3, 4, 5]

def lsP (f : Nat → Int × Int) : List Nat → Int × Int
  | [] => (0, 0)
  | v :: l => padd (f v) (lsP f l)

def lsI (f : Nat → Int) : List Nat → Int
  | [] => 0
  | v :: l => f v + lsI f l

def lsN (f : Nat → Nat) : List Nat → Nat
  | [] => 0
  | v :: l => f v + lsN f l

def bsP : Nat → ((Nat → Nat) → Int × Int) → Int × Int
  | 0, G => G (fun _ => 0)
  | r + 1, G => lsP (fun v => bsP r (fun b => G (upd b r v))) vals

def bsI : Nat → ((Nat → Nat) → Int) → Int
  | 0, G => G (fun _ => 0)
  | r + 1, G => lsI (fun v => bsI r (fun b => G (upd b r v))) vals

def bsN : Nat → ((Nat → Nat) → Nat) → Nat
  | 0, G => G (fun _ => 0)
  | r + 1, G => lsN (fun v => bsN r (fun b => G (upd b r v))) vals

theorem lsP_congr (f g : Nat → Int × Int) (h : ∀ v, f v = g v) : ∀ l, lsP f l = lsP g l
  | [] => rfl
  | v :: l => by show padd (f v) (lsP f l) = padd (g v) (lsP g l); rw [h v, lsP_congr f g h l]

theorem lsI_congr (f g : Nat → Int) (h : ∀ v, f v = g v) : ∀ l, lsI f l = lsI g l
  | [] => rfl
  | v :: l => by show f v + lsI f l = g v + lsI g l; rw [h v, lsI_congr f g h l]

theorem bsP_congr : ∀ r (G H : (Nat → Nat) → Int × Int), (∀ b, G b = H b) → bsP r G = bsP r H
  | 0, _, _, h => h _
  | r + 1, _, _, h => lsP_congr _ _ (fun v => bsP_congr r _ _ (fun b => h (upd b r v))) vals

theorem bsI_congr : ∀ r (G H : (Nat → Nat) → Int), (∀ b, G b = H b) → bsI r G = bsI r H
  | 0, _, _, h => h _
  | r + 1, _, _, h => lsI_congr _ _ (fun v => bsI_congr r _ _ (fun b => h (upd b r v))) vals

theorem lsP_mul (z : Int × Int) (f : Nat → Int × Int) : ∀ l, lsP (fun v => pmul (f v) z) l = pmul (lsP f l) z
  | [] => by
    show ((0 : Int), (0 : Int)) = pmul (0, 0) z
    obtain ⟨a, b⟩ := z; unfold pmul; dsimp only
    rw [show (0 : Int) * a - 0 * b = 0 by lib_int, show (0 : Int) * b + 0 * a - 0 * b = 0 by lib_int]
  | v :: l => by
    show padd (pmul (f v) z) (lsP (fun v => pmul (f v) z) l) = pmul (padd (f v) (lsP f l)) z
    rw [lsP_mul z f l, pmul_padd_r]

theorem bsP_mul (z : Int × Int) : ∀ r (G : (Nat → Nat) → Int × Int), bsP r (fun b => pmul (G b) z) = pmul (bsP r G) z
  | 0, _ => rfl
  | r + 1, G => by
    show lsP (fun v => bsP r (fun b => pmul (G (upd b r v)) z)) vals = pmul (lsP (fun v => bsP r (fun b => G (upd b r v))) vals) z
    rw [← lsP_mul]
    exact lsP_congr _ _ (fun v => bsP_mul z r _) vals

theorem lsP_mul_l (z : Int × Int) (f : Nat → Int × Int) : ∀ l, lsP (fun v => pmul z (f v)) l = pmul z (lsP f l)
  | [] => by
    show ((0 : Int), (0 : Int)) = pmul z (0, 0)
    obtain ⟨a, b⟩ := z; unfold pmul; dsimp only
    rw [show a * 0 - b * 0 = (0 : Int) by lib_int, show a * 0 + b * 0 - b * 0 = (0 : Int) by lib_int]
  | v :: l => by
    show padd (pmul z (f v)) (lsP (fun v => pmul z (f v)) l) = pmul z (padd (f v) (lsP f l))
    rw [lsP_mul_l z f l, pmul_padd]

theorem lam_lsP (f : Nat → Int × Int) : ∀ l, lam (lsP f l) = lsI (fun v => lam (f v)) l
  | [] => rfl
  | v :: l => by show lam (padd (f v) (lsP f l)) = lam (f v) + lsI (fun v => lam (f v)) l; rw [lam_padd, lam_lsP f l]

theorem lam_bsP : ∀ r (G : (Nat → Nat) → Int × Int), lam (bsP r G) = bsI r (fun b => lam (G b))
  | 0, _ => rfl
  | r + 1, G => by
    show lam (lsP (fun v => bsP r (fun b => G (upd b r v))) vals) = lsI (fun v => bsI r (fun b => lam (G (upd b r v)))) vals
    rw [lam_lsP]
    exact lsI_congr _ _ (fun v => lam_bsP r _) vals

def e6 (k : Nat) : Int :=
  match md 6 k with
  | 0 => 1
  | _ + 1 => 0

def ind6 : Nat → (Nat → Nat) → Int
  | 0, _ => 1
  | r + 1, t => ind6 r t * e6 (t r)

theorem pw6_jt (j t : Nat) : pw6 (j * t) = pw6 (j * md 6 t) := by
  have hs := LibMod.spec 6 t
  have e : j * t = 6 * (j * LibMod.dv 6 t) + j * md 6 t := by
    have h2 := congrArg (j * ·) hs
    show j * t = 6 * (j * LibMod.dv 6 t) + j * md 6 t
    rw [show 6 * (j * LibMod.dv 6 t) = j * (6 * LibMod.dv 6 t) by lib_nat, ← Nat.left_distrib]
    exact h2
  rw [e, pw6_mul6]

/-- sum_(v < 6) zeta^(v t) = 6 [6 | t]. -/
theorem hex (t : Nat) : lsP (fun v => pw6 (v * t)) vals = (6 * e6 t, 0) := by
  have h : ∀ v, pw6 (v * t) = pw6 (v * md 6 t) := fun v => pw6_jt v t
  rw [lsP_congr _ _ h]
  unfold e6
  have hc : md 6 t < 6 := LibMod.md_lt (Nat.succ_pos 5) t
  generalize md 6 t = s at hc ⊢
  match s, hc with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl
  | 4, _ => rfl
  | 5, _ => rfl
  | k + 6, h => exact absurd h (Nat.not_lt_of_le (Nat.le_add_left 6 k))

theorem orth6P (t : Nat → Nat) : ∀ r, bsP r (fun b => pw6 (gs r (fun g => b g * t g))) = ((6 : Int) ^ r * ind6 r t, 0)
  | 0 => rfl
  | r + 1 => by
    have hb : ∀ (v : Nat) (b : Nat → Nat), pw6 (gs (r + 1) (fun g => upd b r v g * t g))
        = pmul (pw6 (gs r (fun g => b g * t g))) (pw6 (v * t r)) := by
      intro v b
      show pw6 (gs r (fun g => upd b r v g * t g) + upd b r v r * t r) = _
      rw [gs_congr r _ (fun g => b g * t g) (fun g hg => by rw [upd_lt b r v g hg]), upd_self, pw6_add]
    show lsP (fun v => bsP r (fun b => pw6 (gs (r + 1) (fun g => upd b r v g * t g)))) vals = _
    rw [lsP_congr _ (fun v => pmul ((6 : Int) ^ r * ind6 r t, 0) (pw6 (v * t r))) (fun v => by
      rw [bsP_congr r _ _ (hb v), bsP_mul, orth6P t r]), lsP_mul_l, hex]
    show pmul ((6 : Int) ^ r * ind6 r t, 0) (6 * e6 (t r), 0) = ((6 : Int) ^ (r + 1) * (ind6 r t * e6 (t r)), 0)
    have hp : (6 : Int) ^ (r + 1) = (6 : Int) ^ r * 6 := rfl
    rw [hp]
    generalize ind6 r t = I; generalize e6 (t r) = E; generalize (6 : Int) ^ r = P
    unfold pmul; dsimp only
    rw [show P * I * (6 * E) - 0 * 0 = P * 6 * (I * E) by lib_int, show P * I * 0 + 0 * (6 * E) - 0 * 0 = (0 : Int) by lib_int]

theorem orth6 (t : Nat → Nat) (r : Nat) :
    bsI r (fun b => c6 (gs r (fun g => b g * t g))) = 2 * ((6 : Int) ^ r * ind6 r t) := by
  rw [← bsI_congr r _ _ (fun b => lam_pw6 (gs r (fun g => b g * t g))), ← lam_bsP, orth6P]
  show 2 * ((6 : Int) ^ r * ind6 r t) - 0 = 2 * ((6 : Int) ^ r * ind6 r t)
  generalize (6 : Int) ^ r * ind6 r t = X; lib_int

theorem lsN_congr (f g : Nat → Nat) (h : ∀ v, f v = g v) : ∀ l, lsN f l = lsN g l
  | [] => rfl
  | v :: l => by show f v + lsN f l = g v + lsN g l; rw [h v, lsN_congr f g h l]

theorem lsI_add (f g : Nat → Int) : ∀ l, lsI (fun v => f v + g v) l = lsI f l + lsI g l
  | [] => rfl
  | v :: l => by
    show f v + g v + lsI (fun v => f v + g v) l = f v + lsI f l + (g v + lsI g l)
    rw [lsI_add f g l]
    generalize f v = a; generalize g v = b; generalize lsI f l = c; generalize lsI g l = d; lib_int

theorem lsI_mul (c : Int) (f : Nat → Int) : ∀ l, lsI (fun v => c * f v) l = c * lsI f l
  | [] => by show (0 : Int) = c * 0; generalize c = C; lib_int
  | v :: l => by
    show c * f v + lsI (fun v => c * f v) l = c * (f v + lsI f l)
    rw [lsI_mul c f l]
    generalize f v = a; generalize lsI f l = b; generalize c = C; lib_int

theorem bsI_add : ∀ r (G H : (Nat → Nat) → Int), bsI r (fun b => G b + H b) = bsI r G + bsI r H
  | 0, _, _ => rfl
  | r + 1, G, H => by
    show lsI (fun v => bsI r (fun b => G (upd b r v) + H (upd b r v))) vals
      = lsI (fun v => bsI r (fun b => G (upd b r v))) vals + lsI (fun v => bsI r (fun b => H (upd b r v))) vals
    rw [← lsI_add]
    exact lsI_congr _ _ (fun v => bsI_add r _ _) vals

theorem bsI_mul (c : Int) : ∀ r (G : (Nat → Nat) → Int), bsI r (fun b => c * G b) = c * bsI r G
  | 0, _ => rfl
  | r + 1, G => by
    show lsI (fun v => bsI r (fun b => c * G (upd b r v))) vals = c * lsI (fun v => bsI r (fun b => G (upd b r v))) vals
    rw [← lsI_mul]
    exact lsI_congr _ _ (fun v => bsI_mul c r _) vals

theorem bsI_isum (r : Nat) : ∀ n (F : (Nat → Nat) → List Bool → Int),
    bsI r (fun b => isum n (F b)) = isum n (fun x => bsI r (fun b => F b x))
  | 0, _ => rfl
  | n + 1, F => by
    show bsI r (fun b => isum n (fun w => F b (false :: w)) + isum n (fun w => F b (true :: w)))
      = isum n (fun w => bsI r (fun b => F b (false :: w))) + isum n (fun w => bsI r (fun b => F b (true :: w)))
    rw [bsI_add, bsI_isum r n, bsI_isum r n]

theorem comb5 (A : Nat → Nat → Nat) (b : Nat → Nat) (r : Nat) (x y : List Bool) :
    gs r (fun g => b g * lf (A g) x) + 5 * gs r (fun g => b g * lf (A g) y)
      = gs r (fun g => b g * (lf (A g) x + 5 * lf (A g) y)) := by
  rw [← gs_mul, ← gs_add]
  apply gs_congr; intro g _
  generalize b g = c; generalize lf (A g) x = p; generalize lf (A g) y = q
  lib_nat

def S6 (n r : Nat) (A : Nat → Nat → Nat) (a : List Bool → Int) (b : Nat → Nat) : Int × Int :=
  csum n (fun x => psc (a x) (pw6 (gs r (fun g => b g * lf (A g) x))))

def tt6 (A : Nat → Nat → Nat) (x y : List Bool) : Nat → Nat := fun g => lf (A g) x + 5 * lf (A g) y

theorem sum_form6 (n r : Nat) (A : Nat → Nat → Nat) (a : List Bool → Int) :
    bsI r (fun b => nI (S6 n r A a b))
      = 2 * isum n (fun x => isum n (fun y => a x * a y * (2 * ((6 : Int) ^ r * ind6 r (tt6 A x y))))) := by
  rw [bsI_congr r (fun b => nI (S6 n r A a b))
      (fun b => 2 * isum n (fun x => isum n (fun y =>
        a x * a y * c6 (gs r (fun g => b g * lf (A g) x) + 5 * gs r (fun g => b g * lf (A g) y)))))
      (fun b => nI_csum6 n a (fun x => gs r (fun g => b g * lf (A g) x))), bsI_mul, bsI_isum]
  apply congrArg (2 * ·)
  apply isum_congr n; intro x _
  rw [bsI_isum]
  apply isum_congr n; intro y _
  rw [bsI_mul]
  apply congrArg (a x * a y * ·)
  rw [← orth6 (tt6 A x y) r]
  apply bsI_congr; intro b
  rw [comb5]
  rfl

theorem e6_cases (k : Nat) : e6 k = 0 ∨ (e6 k = 1 ∧ md 6 k = 0) := by
  unfold e6
  generalize md 6 k = s
  match s with
  | 0 => exact Or.inr ⟨rfl, rfl⟩
  | _ + 1 => exact Or.inl rfl

theorem ind6_01 (t : Nat → Nat) : ∀ r, ind6 r t = 0 ∨ (ind6 r t = 1 ∧ ∀ g, g < r → md 6 (t g) = 0)
  | 0 => Or.inr ⟨rfl, fun g hg => absurd hg (Nat.not_lt_zero g)⟩
  | r + 1 => by
    show ind6 r t * e6 (t r) = 0 ∨ (ind6 r t * e6 (t r) = 1 ∧ ∀ g, g < r + 1 → md 6 (t g) = 0)
    cases ind6_01 t r with
    | inl h => rw [h]; exact Or.inl (by generalize e6 (t r) = E; lib_int)
    | inr h =>
      cases e6_cases (t r) with
      | inl he => rw [he]; exact Or.inl (Int.mul_zero _)
      | inr he =>
        rw [h.1, he.1]
        refine Or.inr ⟨rfl, fun g hg => ?_⟩
        cases Nat.lt_or_ge g r with
        | inl hl => exact h.2 g hl
        | inr hge =>
          have : g = r := Nat.le_antisymm (Nat.le_of_lt_succ hg) hge
          rw [this]; exact he.2

theorem md6_eq (a b : Nat) (h : md 6 (a + 5 * b) = 0) : md 6 a = md 6 b := by
  have h6 : (0 : Nat) < 6 := Nat.succ_pos 5
  calc md 6 a = md 6 (a + 6 * b) := (LibMod.md_add_mul h6 a b).symm
    _ = md 6 (a + 5 * b + b) := by rw [show a + 6 * b = a + 5 * b + b by lib_nat]
    _ = md 6 (md 6 (a + 5 * b) + b) := (LibMod.md_add_l h6 (a + 5 * b) b).symm
    _ = md 6 b := by rw [h, Nat.zero_add]

theorem sum_same6 (n r : Nat) (A : Nat → Nat → Nat)
    (H : ∀ x y : List Bool, x.length = n → y.length = n →
      (∀ g, g < r → md 6 (lf (A g) x) = md 6 (lf (A g) y)) → bit1 (cnt x) = bit1 (cnt y)) :
    bsI r (fun b => nI (S6 n r A (fun x => fI (cnt x)) b)) = bsI r (fun b => nI (S6 n r A (fun _ => 1) b)) := by
  rw [sum_form6, sum_form6]
  apply congrArg (2 * ·)
  apply isum_congr n; intro x hx
  apply isum_congr n; intro y hy
  show fI (cnt x) * fI (cnt y) * (2 * ((6 : Int) ^ r * ind6 r (tt6 A x y)))
    = 1 * 1 * (2 * ((6 : Int) ^ r * ind6 r (tt6 A x y)))
  cases ind6_01 (tt6 A x y) r with
  | inl h0 =>
    rw [h0]
    generalize fI (cnt x) = p; generalize fI (cnt y) = q; generalize (6 : Int) ^ r = P
    lib_int
  | inr h1 =>
    have hb : bit1 (cnt x) = bit1 (cnt y) := H x y hx hy (fun g hg => md6_eq _ _ (h1.2 g hg))
    have hf : fI (cnt x) = fI (cnt y) := by rw [fI_bit, fI_bit, hb]
    rw [← hf, fI_sq]
    generalize 2 * ((6 : Int) ^ r * ind6 r (tt6 A x y)) = K
    lib_int

theorem lsN_cast (f : Nat → Nat) : ∀ l, ((lsN f l : Nat) : Int) = lsI (fun v => ((f v : Nat) : Int)) l
  | [] => rfl
  | v :: l => by
    show ((f v + lsN f l : Nat) : Int) = ((f v : Nat) : Int) + lsI (fun v => ((f v : Nat) : Int)) l
    rw [Int.natCast_add, lsN_cast f l]

theorem cast_bsN : ∀ r (F : (Nat → Nat) → Nat), ((bsN r F : Nat) : Int) = bsI r (fun b => ((F b : Nat) : Int))
  | 0, _ => rfl
  | r + 1, F => by
    show ((lsN (fun v => bsN r (fun b => F (upd b r v))) vals : Nat) : Int)
      = lsI (fun v => bsI r (fun b => ((F (upd b r v) : Nat) : Int))) vals
    rw [lsN_cast]
    exact lsI_congr _ _ (fun v => cast_bsN r _) vals

theorem bsN_ge (c : Nat) : ∀ r (F : (Nat → Nat) → Nat), (∀ b, (∀ g, g < r → b g = 0) → c ≤ F b) → c ≤ bsN r F
  | 0, _, h => h _ (fun _ _ => rfl)
  | r + 1, F, h => by
    show c ≤ bsN r (fun b => F (upd b r 0)) + lsN (fun v => bsN r (fun b => F (upd b r v))) [1, 2, 3, 4, 5]
    refine Nat.le_trans ?_ (Nat.le_add_right _ _)
    apply bsN_ge c r
    intro b hb
    apply h
    intro g hg
    cases Nat.lt_or_ge g r with
    | inl hl => rw [upd_lt b r 0 g hl]; exact hb g hl
    | inr hge =>
      have : g = r := Nat.le_antisymm (Nat.le_of_lt_succ hg) hge
      rw [this, upd_self]

theorem lsN_le (f : Nat → Nat) (M : Nat) (h : ∀ v, f v ≤ M) : ∀ l, lsN f l ≤ l.length * M
  | [] => Nat.zero_le _
  | v :: l => by
    show f v + lsN f l ≤ (l.length + 1) * M
    rw [Nat.succ_mul, Nat.add_comm (l.length * M)]
    exact Nat.add_le_add (h v) (lsN_le f M h l)

theorem bsN_le (M : Nat) : ∀ r (F : (Nat → Nat) → Nat), (∀ b, F b ≤ M) → bsN r F ≤ 6 ^ r * M
  | 0, _, h => by show _ ≤ 1 * M; rw [Nat.one_mul]; exact h _
  | r + 1, F, h => by
    show lsN (fun v => bsN r (fun b => F (upd b r v))) vals ≤ 6 ^ r * 6 * M
    have := lsN_le (fun v => bsN r (fun b => F (upd b r v))) (6 ^ r * M)
      (fun v => bsN_le M r (fun b => F (upd b r v)) (fun b => h _)) vals
    refine Nat.le_trans this ?_
    show 6 * (6 ^ r * M) ≤ 6 ^ r * 6 * M
    generalize 6 ^ r = P; exact Nat.le_of_eq (by lib_nat)

theorem lsN_mul (c : Nat) (f : Nat → Nat) : ∀ l, lsN (fun v => c * f v) l = c * lsN f l
  | [] => rfl
  | v :: l => by
    show c * f v + lsN (fun v => c * f v) l = c * (f v + lsN f l)
    rw [lsN_mul c f l, Nat.left_distrib]

theorem bsN_mul (c : Nat) : ∀ r (F : (Nat → Nat) → Nat), bsN r (fun b => c * F b) = c * bsN r F
  | 0, _ => rfl
  | r + 1, F => by
    show lsN (fun v => bsN r (fun b => c * F (upd b r v))) vals = c * lsN (fun v => bsN r (fun b => F (upd b r v))) vals
    rw [← lsN_mul]
    exact lsN_congr _ _ (fun v => bsN_mul c r _) vals

theorem S6_zero (n r : Nat) (A : Nat → Nat → Nat) (b : Nat → Nat) (hb : ∀ g, g < r → b g = 0) :
    n4 (S6 n r A (fun _ => 1) b) = 4 * 4 ^ n := by
  have h : S6 n r A (fun _ => 1) b = csum n (fun _ => ((1 : Int), (0 : Int))) := by
    apply csum_congr; intro w _
    rw [gs_congr r _ (fun _ => 0) (fun g hg => by rw [hb g hg, Nat.zero_mul]), gs_zero]
    rfl
  rw [h, csum_one, n4_const, pw2]

theorem S6_T (n r : Nat) (A : Nat → Nat → Nat) (b : Nat → Nat) :
    S6 n r A (fun x => fI (cnt x)) b = T6 (fun j => gs r (fun g => b g * A g j)) n := by
  apply csum_congr; intro w _
  show psc (fI (cnt w)) (pw6 (gs r (fun g => b g * lf (A g) w))) = psc (fI (cnt w)) (pw6 (lf (fun j => gs r (fun g => b g * A g j)) w))
  rw [comb_lf]

/-- **Forms mod 6 separating b2: 16^n <= 2 * 6^r * 15^n.** -/
theorem b2_forms6 (n r : Nat) (A : Nat → Nat → Nat)
    (H : ∀ x y : List Bool, x.length = n → y.length = n →
      (∀ g, g < r → md 6 (lf (A g) x) = md 6 (lf (A g) y)) → bit1 (cnt x) = bit1 (cnt y)) :
    16 ^ n ≤ 2 * 6 ^ r * 15 ^ n := by
  have hs := sum_same6 n r A H
  rw [bsI_congr r _ _ (fun b => (n4_cast _).symm), bsI_congr r (fun b => nI (S6 n r A (fun _ => 1) b)) _
    (fun b => (n4_cast _).symm), ← cast_bsN, ← cast_bsN] at hs
  have he := cast_eq hs
  have hlow : 4 * 4 ^ n ≤ bsN r (fun b => n4 (S6 n r A (fun _ => 1) b)) :=
    bsN_ge _ r _ (fun b hb => Nat.le_of_eq (S6_zero n r A b hb).symm)
  have hhigh : bsN r (fun b => 4 ^ n * n4 (S6 n r A (fun x => fI (cnt x)) b)) ≤ 6 ^ r * (8 * 15 ^ n) :=
    bsN_le _ r _ (fun b => by rw [S6_T]; exact T6_bound _ n)
  rw [bsN_mul, he] at hhigh
  have h1 : 4 ^ n * (4 * 4 ^ n) ≤ 6 ^ r * (8 * 15 ^ n) := Nat.le_trans (Nat.mul_le_mul_left _ hlow) hhigh
  have e1 : 4 ^ n * (4 * 4 ^ n) = 4 * 16 ^ n := by rw [← pw4]; generalize 4 ^ n = X; lib_nat
  have e2 : 6 ^ r * (8 * 15 ^ n) = 4 * (2 * 6 ^ r * 15 ^ n) := by
    generalize 6 ^ r = P; generalize 15 ^ n = Q; lib_nat
  rw [e1, e2] at h1
  exact Nat.le_of_mul_le_mul_left h1 (Nat.succ_pos 3)

theorem base28 : 6 * 15 ^ 28 + 1 ≤ 16 ^ 28 := by decide

theorem regroup6 (P Q R : Nat) : P * 6 * (Q * R) = P * Q * (6 * R) := by lib_nat

def c28 : Nat := 28

theorem step28 : ∀ k, 6 ^ (k + 1) * 15 ^ (c28 * (k + 1)) + 1 ≤ 16 ^ (c28 * (k + 1))
  | 0 => by
    rw [show c28 * (0 + 1) = 28 from rfl, show 6 ^ (0 + 1) = 6 from rfl]; exact base28
  | k + 1 => by
    have ih := step28 k
    have ek : c28 * (k + 1 + 1) = c28 * (k + 1) + c28 := Nat.mul_succ c28 (k + 1)
    rw [ek, pow_add' 15, pow_add' 16, Nat.pow_succ 6 (k + 1), regroup6]
    have hY : 1 ≤ 6 * 15 ^ c28 := by decide
    exact stepGen _ _ _ _ hY (Nat.le_of_succ_le base28) ih

/-- **n < 28 (r + 1) for forms mod 6.** -/
theorem b2_forms6_lin (n r : Nat) (A : Nat → Nat → Nat)
    (H : ∀ x y : List Bool, x.length = n → y.length = n →
      (∀ g, g < r → md 6 (lf (A g) x) = md 6 (lf (A g) y)) → bit1 (cnt x) = bit1 (cnt y)) :
    n < 28 * (r + 1) := by
  have hb := b2_forms6 n r A H
  cases Nat.lt_or_ge n (28 * (r + 1)) with
  | inl h => exact h
  | inr hge0 =>
    have hge : c28 * (r + 1) ≤ n := hge0
    obtain ⟨e, he⟩ := Nat.le.dest hge
    rw [← he, pow_add' 15, pow_add' 16] at hb
    have hs := step28 r
    have h2 : 2 * 6 ^ r ≤ 6 ^ (r + 1) := by
      show 2 * 6 ^ r ≤ 6 ^ r * 6
      rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ (by decide)
    have hp : 1 ≤ 15 ^ e := by rw [← one_pow' e]; exact Nat.pow_le_pow_left (Nat.le_of_lt (by decide)) e
    have hq : 15 ^ e ≤ 16 ^ e := Nat.pow_le_pow_left (Nat.le_succ 15) e
    have h3 : 2 * 6 ^ r * (15 ^ (c28 * (r + 1)) * 15 ^ e) ≤ 6 ^ (r + 1) * 15 ^ (c28 * (r + 1)) * 15 ^ e := by
      rw [show 2 * 6 ^ r * (15 ^ (c28 * (r + 1)) * 15 ^ e) = 2 * 6 ^ r * 15 ^ (c28 * (r + 1)) * 15 ^ e by
        generalize 2 * 6 ^ r = P; generalize 15 ^ (c28 * (r + 1)) = Q; generalize 15 ^ e = R; lib_nat]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h2)
    generalize 6 ^ (r + 1) * 15 ^ (c28 * (r + 1)) = X at hs h3
    generalize 16 ^ (c28 * (r + 1)) = B at hs hb
    have h4 : X * 15 ^ e + 15 ^ e ≤ B * 16 ^ e := by
      rw [show X * 15 ^ e + 15 ^ e = (X + 1) * 15 ^ e by lib_nat]; exact Nat.mul_le_mul hs hq
    have h5 : B * 16 ^ e + 1 ≤ B * 16 ^ e :=
      Nat.le_trans (Nat.add_le_add (Nat.le_trans hb h3) hp) h4
    exact absurd h5 (Nat.not_succ_le_self _)

/-- Gate values of a MOD_6 circuit, newest gate first. -/
def gl6 (a w : Nat → Nat → Nat) (f : Nat → Nat → Bool) (x : List Bool) : Nat → List Bool
  | 0 => []
  | k + 1 => f k (md 6 (lf (a k) x + lf (w k) (gl6 a w f x k))) :: gl6 a w f x k

theorem gl6_eq (a w : Nat → Nat → Nat) (f : Nat → Nat → Bool) (x y : List Bool) (r : Nat)
    (h : ∀ g, g < r → md 6 (lf (a g) x) = md 6 (lf (a g) y)) : ∀ k, k ≤ r → gl6 a w f x k = gl6 a w f y k
  | 0, _ => rfl
  | k + 1, hk => by
    have ih := gl6_eq a w f x y r h k (Nat.le_of_succ_le hk)
    show f k (md 6 (lf (a k) x + lf (w k) (gl6 a w f x k))) :: gl6 a w f x k
      = f k (md 6 (lf (a k) y + lf (w k) (gl6 a w f y k))) :: gl6 a w f y k
    have h6 : (0 : Nat) < 6 := Nat.succ_pos 5
    rw [ih, ← LibMod.md_add_l h6 (lf (a k) x), h k hk, LibMod.md_add_l h6]

/-- **MOD_6 circuits of any depth with r gates computing b2 on n inputs: n < 28 (r + 1).** -/
theorem cc6_b2 (n r : Nat) (a w : Nat → Nat → Nat) (f : Nat → Nat → Bool) (F : List Bool → Bool)
    (hC : ∀ x : List Bool, x.length = n → F (gl6 a w f x r) = bit1 (cnt x)) : n < 28 * (r + 1) := by
  apply b2_forms6_lin n r a
  intro x y hx hy hm
  rw [← hC x hx, ← hC y hy, gl6_eq a w f x y r hm r (Nat.le_refl r)]

end LibAccB2Forms6

#print axioms LibAccB2Forms6.vals
#print axioms LibAccB2Forms6.lsP
#print axioms LibAccB2Forms6.lsI
#print axioms LibAccB2Forms6.lsN
#print axioms LibAccB2Forms6.bsP
#print axioms LibAccB2Forms6.bsI
#print axioms LibAccB2Forms6.bsN
#print axioms LibAccB2Forms6.lsP_congr
#print axioms LibAccB2Forms6.lsI_congr
#print axioms LibAccB2Forms6.bsP_congr
#print axioms LibAccB2Forms6.bsI_congr
#print axioms LibAccB2Forms6.lsP_mul
#print axioms LibAccB2Forms6.bsP_mul
#print axioms LibAccB2Forms6.lsP_mul_l
#print axioms LibAccB2Forms6.lam_lsP
#print axioms LibAccB2Forms6.lam_bsP
#print axioms LibAccB2Forms6.e6
#print axioms LibAccB2Forms6.ind6
#print axioms LibAccB2Forms6.pw6_jt
#print axioms LibAccB2Forms6.hex
#print axioms LibAccB2Forms6.orth6P
#print axioms LibAccB2Forms6.orth6
#print axioms LibAccB2Forms6.lsN_congr
#print axioms LibAccB2Forms6.lsI_add
#print axioms LibAccB2Forms6.lsI_mul
#print axioms LibAccB2Forms6.bsI_add
#print axioms LibAccB2Forms6.bsI_mul
#print axioms LibAccB2Forms6.bsI_isum
#print axioms LibAccB2Forms6.comb5
#print axioms LibAccB2Forms6.S6
#print axioms LibAccB2Forms6.tt6
#print axioms LibAccB2Forms6.sum_form6
#print axioms LibAccB2Forms6.e6_cases
#print axioms LibAccB2Forms6.ind6_01
#print axioms LibAccB2Forms6.md6_eq
#print axioms LibAccB2Forms6.sum_same6
#print axioms LibAccB2Forms6.lsN_cast
#print axioms LibAccB2Forms6.cast_bsN
#print axioms LibAccB2Forms6.bsN_ge
#print axioms LibAccB2Forms6.lsN_le
#print axioms LibAccB2Forms6.bsN_le
#print axioms LibAccB2Forms6.lsN_mul
#print axioms LibAccB2Forms6.bsN_mul
#print axioms LibAccB2Forms6.S6_zero
#print axioms LibAccB2Forms6.S6_T
#print axioms LibAccB2Forms6.b2_forms6
#print axioms LibAccB2Forms6.base28
#print axioms LibAccB2Forms6.regroup6
#print axioms LibAccB2Forms6.c28
#print axioms LibAccB2Forms6.step28
#print axioms LibAccB2Forms6.b2_forms6_lin
#print axioms LibAccB2Forms6.gl6
#print axioms LibAccB2Forms6.gl6_eq
#print axioms LibAccB2Forms6.cc6_b2

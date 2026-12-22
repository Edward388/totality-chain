import lib.acc.AccModTBridge
import lib.acc.AccMod2Affine
/-
  lib/acc/AccFormTab.lean — T46 shared library, P vs NP cell 5' (round 307, W37). From a depth-2 MOD_6 ∘ MOD_2 formula
  to window 5's table hypothesis. A formula has top constant w0 and gates Gs = [(w_i, S_i)]; gate i outputs the parity
  md 2 |S_i ∩ x| and the formula outputs [w0 + Σ w_i·gate_i ≢ 0 mod 6]. If it computes MOD_5 on n > 5 bits (hf), then
  (via AccMod2Affine.lin_zero) the top sum is even on every input (v_even), so over F_3 the formula is [g ≠ 0] with
  g = z3(w0 + 2Σw_i)·χ_∅ + Σ z3(w_i)·χ_{S_i}, and by Fermat g^2 equals window 5's table modT 5 n 0 (form_tab). With
  AccModTBridge.mod5_gates: mod6_mod2_lb — such a formula with s gates on n = a + b + 6 bits has C(n, b + i) ≤ (s+1)^2 + 1
  for some i ∈ {1, 2, 3, 4}.
    ev, ev_tadd, ev_tsc, ev_tmul, ev_zero, tab_ext, ind, pm, pm_add, pm_two, pm_md, sw_sh, ev_chiT, ev_modT, z3, z3_add,
    z3_mul, z3_three, z3_md, z3_zero, gsum, wsum, asum, v, sw_lin, sw_scale, gsum_md2, sw_even, md6_2, md6_of, v_even,
    gate_id, ev_sum, sq_bit, form_tab, mod6_mod2_lb
  Lean 4 core only, proofs by hand, no axioms.
-/
namespace LibAccFormTab
open LibMod
open LibAccMod2Affine (sw lin_zero)
open Found.Pnp2466 (Tab tadd tsc W chiT sumChi zadd zmul sh)
open Found.Pnp2466.Z3
open Found.Pnp2467 (tmul)
open Found.Pnp2504 (mbit modT)

abbrev FZ := Found.Pnp2466.Z3

/-- the value of a table at x (first coordinate x 0). -/
def ev : (n : Nat) → Tab n → (Nat → Bool) → FZ
  | 0, a, _ => a
  | n + 1, (a, b), x => cond (x 0) (ev n b (sh x)) (ev n a (sh x))

theorem ev_tadd : ∀ (n : Nat) (t u : Tab n) (x : Nat → Bool), ev n (tadd n t u) x = zadd (ev n t x) (ev n u x)
  | 0, _, _, _ => rfl
  | n + 1, (a, b), (c, d), x => by
    show cond (x 0) (ev n (tadd n b d) (sh x)) (ev n (tadd n a c) (sh x)) = zadd (cond (x 0) _ _) (cond (x 0) _ _)
    cases x 0
    · exact ev_tadd n a c (sh x)
    · exact ev_tadd n b d (sh x)

theorem ev_tsc (k : FZ) : ∀ (n : Nat) (t : Tab n) (x : Nat → Bool), ev n (tsc k n t) x = zmul k (ev n t x)
  | 0, _, _ => rfl
  | n + 1, (a, b), x => by
    show cond (x 0) (ev n (tsc k n b) (sh x)) (ev n (tsc k n a) (sh x)) = zmul k (cond (x 0) _ _)
    cases x 0
    · exact ev_tsc k n a (sh x)
    · exact ev_tsc k n b (sh x)

theorem ev_tmul : ∀ (n : Nat) (t u : Tab n) (x : Nat → Bool), ev n (tmul n t u) x = zmul (ev n t x) (ev n u x)
  | 0, _, _, _ => rfl
  | n + 1, (a, b), (c, d), x => by
    show cond (x 0) (ev n (tmul n b d) (sh x)) (ev n (tmul n a c) (sh x)) = zmul (cond (x 0) _ _) (cond (x 0) _ _)
    cases x 0
    · exact ev_tmul n a c (sh x)
    · exact ev_tmul n b d (sh x)

theorem ev_zero : ∀ (n : Nat) (x : Nat → Bool), ev n (Found.Pnp2466.zero n) x = a0
  | 0, _ => rfl
  | n + 1, x => by
    show cond (x 0) (ev n (Found.Pnp2466.zero n) (sh x)) (ev n (Found.Pnp2466.zero n) (sh x)) = a0
    cases x 0 <;> exact ev_zero n (sh x)

def cons (b : Bool) (x : Nat → Bool) : Nat → Bool
  | 0 => b
  | i + 1 => x i

theorem tab_ext : ∀ (n : Nat) (t u : Tab n), (∀ x, ev n t x = ev n u x) → t = u
  | 0, t, u, h => h (fun _ => false)
  | n + 1, (a, b), (c, d), h => by
    have h1 : a = c := tab_ext n a c (fun x => h (cons false x))
    have h2 : b = d := tab_ext n b d (fun x => h (cons true x))
    rw [h1, h2]

def ind (S : Nat → Bool) (k : Nat) : Nat := cond (S k) 1 0

/-- a2^k. -/
def pm : Nat → FZ
  | 0 => a1
  | k + 1 => zmul a2 (pm k)

theorem zm_assoc (a b c : FZ) : zmul a (zmul b c) = zmul (zmul a b) c := by
  cases a <;> cases b <;> cases c <;> rfl

theorem pm_add (u : Nat) : ∀ k, pm (u + k) = zmul (pm u) (pm k)
  | 0 => by show pm u = zmul (pm u) a1; cases pm u <;> rfl
  | k + 1 => by
    show zmul a2 (pm (u + k)) = zmul (pm u) (zmul a2 (pm k))
    rw [pm_add u k, zm_assoc, zm_assoc]
    cases pm u <;> cases pm k <;> rfl

theorem pm_md (s : Nat) : pm s = pm (md 2 s) := by
  have e : ∀ q r, pm (r + 2 * q) = pm r := by
    intro q r
    induction q with
    | zero => rfl
    | succ q ih =>
      rw [show r + 2 * (q + 1) = (r + 2 * q) + 2 by lib_nat, pm_add, ih]
      cases pm r <;> rfl
  conv => lhs; rw [spec 2 s]
  rw [show 2 * dv 2 s + md 2 s = md 2 s + 2 * dv 2 s by lib_nat, e]

theorem sw_sh (a : Nat → Nat) (x : Nat → Bool) : ∀ n,
    sw a x (n + 1) = cond (x 0) (a 0) 0 + sw (fun k => a (k + 1)) (sh x) n
  | 0 => by show 0 + cond (x 0) (a 0) 0 = cond (x 0) (a 0) 0 + 0; lib_nat
  | n + 1 => by
    show sw a x (n + 1) + cond (x (n + 1)) (a (n + 1)) 0
      = cond (x 0) (a 0) 0 + (sw (fun k => a (k + 1)) (sh x) n + cond (sh x n) (a (n + 1)) 0)
    rw [sw_sh a x n]
    show cond (x 0) (a 0) 0 + sw (fun k => a (k + 1)) (sh x) n + cond (x (n + 1)) (a (n + 1)) 0 = _
    generalize cond (x 0) (a 0) 0 = p
    generalize sw (fun k => a (k + 1)) (sh x) n = q
    show p + q + cond (x (n + 1)) (a (n + 1)) 0 = p + (q + cond (x (n + 1)) (a (n + 1)) 0)
    lib_nat

theorem ev_chiT : ∀ (n : Nat) (S x : Nat → Bool), ev n (chiT n S) x = pm (sw (ind S) x n)
  | 0, _, _ => rfl
  | n + 1, S, x => by
    rw [sw_sh]
    show cond (x 0) (ev n (cond (S 0) (tsc a2 n (chiT n (sh S))) (chiT n (sh S))) (sh x)) (ev n (chiT n (sh S)) (sh x)) = _
    have e : sw (fun k => ind S (k + 1)) (sh x) n = sw (ind (sh S)) (sh x) n := rfl
    rw [e, pm_add]
    cases hx : x 0 <;> cases h : S 0
    · show ev n (chiT n (sh S)) (sh x) = zmul a1 (pm (sw (ind (sh S)) (sh x) n))
      rw [ev_chiT n]; cases pm (sw (ind (sh S)) (sh x) n) <;> rfl
    · show ev n (chiT n (sh S)) (sh x) = zmul a1 (pm (sw (ind (sh S)) (sh x) n))
      rw [ev_chiT n]; cases pm (sw (ind (sh S)) (sh x) n) <;> rfl
    · have hi : ind S 0 = 0 := by show cond (S 0) 1 0 = 0; rw [h]; rfl
      show ev n (chiT n (sh S)) (sh x) = zmul (pm (ind S 0)) (pm (sw (ind (sh S)) (sh x) n))
      rw [hi, ev_chiT n]; show _ = zmul a1 _; cases pm (sw (ind (sh S)) (sh x) n) <;> rfl
    · have hi : ind S 0 = 1 := by show cond (S 0) 1 0 = 1; rw [h]; rfl
      show ev n (tsc a2 n (chiT n (sh S))) (sh x) = zmul (pm (ind S 0)) (pm (sw (ind (sh S)) (sh x) n))
      rw [hi, ev_tsc, ev_chiT n]; rfl

theorem ev_modT : ∀ (n c : Nat) (x : Nat → Bool), ev n (modT 5 n c) x = mbit 5 (c + sw (fun _ => 1) x n)
  | 0, c, _ => rfl
  | n + 1, c, x => by
    rw [sw_sh]
    show cond (x 0) (ev n (modT 5 n (c + 1)) (sh x)) (ev n (modT 5 n c) (sh x)) = _
    rw [ev_modT n, ev_modT n]
    cases x 0
    · show mbit 5 (c + sw (fun _ => 1) (sh x) n) = mbit 5 (c + (0 + sw (fun _ => 1) (sh x) n))
      rw [Nat.zero_add]
    · show mbit 5 (c + 1 + sw (fun _ => 1) (sh x) n) = mbit 5 (c + (1 + sw (fun _ => 1) (sh x) n))
      rw [show c + 1 + sw (fun _ => 1) (sh x) n = c + (1 + sw (fun _ => 1) (sh x) n) by lib_nat]

/-- a natural number read in F_3. -/
def z3 : Nat → FZ
  | 0 => a0
  | k + 1 => zadd (z3 k) a1

theorem za_assoc (a b c : FZ) : zadd a (zadd b c) = zadd (zadd a b) c := by
  cases a <;> cases b <;> cases c <;> rfl

theorem z3_add (a : Nat) : ∀ b, z3 (a + b) = zadd (z3 a) (z3 b)
  | 0 => by show z3 a = zadd (z3 a) a0; cases z3 a <;> rfl
  | b + 1 => by
    show zadd (z3 (a + b)) a1 = zadd (z3 a) (zadd (z3 b) a1)
    rw [z3_add a b, za_assoc]

theorem z3_mul (a : Nat) : ∀ b, z3 (a * b) = zmul (z3 a) (z3 b)
  | 0 => by show a0 = zmul (z3 a) a0; cases z3 a <;> rfl
  | b + 1 => by
    show z3 (a * b + a) = zmul (z3 a) (zadd (z3 b) a1)
    rw [z3_add, z3_mul a b]
    cases z3 a <;> cases z3 b <;> rfl

theorem z3_md (s : Nat) : z3 s = z3 (md 3 s) := by
  conv => lhs; rw [spec 3 s]
  rw [z3_add, z3_mul]
  show zadd (zmul a0 _) _ = _
  cases z3 (dv 3 s) <;> cases z3 (md 3 s) <;> rfl

theorem z3_zero (s : Nat) : (z3 s = a0) → md 3 s = 0 := by
  intro h
  rw [z3_md] at h
  have hl := md_lt (by decide : 0 < 3) s
  generalize md 3 s = r at h hl
  match r, hl with
  | 0, _ => rfl
  | 1, _ => exact absurd h (fun e => Found.Pnp2466.Z3.noConfusion e)
  | 2, _ => exact absurd h (fun e => Found.Pnp2466.Z3.noConfusion e)
  | k + 3, hk => exact absurd hk (fun e => Nat.not_lt_zero k (Nat.lt_of_add_lt_add_right (show k + 3 < 0 + 3 from e)))

theorem z3_nz (s : Nat) (h : md 3 s = 0) : z3 s = a0 := by rw [z3_md, h]; rfl

/-- the gates: (weight, set). -/
def gsum (n : Nat) (x : Nat → Bool) : List (Prod Nat (Nat → Bool)) → Nat
  | [] => 0
  | p :: Gs => p.1 * md 2 (sw (ind p.2) x n) + gsum n x Gs

def wsum : List (Prod Nat (Nat → Bool)) → Nat
  | [] => 0
  | p :: Gs => p.1 + wsum Gs

def asum : List (Prod Nat (Nat → Bool)) → Nat → Nat
  | [], _ => 0
  | p :: Gs, k => p.1 * ind p.2 k + asum Gs k

/-- the top MOD_6 gate's input sum. -/
def v (n w0 : Nat) (Gs : List (Prod Nat (Nat → Bool))) (x : Nat → Bool) : Nat := w0 + gsum n x Gs

theorem sw_lin (f g : Nat → Nat) (x : Nat → Bool) : ∀ n, sw (fun k => f k + g k) x n = sw f x n + sw g x n
  | 0 => rfl
  | n + 1 => by
    show sw _ x n + cond (x n) (f n + g n) 0 = sw f x n + cond (x n) (f n) 0 + (sw g x n + cond (x n) (g n) 0)
    rw [sw_lin f g x n]
    cases x n
    · show sw f x n + sw g x n + 0 = sw f x n + 0 + (sw g x n + 0); lib_nat
    · show sw f x n + sw g x n + (f n + g n) = sw f x n + f n + (sw g x n + g n); lib_nat

theorem sw_scale (w : Nat) (f : Nat → Nat) (x : Nat → Bool) : ∀ n, sw (fun k => w * f k) x n = w * sw f x n
  | 0 => (Nat.mul_zero w).symm
  | n + 1 => by
    show sw _ x n + cond (x n) (w * f n) 0 = w * (sw f x n + cond (x n) (f n) 0)
    rw [sw_scale w f x n]
    cases x n
    · show w * sw f x n + 0 = w * (sw f x n + 0); lib_nat
    · show w * sw f x n + w * f n = w * (sw f x n + f n); lib_nat

theorem sw_asum (x : Nat → Bool) (n : Nat) : ∀ Gs, sw (asum Gs) x n = sw (fun k => asum Gs k) x n
  | _ => rfl

theorem gsum_md2 (n : Nat) (x : Nat → Bool) : ∀ Gs, md 2 (gsum n x Gs) = md 2 (sw (asum Gs) x n)
  | [] => by
    show md 2 0 = md 2 (sw (fun _ => 0) x n)
    have z : ∀ m, sw (fun _ => 0) x m = 0 := by
      intro m; induction m with
      | zero => rfl
      | succ m ih => show sw _ x m + cond (x m) 0 0 = 0; rw [ih]; cases x m <;> rfl
    rw [z]
  | p :: Gs => by
    show md 2 (p.1 * md 2 (sw (ind p.2) x n) + gsum n x Gs) = md 2 (sw (fun k => p.1 * ind p.2 k + asum Gs k) x n)
    rw [sw_lin, sw_scale, md_add (by decide : 0 < 2), md_mul (by decide : 0 < 2), md_md (by decide : 0 < 2),
      ← md_mul (by decide : 0 < 2), gsum_md2 n x Gs, ← md_add (by decide : 0 < 2)]

theorem sw_even (a : Nat → Nat) (x : Nat → Bool) : ∀ n, (∀ k, k < n → md 2 (a k) = 0) → md 2 (sw a x n) = 0
  | 0, _ => rfl
  | n + 1, h => by
    show md 2 (sw a x n + cond (x n) (a n) 0) = 0
    rw [md_add (by decide : 0 < 2), sw_even a x n (fun k hk => h k (Nat.lt_succ_of_lt hk))]
    cases x n
    · rfl
    · show md 2 (0 + md 2 (a n)) = 0
      rw [h n (Nat.lt_succ_self n)]; rfl

theorem md6_2 (s : Nat) (h : md 6 s = 0) : md 2 s = 0 := by
  have e : s = 0 + 2 * (3 * dv 6 s) := by
    conv => lhs; rw [spec 6 s]
    rw [h]; lib_nat
  rw [e, md_add_mul (by decide : 0 < 2)]; rfl

theorem md6_3 (s : Nat) (h : md 6 s = 0) : md 3 s = 0 := by
  have e : s = 0 + 3 * (2 * dv 6 s) := by
    conv => lhs; rw [spec 6 s]
    rw [h]; lib_nat
  rw [e, md_add_mul (by decide : 0 < 3)]; rfl

theorem md6_of (s : Nat) (h2 : md 2 s = 0) (h3 : md 3 s = 0) : md 6 s = 0 := by
  have hl := md_lt (by decide : 0 < 6) s
  have e2 : md 2 s = md 2 (md 6 s) := by
    conv => lhs; rw [spec 6 s]
    rw [show 6 * dv 6 s + md 6 s = md 6 s + 2 * (3 * dv 6 s) by lib_nat, md_add_mul (by decide : 0 < 2)]
  have e3 : md 3 s = md 3 (md 6 s) := by
    conv => lhs; rw [spec 6 s]
    rw [show 6 * dv 6 s + md 6 s = md 6 s + 3 * (2 * dv 6 s) by lib_nat, md_add_mul (by decide : 0 < 3)]
  rw [e2] at h2
  rw [e3] at h3
  generalize md 6 s = r at hl h2 h3
  match r, hl with
  | 0, _ => rfl
  | 1, _ => exact absurd h2 (by decide)
  | 2, _ => exact absurd h3 (by decide)
  | 3, _ => exact absurd h2 (by decide)
  | 4, _ => exact absurd h3 (by decide)
  | 5, _ => exact absurd h2 (by decide)
  | k + 6, hk => exact absurd hk (fun e => Nat.not_lt_zero k (Nat.lt_of_add_lt_add_right (show k + 6 < 0 + 6 from e)))

/-- the formula computes MOD_5: [v ≡ 0 mod 6] = [|x| ≡ 0 mod 5]. -/
def Computes5 (n w0 : Nat) (Gs : List (Prod Nat (Nat → Bool))) : Prop :=
  ∀ x : Nat → Bool, Nat.beq (md 6 (v n w0 Gs x)) 0 = Nat.beq (md 5 (sw (fun _ => 1) x n)) 0

theorem beq_t {a : Nat} (h : Nat.beq a 0 = true) : a = 0 := beq_true h

theorem sw_false (a : Nat → Nat) : ∀ n, sw a (fun _ => false) n = 0
  | 0 => rfl
  | n + 1 => by show sw a (fun _ => false) n + 0 = 0; rw [sw_false a n]

theorem gsum_false (n : Nat) : ∀ Gs, gsum n (fun _ => false) Gs = 0
  | [] => rfl
  | p :: Gs => by
    show p.1 * md 2 (sw (ind p.2) (fun _ => false) n) + gsum n (fun _ => false) Gs = 0
    rw [sw_false, gsum_false n Gs]; show p.1 * 0 + 0 = 0; lib_nat

/-- **On n > 5 bits a MOD_6 ∘ MOD_2 formula computing MOD_5 has even top sum everywhere.** -/
theorem v_even (n w0 : Nat) (Gs : List (Prod Nat (Nat → Bool))) (hn : 5 < n) (hf : Computes5 n w0 Gs) :
    ∀ x, md 2 (v n w0 Gs x) = 0 := by
  have h0 : md 2 w0 = 0 := by
    have r := hf (fun _ => false)
    rw [show v n w0 Gs (fun _ => false) = w0 by show w0 + gsum n _ Gs = w0; rw [gsum_false]; rfl, sw_false] at r
    exact md6_2 w0 (beq_t (r.trans rfl))
  have lin : ∀ x, md 2 (v n w0 Gs x) = md 2 (sw (asum Gs) x n) := by
    intro x
    show md 2 (w0 + gsum n x Gs) = _
    rw [md_add (by decide : 0 < 2), h0, gsum_md2, Nat.zero_add, md_md (by decide : 0 < 2)]
  have ev5 : ∀ k, k < n → md 2 (asum Gs k) = 0 :=
    lin_zero (asum Gs) 5 n rfl hn (fun x hx => by
      rw [← lin x]
      have r := hf x
      rw [hx] at r
      exact md6_2 _ (beq_t (r.trans rfl)))
  intro x
  rw [lin x]
  exact sw_even _ x n ev5

/-- the character list of the formula over F_3. -/
def chars (w0 : Nat) (Gs : List (Prod Nat (Nat → Bool))) : List (Prod FZ (Nat → Bool)) :=
  (z3 (w0 + 2 * wsum Gs), fun _ => false) :: Gs.map (fun p => (z3 p.1, p.2))

theorem gate_id (w s : Nat) : zmul (z3 w) (pm s) = zadd (z3 (w * md 2 s)) (z3 w) := by
  rw [pm_md, z3_mul]
  have hl := md_lt (by decide : 0 < 2) s
  generalize md 2 s = r at hl
  match r, hl with
  | 0, _ => cases z3 w <;> rfl
  | 1, _ => cases z3 w <;> rfl
  | k + 2, hk => exact absurd hk (fun e => Nat.not_lt_zero k (Nat.lt_of_add_lt_add_right (show k + 2 < 0 + 2 from e)))

theorem ev_sumChi (n : Nat) (x : Nat → Bool) : ∀ L : List (Prod FZ (Nat → Bool)),
    ev n (sumChi n L) x = (L.map (fun p => zmul p.1 (pm (sw (ind p.2) x n)))).foldr zadd a0
  | [] => ev_zero n x
  | p :: L => by
    show ev n (tadd n (tsc p.1 n (chiT n p.2)) (sumChi n L)) x = zadd _ _
    rw [ev_tadd, ev_tsc, ev_chiT, ev_sumChi n x L]

theorem ev_gates (n : Nat) (x : Nat → Bool) : ∀ Gs : List (Prod Nat (Nat → Bool)),
    (Gs.map (fun p => zmul (z3 p.1) (pm (sw (ind p.2) x n)))).foldr zadd a0
      = zadd (z3 (gsum n x Gs)) (z3 (wsum Gs))
  | [] => rfl
  | p :: Gs => by
    show zadd (zmul (z3 p.1) (pm (sw (ind p.2) x n))) (List.foldr zadd a0 _) = zadd (z3 (p.1 * md 2 (sw (ind p.2) x n) + gsum n x Gs)) (z3 (p.1 + wsum Gs))
    rw [ev_gates n x Gs, gate_id, z3_add, z3_add]
    generalize z3 (p.1 * md 2 (sw (ind p.2) x n)) = A
    generalize z3 p.1 = B
    generalize z3 (gsum n x Gs) = C
    generalize z3 (wsum Gs) = D
    cases A <;> cases B <;> cases C <;> cases D <;> rfl

theorem sw_zero_ind : ∀ (n : Nat) (x : Nat → Bool), sw (ind (fun _ => false)) x n = 0
  | 0, _ => rfl
  | n + 1, x => by
    show sw (ind (fun _ => false)) x n + cond (x n) 0 0 = 0
    rw [sw_zero_ind n x]; cases x n <;> rfl

theorem map_map2 (n : Nat) (x : Nat → Bool) : ∀ Gs : List (Prod Nat (Nat → Bool)),
    (Gs.map (fun p => (z3 p.1, p.2))).map (fun p => zmul p.1 (pm (sw (ind p.2) x n)))
      = Gs.map (fun p => zmul (z3 p.1) (pm (sw (ind p.2) x n)))
  | [] => rfl
  | p :: Gs => by
    show _ :: _ = _ :: _
    rw [map_map2 n x Gs]

theorem ev_chars (n w0 : Nat) (Gs : List (Prod Nat (Nat → Bool))) (x : Nat → Bool) :
    ev n (sumChi n (chars w0 Gs)) x = z3 (v n w0 Gs x) := by
  rw [ev_sumChi]
  show zadd (zmul (z3 (w0 + 2 * wsum Gs)) (pm (sw (ind (fun _ => false)) x n)))
    (List.foldr zadd a0 ((Gs.map (fun p => (z3 p.1, p.2))).map (fun p => zmul p.1 (pm (sw (ind p.2) x n))))) = z3 (w0 + gsum n x Gs)
  rw [map_map2, sw_zero_ind, ev_gates, z3_add, z3_add, z3_mul]
  generalize z3 w0 = A
  generalize z3 (gsum n x Gs) = C
  generalize z3 (wsum Gs) = D
  cases A <;> cases C <;> cases D <;> rfl

theorem sq_bit (s : Nat) (h2 : md 2 s = 0) (k : Nat) (hk : Nat.beq (md 6 s) 0 = Nat.beq (md 5 k) 0) :
    zmul (z3 s) (z3 s) = mbit 5 (0 + k) := by
  show _ = cond (Nat.beq ((0 + k) % 5) 0) a0 a1
  rw [Nat.zero_add, LibNatMod.mod_eq_md (by decide : 0 < 5), ← hk]
  cases e : Nat.beq (md 6 s) 0
  · have n3 : md 3 s ≠ 0 := fun h3 => by rw [md6_of s h2 h3] at e; exact Bool.noConfusion e
    have nz : z3 s ≠ a0 := fun h => n3 (z3_zero s h)
    show zmul (z3 s) (z3 s) = a1
    generalize z3 s = g at nz
    cases g
    · exact absurd rfl nz
    · rfl
    · rfl
  · rw [z3_nz s (md6_3 s (beq_t e))]; rfl

/-- **A MOD_6 ∘ MOD_2 formula computing MOD_5 on n > 5 bits gives window 5's table hypothesis.** -/
theorem form_tab (n w0 : Nat) (Gs : List (Prod Nat (Nat → Bool))) (hn : 5 < n) (hf : Computes5 n w0 Gs) :
    tmul n (sumChi n (chars w0 Gs)) (sumChi n (chars w0 Gs)) = modT 5 n 0 :=
  tab_ext n _ _ (fun x => by
    rw [ev_tmul, ev_chars, ev_modT]
    exact sq_bit _ (v_even n w0 Gs hn hf x) _ (hf x))

theorem len_map {α β : Type} (g : α → β) : ∀ L : List α, (L.map g).length = L.length
  | [] => rfl
  | _ :: L => by show (L.map g).length + 1 = L.length + 1; rw [len_map g L]

def ch5 (n b s : Nat) : Prop :=
  LibAccWalshCount5.ch n (b + 1) ≤ s * s + 1 ∨ LibAccWalshCount5.ch n (b + 1 + 1) ≤ s * s + 1
    ∨ LibAccWalshCount5.ch n (b + 2 + 1) ≤ s * s + 1 ∨ LibAccWalshCount5.ch n (b + 3 + 1) ≤ s * s + 1

/-- **Size lower bound: a depth-2 MOD_6 ∘ MOD_2 formula with s = |Gs| gates computing MOD_5 on n = a + b + 6 bits has
  C(n, b + i) ≤ (s + 1)^2 + 1 for some i ∈ {1, 2, 3, 4}.** -/
theorem mod6_mod2_lb (a b w0 : Nat) (Gs : List (Prod Nat (Nat → Bool))) (hf : Computes5 (a + 2 + b + 4) w0 Gs) :
    ch5 (a + 2 + b + 4) b (Gs.length + 1) := by
  have h := form_tab (a + 2 + b + 4) w0 Gs (by
    show 5 < a + 2 + b + 4
    exact Nat.lt_of_lt_of_le (by decide : 5 < 6) (show 6 ≤ a + 2 + b + 4 by
      rw [show a + 2 + b + 4 = 6 + (a + b) by lib_nat]; exact Nat.le_add_right 6 _)) hf
  have r := LibAccModTBridge.mod5_gates (a + 2) b (chars w0 Gs) h
  have len : (chars w0 Gs).length = Gs.length + 1 := by
    show (Gs.map (fun p => (z3 p.1, p.2))).length + 1 = Gs.length + 1
    rw [len_map]
  rw [len] at r
  exact r

end LibAccFormTab

#print axioms LibAccFormTab.ev_tadd
#print axioms LibAccFormTab.ev_tsc
#print axioms LibAccFormTab.ev_tmul
#print axioms LibAccFormTab.ev_zero
#print axioms LibAccFormTab.tab_ext
#print axioms LibAccFormTab.zm_assoc
#print axioms LibAccFormTab.pm_add
#print axioms LibAccFormTab.pm_md
#print axioms LibAccFormTab.sw_sh
#print axioms LibAccFormTab.ev_chiT
#print axioms LibAccFormTab.ev_modT
#print axioms LibAccFormTab.za_assoc
#print axioms LibAccFormTab.z3_add
#print axioms LibAccFormTab.z3_mul
#print axioms LibAccFormTab.z3_md
#print axioms LibAccFormTab.z3_zero
#print axioms LibAccFormTab.z3_nz
#print axioms LibAccFormTab.sw_lin
#print axioms LibAccFormTab.sw_scale
#print axioms LibAccFormTab.sw_asum
#print axioms LibAccFormTab.gsum_md2
#print axioms LibAccFormTab.sw_even
#print axioms LibAccFormTab.md6_2
#print axioms LibAccFormTab.md6_3
#print axioms LibAccFormTab.md6_of
#print axioms LibAccFormTab.beq_t
#print axioms LibAccFormTab.sw_false
#print axioms LibAccFormTab.gsum_false
#print axioms LibAccFormTab.v_even
#print axioms LibAccFormTab.gate_id
#print axioms LibAccFormTab.ev_sumChi
#print axioms LibAccFormTab.ev_gates
#print axioms LibAccFormTab.sw_zero_ind
#print axioms LibAccFormTab.map_map2
#print axioms LibAccFormTab.ev_chars
#print axioms LibAccFormTab.sq_bit
#print axioms LibAccFormTab.form_tab
#print axioms LibAccFormTab.len_map
#print axioms LibAccFormTab.mod6_mod2_lb

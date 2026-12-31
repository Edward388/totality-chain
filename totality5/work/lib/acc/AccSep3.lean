/-
  lib/acc/AccSep3.lean — T46 shared library, P vs NP cell 5' (round 1034, wall W60d3: separation at depth 3).
  The structural half of Chattopadhyay–Goyal–Pudlak–Therien (FOCS 2006, Thm 3; original read, cgpt.txt 460-482) at
  depth 3. Gates in the separating set are compared with their values at the all-zero input: a bottom gate outside
  S1 reading at most one input (mod 6) is affine in it (aff1), a layer of affine gates has an affine sum (lay_aff),
  so a middle gate outside S2 reaching at most one input through bottom gates outside S1 is again affine (mid_aff)
  and the top sum is base + one form (top_aff), as long as the S1 and S2 forms vanish. The linear zero-sum blocks of
  AccBlkZsQL give a 0/1 input with all s = |S1| + |S2| + 1 forms zero mod 6 and weight 1 mod q, so the circuit
  cannot compute MOD_q (sep3). No Davenport loss in the number of big gates.
    dc, Cb, Mf, bs, fp, Ct, TopC, G0, Af, pad (definitions);
    md6_zero, six_f, dc_z, aff1, md_mul0, md_mul0r, nz_l, nz_r, gsum_nz, sw_z, sw_cmul, sw_false, lay_aff, dc_nz,
    cb_nz, bot_aff, mid_aff, top_aff, sw_pad, add_sub_l, sep3
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccDep2Sub
import lib.acc.AccBlkZsQL
import lib.acc.AccDepGen
namespace LibAccSep3
set_option autoImplicit false
open LibMod
open LibAccMod2Affine (sw sw_congr)
open LibAccDep2Sep (gsum gsum_congr cntS selF sel_spec cnt_lt sw_one)
open LibAccDep2Sub (lnz lnz_lt lnz_spec sw_wcongr)
open LibAccBlockSub (sw_addc)
open LibAccDep3Red (bv)
open LibAccDepGen (Lay up outT)

/-- the coefficient of input i in the affine form of a one-input gate f(c . x mod 6). -/
def dc (c f : Nat → Nat) (i : Nat) : Nat := cond (Nat.beq (md 6 (c i)) 0) 0 (f (md 6 (c i)) + 5 * f 0)

theorem md6_zero : md 6 0 = 0 := md_of_lt (by decide : 0 < 6) (by decide : 0 < 6)

theorem six_f (a b : Nat) : md 6 (a + (b + 5 * a)) = md 6 b := by
  have e : a + (b + 5 * a) = b + 6 * a := by lib_nat
  rw [e, md_add_mul (by decide : 0 < 6)]

theorem dc_z (c f : Nat → Nat) (t : Nat) (h : md 6 (c t) = 0) : md 6 (dc c f t) = 0 := by
  have e : Nat.beq (md 6 (c t)) 0 = true := by rw [h]; rfl
  show md 6 (cond (Nat.beq (md 6 (c t)) 0) 0 (f (md 6 (c t)) + 5 * f 0)) = 0
  rw [e]
  exact md6_zero

/-- **A gate reading (mod 6) at most one input is affine in that input.** -/
theorem aff1 (c f : Nat → Nat) (x : Nat → Bool) (k : Nat)
    (hu : ∀ j j', j < k → j' < k → Nat.beq (md 6 (c j)) 0 = false → Nat.beq (md 6 (c j')) 0 = false → j = j') :
    md 6 (f (md 6 (sw c x k))) = md 6 (f 0 + sw (dc c f) x k) := by
  cases k with
  | zero =>
    show md 6 (f (md 6 0)) = md 6 (f 0 + 0)
    rw [md6_zero, Nat.add_zero]
  | succ m =>
    have hJ := lnz_lt (fun _ => true) c (m + 1) (Nat.succ_pos m)
    have hz : ∀ t, t < m + 1 → t ≠ lnz (fun _ => true) c (m + 1) → md 6 (c t) = 0 :=
      fun t ht hne => lnz_spec (fun _ => true) c (m + 1) (fun j j' hj hj' _ _ a b => hu j j' hj hj' a b) t ht rfl hne
    have s1 := sw_one c x _ (m + 1) hJ hz
    have s2 := sw_one (dc c f) x _ (m + 1) hJ (fun t ht hne => dc_z c f t (hz t ht hne))
    rw [s1, ← md_add_r (by decide : 0 < 6) (f 0) (sw (dc c f) x (m + 1)), s2]
    generalize lnz (fun _ => true) c (m + 1) = J
    cases x J with
    | false =>
      show md 6 (f (md 6 0)) = md 6 (f 0 + md 6 0)
      rw [md6_zero, Nat.add_zero]
    | true =>
      show md 6 (f (md 6 (c J))) = md 6 (f 0 + md 6 (dc c f J))
      rw [md_add_r (by decide : 0 < 6) (f 0) (dc c f J)]
      cases e : Nat.beq (md 6 (c J)) 0 with
      | true =>
        have z : md 6 (c J) = 0 := beq_true e
        have d0 : dc c f J = 0 := by
          show cond (Nat.beq (md 6 (c J)) 0) 0 (f (md 6 (c J)) + 5 * f 0) = 0
          rw [e]; rfl
        rw [z, d0, Nat.add_zero]
      | false =>
        have d1 : dc c f J = f (md 6 (c J)) + 5 * f 0 := by
          show cond (Nat.beq (md 6 (c J)) 0) 0 (f (md 6 (c J)) + 5 * f 0) = _
          rw [e]; rfl
        rw [d1, six_f]

theorem md_mul0 (u d : Nat) (h : md 6 u = 0) : md 6 (u * d) = 0 := by
  rw [md_mul (by decide : 0 < 6), h, Nat.zero_mul]
  exact md6_zero

theorem md_mul0r (u d : Nat) (h : md 6 d = 0) : md 6 (u * d) = 0 := by
  rw [md_mul (by decide : 0 < 6), h, Nat.mul_zero]
  exact md6_zero

theorem nz_l (u d : Nat) (h : Nat.beq (md 6 (u * d)) 0 = false) : Nat.beq (md 6 u) 0 = false := by
  cases e : Nat.beq (md 6 u) 0 with
  | false => rfl
  | true => rw [md_mul0 u d (beq_true e)] at h; exact absurd h (by decide)

theorem nz_r (u d : Nat) (h : Nat.beq (md 6 (u * d)) 0 = false) : Nat.beq (md 6 d) 0 = false := by
  cases e : Nat.beq (md 6 d) 0 with
  | false => rfl
  | true => rw [md_mul0r u d (beq_true e)] at h; exact absurd h (by decide)

theorem gsum_nz (f : Nat → Nat) : ∀ R, Nat.beq (md 6 (gsum f R)) 0 = false →
    ∃ t, t < R ∧ Nat.beq (md 6 (f t)) 0 = false
  | 0, h => by rw [show gsum f 0 = 0 from rfl, md6_zero] at h; exact absurd h (by decide)
  | R + 1, h => by
    cases e : Nat.beq (md 6 (f R)) 0 with
    | false => exact ⟨R, Nat.lt_succ_self R, e⟩
    | true =>
      have h' : Nat.beq (md 6 (gsum f R + f R)) 0 = false := h
      rw [md_add (by decide : 0 < 6), beq_true e, Nat.add_zero, md_md (by decide : 0 < 6)] at h'
      match gsum_nz f R h' with
      | ⟨t, ht, ht'⟩ => exact ⟨t, Nat.lt_succ_of_lt ht, ht'⟩

theorem sw_z (a : Nat → Bool) : ∀ n, sw (fun _ => 0) a n = 0
  | 0 => rfl
  | n + 1 => by
    show sw (fun _ => 0) a n + cond (a n) 0 0 = 0
    rw [sw_z a n]
    cases a n <;> rfl

theorem sw_cmul (c : Nat) (d : Nat → Nat) (a : Nat → Bool) : ∀ n, sw (fun j => c * d j) a n = c * sw d a n
  | 0 => (Nat.mul_zero c).symm
  | n + 1 => by
    show sw (fun j => c * d j) a n + cond (a n) (c * d n) 0 = c * (sw d a n + cond (a n) (d n) 0)
    rw [sw_cmul c d a n]
    cases a n
    · show c * sw d a n + 0 = c * (sw d a n + 0)
      rw [Nat.add_zero, Nat.add_zero]
    · show c * sw d a n + c * d n = c * (sw d a n + d n)
      rw [Nat.left_distrib]

theorem sw_false (c : Nat → Nat) : ∀ n, sw c (fun _ => false) n = 0
  | 0 => rfl
  | n + 1 => by
    show sw c (fun _ => false) n + 0 = 0
    rw [sw_false c n]

/-- **One layer of affine gates gives an affine sum.** -/
theorem lay_aff (n : Nat) (a : Nat → Bool) (wt u u0 : Nat → Nat) (C : Nat → Nat → Nat) :
    ∀ R, (∀ t, t < R → md 6 (u t) = md 6 (u0 t + sw (C t) a n)) →
    md 6 (gsum (fun t => wt t * u t) R) =
      md 6 (gsum (fun t => wt t * u0 t) R + sw (fun j => gsum (fun t => wt t * C t j) R) a n)
  | 0, _ => by
    show md 6 0 = md 6 (0 + sw (fun _ => 0) a n)
    rw [sw_z a n]
  | R + 1, h => by
    have ih := lay_aff n a wt u u0 C R (fun t ht => h t (Nat.lt_succ_of_lt ht))
    have hR : md 6 (wt R * u R) = md 6 (wt R * (u0 R + sw (C R) a n)) := by
      rw [← md_mul_r (by decide : 0 < 6) (wt R) (u R), h R (Nat.lt_succ_self R), md_mul_r (by decide : 0 < 6)]
    show md 6 (gsum (fun t => wt t * u t) R + wt R * u R) =
      md 6 ((gsum (fun t => wt t * u0 t) R + wt R * u0 R) +
        sw (fun j => gsum (fun t => wt t * C t j) R + wt R * C R j) a n)
    rw [md_add (by decide : 0 < 6), ih, hR, ← md_add (by decide : 0 < 6),
      sw_addc (fun j => gsum (fun t => wt t * C t j) R) (fun j => wt R * C R j) a n, sw_cmul (wt R) (C R) a n]
    generalize gsum (fun t => wt t * u0 t) R = G
    generalize sw (fun j => gsum (fun t => wt t * C t j) R) a n = S
    generalize sw (C R) a n = SC
    generalize wt R = W
    generalize u0 R = U
    have e : G + S + W * (U + SC) = G + W * U + (S + W * SC) := by lib_nat
    rw [e]

def Cb (S1 : Nat → Bool) (ab hb : Nat → Nat → Nat) (t j : Nat) : Nat := cond (S1 t) 0 (dc (ab t) (hb t) j)
def Mf (R : Nat) (S1 : Nat → Bool) (ab hb w : Nat → Nat → Nat) (i j : Nat) : Nat := gsum (fun t => w i t * Cb S1 ab hb t j) R
def bs (R : Nat) (hb w : Nat → Nat → Nat) (i : Nat) : Nat := gsum (fun t => w i t * hb t 0) R
def fp (R : Nat) (hb w h : Nat → Nat → Nat) (i v : Nat) : Nat := h i (md 6 (bs R hb w i + v))
def Ct (R : Nat) (S1 S2 : Nat → Bool) (ab hb w h : Nat → Nat → Nat) (i j : Nat) : Nat :=
  cond (S2 i) 0 (dc (Mf R S1 ab hb w i) (fp R hb w h i) j)
def TopC (R r : Nat) (S1 S2 : Nat → Bool) (ab hb w h : Nat → Nat → Nat) (j : Nat) : Nat :=
  gsum (fun i => 1 * Ct R S1 S2 ab hb w h i j) r
def G0 (R r : Nat) (hb w h : Nat → Nat → Nat) : Nat := gsum (fun i => 1 * fp R hb w h i 0) r

theorem dc_nz (c f : Nat → Nat) (j : Nat) (h : Nat.beq (md 6 (dc c f j)) 0 = false) : Nat.beq (md 6 (c j)) 0 = false := by
  cases e : Nat.beq (md 6 (c j)) 0 with
  | false => rfl
  | true =>
    have d0 : dc c f j = 0 := by
      show cond (Nat.beq (md 6 (c j)) 0) 0 (f (md 6 (c j)) + 5 * f 0) = 0
      rw [e]; rfl
    rw [d0, md6_zero] at h
    exact absurd h (by decide)

theorem cb_nz (S1 : Nat → Bool) (ab hb : Nat → Nat → Nat) (t j : Nat) (h : Nat.beq (md 6 (Cb S1 ab hb t j)) 0 = false) :
    S1 t = false ∧ Nat.beq (md 6 (ab t j)) 0 = false := by
  cases e : S1 t with
  | true =>
    have d0 : Cb S1 ab hb t j = 0 := by
      show cond (S1 t) 0 (dc (ab t) (hb t) j) = 0
      rw [e]; rfl
    rw [d0, md6_zero] at h
    exact absurd h (by decide)
  | false =>
    have d1 : Cb S1 ab hb t j = dc (ab t) (hb t) j := by
      show cond (S1 t) 0 (dc (ab t) (hb t) j) = _
      rw [e]; rfl
    rw [d1] at h
    exact ⟨rfl, dc_nz (ab t) (hb t) j h⟩

theorem bot_aff (n R : Nat) (ab hb : Nat → Nat → Nat) (S1 : Nat → Bool) (a : Nat → Bool)
    (hs1 : ∀ t, t < R → S1 t = false → ∀ j j', j < n → j' < n → Nat.beq (md 6 (ab t j)) 0 = false →
      Nat.beq (md 6 (ab t j')) 0 = false → j = j')
    (hS1 : ∀ t, t < R → S1 t = true → md 6 (sw (ab t) a n) = 0) :
    ∀ t, t < R → md 6 (bv n ab hb t a) = md 6 (hb t 0 + sw (Cb S1 ab hb t) a n) := by
  intro t ht
  cases e : S1 t with
  | true =>
    have z : sw (Cb S1 ab hb t) a n = sw (fun _ => 0) a n :=
      sw_wcongr _ _ a n (fun j _ => by show cond (S1 t) 0 (dc (ab t) (hb t) j) = 0; rw [e]; rfl)
    show md 6 (hb t (md 6 (sw (ab t) a n))) = _
    rw [hS1 t ht e, z, sw_z a n, Nat.add_zero]
  | false =>
    have z : sw (Cb S1 ab hb t) a n = sw (dc (ab t) (hb t)) a n :=
      sw_wcongr _ _ a n (fun j _ => by show cond (S1 t) 0 (dc (ab t) (hb t) j) = _; rw [e]; rfl)
    rw [z]
    exact aff1 (ab t) (hb t) a n (hs1 t ht e)

theorem mid_aff (n R r : Nat) (ab hb w h : Nat → Nat → Nat) (S1 S2 : Nat → Bool) (a : Nat → Bool)
    (hs1 : ∀ t, t < R → S1 t = false → ∀ j j', j < n → j' < n → Nat.beq (md 6 (ab t j)) 0 = false →
      Nat.beq (md 6 (ab t j')) 0 = false → j = j')
    (hs2 : ∀ i, i < r → S2 i = false → ∀ t t', t < R → t' < R → S1 t = false → S1 t' = false →
      Nat.beq (md 6 (w i t)) 0 = false → Nat.beq (md 6 (w i t')) 0 = false →
      ∀ j j', j < n → j' < n → Nat.beq (md 6 (ab t j)) 0 = false → Nat.beq (md 6 (ab t' j')) 0 = false → j = j')
    (hS1 : ∀ t, t < R → S1 t = true → md 6 (sw (ab t) a n) = 0)
    (hS2 : ∀ i, i < r → S2 i = true → md 6 (sw (Mf R S1 ab hb w i) a n) = 0) :
    ∀ i, i < r → md 6 (h i (md 6 (gsum (fun t => w i t * bv n ab hb t a) R))) =
      md 6 (fp R hb w h i 0 + sw (Ct R S1 S2 ab hb w h i) a n) := by
  intro i hi
  have hl := lay_aff n a (w i) (fun t => bv n ab hb t a) (fun t => hb t 0) (Cb S1 ab hb) R (bot_aff n R ab hb S1 a hs1 hS1)
  have hv : h i (md 6 (gsum (fun t => w i t * bv n ab hb t a) R)) = fp R hb w h i (md 6 (sw (Mf R S1 ab hb w i) a n)) := by
    rw [hl]
    show h i (md 6 (bs R hb w i + sw (Mf R S1 ab hb w i) a n)) = h i (md 6 (bs R hb w i + md 6 (sw (Mf R S1 ab hb w i) a n)))
    rw [md_add_r (by decide : 0 < 6)]
  rw [hv]
  cases e : S2 i with
  | true =>
    have z : sw (Ct R S1 S2 ab hb w h i) a n = sw (fun _ => 0) a n :=
      sw_wcongr _ _ a n (fun j _ => by
        show cond (S2 i) 0 (dc (Mf R S1 ab hb w i) (fp R hb w h i) j) = 0; rw [e]; rfl)
    rw [hS2 i hi e, z, sw_z a n, Nat.add_zero]
  | false =>
    have z : sw (Ct R S1 S2 ab hb w h i) a n = sw (dc (Mf R S1 ab hb w i) (fp R hb w h i)) a n :=
      sw_wcongr _ _ a n (fun j _ => by
        show cond (S2 i) 0 (dc (Mf R S1 ab hb w i) (fp R hb w h i) j) = _; rw [e]; rfl)
    rw [z]
    refine aff1 (Mf R S1 ab hb w i) (fp R hb w h i) a n ?_
    intro j j' hj hj' nj nj'
    match gsum_nz _ R nj, gsum_nz _ R nj' with
    | ⟨t, ht, et⟩, ⟨t', ht', et'⟩ =>
      have c1 := cb_nz S1 ab hb t j (nz_r _ _ et)
      have c2 := cb_nz S1 ab hb t' j' (nz_r _ _ et')
      exact hs2 i hi e t t' ht ht' c1.1 c2.1 (nz_l _ _ et) (nz_l _ _ et') j j' hj hj' c1.2 c2.2

theorem top_aff (n R r : Nat) (ab hb w h : Nat → Nat → Nat) (S1 S2 : Nat → Bool) (a : Nat → Bool)
    (hs1 : ∀ t, t < R → S1 t = false → ∀ j j', j < n → j' < n → Nat.beq (md 6 (ab t j)) 0 = false →
      Nat.beq (md 6 (ab t j')) 0 = false → j = j')
    (hs2 : ∀ i, i < r → S2 i = false → ∀ t t', t < R → t' < R → S1 t = false → S1 t' = false →
      Nat.beq (md 6 (w i t)) 0 = false → Nat.beq (md 6 (w i t')) 0 = false →
      ∀ j j', j < n → j' < n → Nat.beq (md 6 (ab t j)) 0 = false → Nat.beq (md 6 (ab t' j')) 0 = false → j = j')
    (hS1 : ∀ t, t < R → S1 t = true → md 6 (sw (ab t) a n) = 0)
    (hS2 : ∀ i, i < r → S2 i = true → md 6 (sw (Mf R S1 ab hb w i) a n) = 0) :
    md 6 (gsum (up [(R, w, h)] (fun t => bv n ab hb t a)) r) =
      md 6 (G0 R r hb w h + sw (TopC R r S1 S2 ab hb w h) a n) := by
  have e : gsum (up [(R, w, h)] (fun t => bv n ab hb t a)) r =
      gsum (fun i => 1 * h i (md 6 (gsum (fun t => w i t * bv n ab hb t a) R))) r :=
    gsum_congr _ _ r (fun i _ => (Nat.one_mul _).symm)
  rw [e]
  exact lay_aff n a (fun _ => 1) (fun i => h i (md 6 (gsum (fun t => w i t * bv n ab hb t a) R)))
    (fun i => fp R hb w h i 0) (Ct R S1 S2 ab hb w h) r (mid_aff n R r ab hb w h S1 S2 a hs1 hs2 hS1 hS2)

theorem add_sub_l : ∀ a b : Nat, a + b - a = b
  | 0, b => by show 0 + b = b; exact Nat.zero_add b
  | a + 1, b => by
    have e : a + 1 + b = (a + b) + 1 := by lib_nat
    rw [e, Nat.succ_sub_succ]
    exact add_sub_l a b

/-- the s = |S1| + |S2| + 1 forms of the separated circuit: bottom S1 gates, middle S2 gates, the top gate. -/
def Af (R r : Nat) (S1 S2 : Nat → Bool) (ab hb w h : Nat → Nat → Nat) (i j : Nat) : Nat :=
  cond (decide (j < cntS S1 R)) (ab (selF S1 R j) i)
    (cond (decide (j < cntS S1 R + cntS S2 r)) (Mf R S1 ab hb w (selF S2 r (j - cntS S1 R)) i)
      (TopC R r S1 S2 ab hb w h i))

def pad (N : Nat) (x : Nat → Bool) (j : Nat) : Bool := decide (j < N) && x j

theorem sw_pad (c : Nat → Nat) (x : Nat → Bool) (N : Nat) : ∀ d, sw c (pad N x) (N + d) = sw c x N
  | 0 => sw_congr c _ _ N (fun k hk => by show (decide (k < N) && x k) = x k; rw [decide_eq_true hk]; rfl)
  | d + 1 => by
    show sw c (pad N x) (N + d) + cond (pad N x (N + d)) (c (N + d)) 0 = sw c x N
    have e : pad N x (N + d) = false := by
      show (decide (N + d < N) && x (N + d)) = false
      rw [decide_eq_false (Nat.not_lt_of_le (Nat.le_add_right N d))]; rfl
    rw [e, sw_pad c x N d]; rfl

/-- **Separation at depth 3 (CGPT Thm 3, depth 3 case, in this library's form).** A depth-3 MOD_6 circuit
    (bottom gates t < R, middle gates i < r, top MOD_6 with any output map T) with a set S1 of bottom gates and a set
    S2 of middle gates such that every bottom gate outside S1 reads (mod 6) at most one input and every middle gate
    outside S2 reaches (through bottom gates outside S1) at most one input, cannot compute MOD_q (q = p + 1 prime) on
    n >= p (10 s + 1) inputs when 10 s + 1 <= p, s = |S1| + |S2| + 1. -/
theorem sep3 (p : Nat) (hp : LibZp.Prime1 p) (n R r : Nat) (ab hb w h : Nat → Nat → Nat) (T : Nat → Bool)
    (S1 S2 : Nat → Bool)
    (hs1 : ∀ t, t < R → S1 t = false → ∀ j j', j < n → j' < n → Nat.beq (md 6 (ab t j)) 0 = false →
      Nat.beq (md 6 (ab t j')) 0 = false → j = j')
    (hs2 : ∀ i, i < r → S2 i = false → ∀ t t', t < R → t' < R → S1 t = false → S1 t' = false →
      Nat.beq (md 6 (w i t)) 0 = false → Nat.beq (md 6 (w i t')) 0 = false →
      ∀ j j', j < n → j' < n → Nat.beq (md 6 (ab t j)) 0 = false → Nat.beq (md 6 (ab t' j')) 0 = false → j = j')
    (hB : 10 * (cntS S1 R + cntS S2 r + 1) + 1 ≤ p)
    (hn : p * (10 * (cntS S1 R + cntS S2 r + 1) + 1) ≤ n)
    (hc : ∀ x, outT T r [(R, w, h)] (fun t => bv n ab hb t x) = Nat.beq (md (p + 1) (sw (fun _ => 1) x n)) 0) :
    False := by
  have ppos : 0 < p := Nat.lt_of_lt_of_le (Nat.succ_pos _) hB
  obtain ⟨x, hx0, hx1⟩ := LibAccBlkZsQL.blk_zs_qL p hp (cntS S1 R + cntS S2 r + 1) hB (Af R r S1 S2 ab hb w h)
  generalize p * (10 * (cntS S1 R + cntS S2 r + 1) + 1) = N at hx0 hx1 hn
  match Nat.le.dest hn with
  | ⟨d, hd⟩ =>
  have hsw : ∀ c, sw c (pad N x) n = sw c x N := fun c => by rw [← hd]; exact sw_pad c x N d
  have f1 : ∀ t, t < R → S1 t = true → md 6 (sw (ab t) (pad N x) n) = 0 := by
    intro t ht e
    have lt := cnt_lt S1 t R e ht
    have q := hx0 (cntS S1 t) (Nat.lt_of_lt_of_le lt (Nat.le_trans (Nat.le_add_right _ (cntS S2 r)) (Nat.le_add_right _ 1)))
    have eq : sw (fun i => Af R r S1 S2 ab hb w h i (cntS S1 t)) x N = sw (ab t) x N :=
      sw_wcongr _ _ x N (fun i _ => by
        show cond (decide (cntS S1 t < cntS S1 R)) (ab (selF S1 R (cntS S1 t)) i) _ = ab t i
        rw [decide_eq_true lt, sel_spec S1 t e R ht]; rfl)
    rw [hsw, ← eq]; exact q
  have f2 : ∀ i, i < r → S2 i = true → md 6 (sw (Mf R S1 ab hb w i) (pad N x) n) = 0 := by
    intro i hi e
    have lt := cnt_lt S2 i r e hi
    have l2 : cntS S1 R + cntS S2 i < cntS S1 R + cntS S2 r := Nat.add_lt_add_left lt _
    have q := hx0 (cntS S1 R + cntS S2 i) (Nat.lt_succ_of_lt l2)
    have eq : sw (fun i' => Af R r S1 S2 ab hb w h i' (cntS S1 R + cntS S2 i)) x N = sw (Mf R S1 ab hb w i) x N :=
      sw_wcongr _ _ x N (fun i' _ => by
        show cond (decide (cntS S1 R + cntS S2 i < cntS S1 R)) _
          (cond (decide (cntS S1 R + cntS S2 i < cntS S1 R + cntS S2 r))
            (Mf R S1 ab hb w (selF S2 r (cntS S1 R + cntS S2 i - cntS S1 R)) i') _) = Mf R S1 ab hb w i i'
        rw [decide_eq_false (Nat.not_lt_of_le (Nat.le_add_right _ _)), decide_eq_true l2,
          add_sub_l, sel_spec S2 i e r hi]; rfl)
    rw [hsw, ← eq]; exact q
  have f3 : md 6 (sw (TopC R r S1 S2 ab hb w h) (pad N x) n) = 0 := by
    have q := hx0 (cntS S1 R + cntS S2 r) (Nat.lt_succ_self _)
    have eq : sw (fun i' => Af R r S1 S2 ab hb w h i' (cntS S1 R + cntS S2 r)) x N = sw (TopC R r S1 S2 ab hb w h) x N :=
      sw_wcongr _ _ x N (fun i' _ => by
        show cond (decide (cntS S1 R + cntS S2 r < cntS S1 R)) _
          (cond (decide (cntS S1 R + cntS S2 r < cntS S1 R + cntS S2 r)) _ (TopC R r S1 S2 ab hb w h i')) = _
        rw [decide_eq_false (Nat.not_lt_of_le (Nat.le_add_right _ _)), decide_eq_false (Nat.lt_irrefl _)]; rfl)
    rw [hsw, ← eq]; exact q
  have ta := top_aff n R r ab hb w h S1 S2 (pad N x) hs1 hs2 f1 f2
  have tz := top_aff n R r ab hb w h S1 S2 (fun _ => false) hs1 hs2
    (fun t _ _ => by rw [sw_false]; exact md6_zero) (fun i _ _ => by rw [sw_false]; exact md6_zero)
  rw [← md_add_r (by decide : 0 < 6), f3] at ta
  rw [sw_false] at tz
  have h1 : T (md 6 (gsum (up [(R, w, h)] (fun t => bv n ab hb t (pad N x))) r)) =
      Nat.beq (md (p + 1) (sw (fun _ => 1) (pad N x) n)) 0 := hc (pad N x)
  have h2 : T (md 6 (gsum (up [(R, w, h)] (fun t => bv n ab hb t (fun _ => false))) r)) =
      Nat.beq (md (p + 1) (sw (fun _ => 1) (fun _ => false) n)) 0 := hc (fun _ => false)
  rw [ta, hsw, hx1, md_of_lt (Nat.succ_pos p) (Nat.succ_lt_succ ppos)] at h1
  rw [tz, sw_false, md_of_lt (Nat.succ_pos p) (Nat.succ_pos p)] at h2
  rw [h1] at h2
  exact absurd h2 (by decide)

end LibAccSep3

#print axioms LibAccSep3.md6_zero
#print axioms LibAccSep3.six_f
#print axioms LibAccSep3.dc_z
#print axioms LibAccSep3.aff1
#print axioms LibAccSep3.md_mul0
#print axioms LibAccSep3.md_mul0r
#print axioms LibAccSep3.nz_l
#print axioms LibAccSep3.nz_r
#print axioms LibAccSep3.gsum_nz
#print axioms LibAccSep3.sw_z
#print axioms LibAccSep3.sw_cmul
#print axioms LibAccSep3.sw_false
#print axioms LibAccSep3.lay_aff
#print axioms LibAccSep3.dc_nz
#print axioms LibAccSep3.cb_nz
#print axioms LibAccSep3.bot_aff
#print axioms LibAccSep3.mid_aff
#print axioms LibAccSep3.top_aff
#print axioms LibAccSep3.add_sub_l
#print axioms LibAccSep3.sw_pad
#print axioms LibAccSep3.sep3

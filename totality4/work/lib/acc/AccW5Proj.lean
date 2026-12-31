/-
  lib/acc/AccW5Proj.lean — T46 shared library, P vs NP cell 5' (round 1529, S5-b step 5). One ACC0 formula f for the
  language "the width-5 layered graph of 25 (n + 2) bits has a path from 0 to 0" gives the 25 formulas that CompG needs:
  F (5 c + d) substitutes, for the variables of f, a first layer whose only edge is 0 -> c, the inputs y in the middle
  n layers, a last layer whose only edge is d -> 0, and false beyond (sg). Then evA y (F (5 c + d)) = rch y n c d,
  the depth grows by at most 1, the constructor count at most doubles and the moduli stay (subA of AccAFSubst).
    cst, sg, sg_cases, val_mid, val_first, val_last, val_out     the substituted layers
    rch_first, rch_last, w5_reduce                               rch through the added layers
    dp_sub, mod_sub, cA_sub                                      depth, moduli, size of a substitution
    w5_forms, comp_of_w5                                         CompG (AccG (fac M)) n (dd + 3) ((dd + 2) (2 (2 cA f * 25)) + 25)
  Lean 4 core only, hand proofs, no axioms.
-/
import lib.acc.AccFmSize
import lib.acc.AccAFSubst
namespace LibAccW5Proj
set_option autoImplicit false
open LibMod (md dv)
open LibAccDep2Sep (gsum)
open LibAccW5Reach (rch orN ed sh orN_congr orN_pick rch_add lt25)
open LibAccFmCirc (modP modPL rch_congr gle)
open LibAccFmSize (cA cL fac comp_of_formsM)
open LibAccW5SplitG (CompG AccG w5_monoG)
open LibAccAFSubst (subA subL ev_sub)
open Found.Pnp815 (AF AFL evA dpA dpL allA anyA)

/-- the constant formulas: an empty and (true) or an empty or (false). -/
def cst (b : Bool) : AF := cond b (.andG .nil) (.orG .nil)

theorem ev_cst (y : Nat → Bool) (b : Bool) : evA y (cst b) = b := by cases b <;> rfl

/-- the variable substituted for bit 25 q + r (r < 25) of the long input. -/
def sg (n c d : Nat) : Nat → Nat → AF
  | 0, r => cst (Nat.beq r c)
  | q + 1, r => cond (Nat.blt q n) (.var (25 * q + r)) (cst (Nat.beq q n && (Nat.beq (dv 5 r) d && Nat.beq (md 5 r) 0)))

def σ (n c d : Nat) (t : Nat) : AF := sg n c d (dv 25 t) (md 25 t)

theorem sg_cases (n c d : Nat) : ∀ q r, (∃ i, sg n c d q r = .var i) ∨ ∃ b, sg n c d q r = cst b
  | 0, _ => Or.inr ⟨_, rfl⟩
  | q + 1, r => by
    show (∃ i, cond (Nat.blt q n) (AF.var (25 * q + r)) (cst (Nat.beq q n && (Nat.beq (dv 5 r) d && Nat.beq (md 5 r) 0))) = AF.var i) ∨
      ∃ b, cond (Nat.blt q n) (AF.var (25 * q + r)) (cst (Nat.beq q n && (Nat.beq (dv 5 r) d && Nat.beq (md 5 r) 0))) = cst b
    cases Nat.blt q n with
    | true => exact Or.inl ⟨_, rfl⟩
    | false => exact Or.inr ⟨_, rfl⟩

def vv (y : Nat → Bool) (n c d : Nat) (t : Nat) : Bool := evA y (σ n c d t)

theorem dm25 (l i : Nat) (h : i < 25) : dv 25 (25 * l + i) = l ∧ md 25 (25 * l + i) = i :=
  ⟨(LibMod.md_unique h rfl).2, (LibMod.md_unique h rfl).1⟩

theorem val_at (y : Nat → Bool) (n c d l i : Nat) (h : i < 25) : vv y n c d (25 * l + i) = evA y (sg n c d l i) := by
  show evA y (sg n c d (dv 25 (25 * l + i)) (md 25 (25 * l + i))) = _
  rw [(dm25 l i h).1, (dm25 l i h).2]

theorem blt_of_lt {a b : Nat} (h : a < b) : Nat.blt a b = true := Nat.ble_eq_true_of_le h

theorem blt_self (a : Nat) : Nat.blt a a = false := by
  cases e : Nat.blt a a with
  | false => rfl
  | true => exact absurd (Nat.le_of_ble_eq_true e) (Nat.lt_irrefl a)

theorem blt_ge {a b : Nat} (h : b ≤ a) : Nat.blt a b = false := by
  cases e : Nat.blt a b with
  | false => rfl
  | true => exact absurd (Nat.lt_of_lt_of_le (Nat.le_of_ble_eq_true e) h) (Nat.lt_irrefl a)

theorem beq_ne_of_lt {a b : Nat} (h : b < a) : Nat.beq a b = false := by
  cases e : Nat.beq a b with
  | false => rfl
  | true => rw [LibMod.beq_true e] at h; exact absurd h (Nat.lt_irrefl b)

/-- beyond the 25 (n + 2) bits every substituted bit is false. -/
theorem val_out (y : Nat → Bool) (n c d t : Nat) (h : 25 * (n + 2) ≤ t) : vv y n c d t = false := by
  have sp := LibMod.spec 25 t
  have hr := LibMod.md_lt (Nat.zero_lt_succ 24) t
  have hq : n + 2 ≤ dv 25 t := by
    cases Nat.lt_or_ge (dv 25 t) (n + 2) with
    | inr g => exact g
    | inl l =>
      have : t < 25 * (n + 2) := by
        rw [sp]
        exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hr _) (Nat.mul_le_mul_left 25 l)
      exact absurd (Nat.lt_of_lt_of_le this h) (Nat.lt_irrefl t)
  show evA y (sg n c d (dv 25 t) (md 25 t)) = false
  match dv 25 t, hq with
  | q + 1, hq =>
    have hq' : n + 1 ≤ q := Nat.le_of_succ_le_succ hq
    show evA y (cond (Nat.blt q n) _ (cst (Nat.beq q n && _))) = false
    rw [blt_ge (Nat.le_trans (Nat.le_succ n) hq'), beq_ne_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self n) hq')]
    rfl

theorem pt5 (g : Nat → Bool) (h : Nat → Bool) (b : Nat) (hb : b < 5)
    (e : ∀ i, i < 5 → h i = (g i && Nat.beq i b)) : orN h 5 = g b := by
  rw [orN_congr h (fun i => g i && Nat.beq i b) 5 e]; exact orN_pick g b 5 hb

theorem and_comm' (a b : Bool) : (a && b) = (b && a) := by cases a <;> cases b <;> rfl

/-- the first added layer: rch through one layer from 0 is the bit of the edge 0 -> c'. -/
theorem rch_first (y : Nat → Bool) (n c d c' : Nat) (hc' : c' < 5) : rch (vv y n c d) 1 0 c' = Nat.beq c' c := by
  show orN (fun e => Nat.beq 0 e && ed (vv y n c d) 0 e c') 5 = _
  rw [pt5 (fun _ => ed (vv y n c d) 0 0 c') _ 0 (Nat.zero_lt_succ 4) (fun e _ => by
    cases e with
    | zero => show (true && _) = (_ && true); cases ed (vv y n c d) 0 0 c' <;> rfl
    | succ e => show false = (_ && false); cases ed (vv y n c d) 0 0 c' <;> rfl)]
  show vv y n c d (25 * 0 + 5 * 0 + c') = _
  rw [Nat.add_assoc, val_at y n c d 0 (5 * 0 + c') (lt25 0 c' (Nat.zero_lt_succ 4) hc')]
  show evA y (cst (Nat.beq (5 * 0 + c') c)) = _
  rw [ev_cst]
  show Nat.beq (0 + c') c = _
  rw [Nat.zero_add]

theorem val_last (y : Nat → Bool) (n c d e : Nat) (he : e < 5) : ed (vv y n c d) (n + 1) e 0 = Nat.beq e d := by
  show vv y n c d (25 * (n + 1) + 5 * e + 0) = _
  rw [Nat.add_assoc, val_at y n c d (n + 1) (5 * e + 0) (lt25 e 0 he (Nat.zero_lt_succ 4))]
  show evA y (cond (Nat.blt n n) _ (cst (Nat.beq n n && (Nat.beq (dv 5 (5 * e + 0)) d && Nat.beq (md 5 (5 * e + 0)) 0)))) = _
  rw [blt_self, LibMod.beq_self, (LibMod.md_unique (Nat.zero_lt_succ 4) (show 5 * e + 0 = 5 * e + 0 from rfl)).2,
    (LibMod.md_unique (Nat.zero_lt_succ 4) (show 5 * e + 0 = 5 * e + 0 from rfl)).1]
  show evA y (cst (Nat.beq e d && true)) = _
  rw [ev_cst]; cases Nat.beq e d <;> rfl

theorem val_mid (y : Nat → Bool) (n c d t : Nat) (ht : t < 25 * n) : sh (vv y n c d) 1 t = y t := by
  have sp := LibMod.spec 25 t
  have hr := LibMod.md_lt (Nat.zero_lt_succ 24) t
  have hq : dv 25 t < n := by
    cases Nat.lt_or_ge (dv 25 t) n with
    | inl l => exact l
    | inr g =>
      have : 25 * n ≤ t := by rw [sp]; exact Nat.le_trans (Nat.mul_le_mul_left 25 g) (Nat.le_add_right _ _)
      exact absurd (Nat.lt_of_lt_of_le ht this) (Nat.lt_irrefl t)
  show vv y n c d (25 * 1 + t) = y t
  have e : 25 * 1 + t = 25 * (dv 25 t + 1) + md 25 t := by
    have sp2 := LibMod.spec 25 t
    generalize md 25 t = r at sp2 ⊢
    generalize dv 25 t = q at sp2 ⊢
    rw [sp2]
    show 25 * 1 + (25 * q + r) = 25 * (q + 1) + r
    lib_nat
  rw [e, val_at y n c d _ _ hr]
  show evA y (cond (Nat.blt (dv 25 t) n) (AF.var (25 * dv 25 t + md 25 t)) _) = y t
  rw [blt_of_lt hq]
  show y (25 * dv 25 t + md 25 t) = y t
  rw [← sp]

/-- **w5_reduce.** Through the added first and last layers, reachability 0 -> 0 is reachability c -> d of y. -/
theorem w5_reduce (y : Nat → Bool) (n c d : Nat) (hc : c < 5) (hd : d < 5) :
    rch (vv y n c d) (n + 2) 0 0 = rch y n c d := by
  show orN (fun e => rch (vv y n c d) (n + 1) 0 e && ed (vv y n c d) (n + 1) e 0) 5 = _
  rw [pt5 (fun e => rch (vv y n c d) (n + 1) 0 e) _ d hd (fun e he => by rw [val_last y n c d e he])]
  rw [Nat.add_comm n 1, rch_add (vv y n c d) 1 n 0 d hd]
  rw [pt5 (fun c' => rch (sh (vv y n c d) 1) n c' d) _ c hc (fun c' hc' => by
    rw [rch_first y n c d c' hc']; exact and_comm' _ _)]
  exact rch_congr _ _ n c d hd (fun t ht => val_mid y n c d t ht)

/-! ## Depth, moduli and size of a substitution -/

theorem max_le' (a b c : Nat) (ha : a ≤ c) (hb : b ≤ c) : Nat.max a b ≤ c := by
  show (@ite _ (a ≤ b) (Nat.decLe a b) b a) ≤ c
  cases Nat.decLe a b with
  | isTrue _ => exact hb
  | isFalse _ => exact ha

mutual
theorem dp_sub (σ' : Nat → AF) (B : Nat) (hB : ∀ i, dpA (σ' i) ≤ B) : ∀ f : AF, dpA (subA σ' f) ≤ dpA f + B
  | .var i => by show dpA (σ' i) ≤ 0 + B; rw [Nat.zero_add]; exact hB i
  | .neg f => dp_sub σ' B hB f
  | .andG l => by
    show dpL (subL σ' l) + 1 ≤ dpL l + 1 + B
    rw [Nat.add_right_comm]; exact Nat.succ_le_succ (dpL_sub σ' B hB l)
  | .orG l => by
    show dpL (subL σ' l) + 1 ≤ dpL l + 1 + B
    rw [Nat.add_right_comm]; exact Nat.succ_le_succ (dpL_sub σ' B hB l)
  | .modG _ l => by
    show dpL (subL σ' l) + 1 ≤ dpL l + 1 + B
    rw [Nat.add_right_comm]; exact Nat.succ_le_succ (dpL_sub σ' B hB l)
theorem dpL_sub (σ' : Nat → AF) (B : Nat) (hB : ∀ i, dpA (σ' i) ≤ B) : ∀ l : AFL, dpL (subL σ' l) ≤ dpL l + B
  | .nil => Nat.zero_le _
  | .cons f l => by
    show Nat.max (dpA (subA σ' f)) (dpL (subL σ' l)) ≤ Nat.max (dpA f) (dpL l) + B
    exact max_le' _ _ _
      (Nat.le_trans (dp_sub σ' B hB f) (Nat.add_le_add_right (LibAccFmTab.le_max_l _ _) B))
      (Nat.le_trans (dpL_sub σ' B hB l) (Nat.add_le_add_right (LibAccFmTab.le_max_r _ _) B))
end

mutual
theorem mod_sub (P : Nat → Prop) (σ' : Nat → AF) (hσ : ∀ i, modP P (σ' i)) : ∀ f : AF, modP P f → modP P (subA σ' f)
  | .var i, _ => hσ i
  | .neg f, h => mod_sub P σ' hσ f h
  | .andG l, h => modL_sub P σ' hσ l h
  | .orG l, h => modL_sub P σ' hσ l h
  | .modG _ l, h => ⟨h.1, modL_sub P σ' hσ l h.2⟩
theorem modL_sub (P : Nat → Prop) (σ' : Nat → AF) (hσ : ∀ i, modP P (σ' i)) : ∀ l : AFL, modPL P l → modPL P (subL σ' l)
  | .nil, _ => True.intro
  | .cons f l, h => ⟨mod_sub P σ' hσ f h.1, modL_sub P σ' hσ l h.2⟩
end

theorem ar1 (x a : Nat) (h : x ≤ 2 * a) : x + 1 ≤ 2 * (a + 1) := Nat.le_succ_of_le (Nat.succ_le_succ h)

mutual
theorem cA_sub (σ' : Nat → AF) (hσ : ∀ i, cA (σ' i) ≤ 2) : ∀ f : AF, cA (subA σ' f) ≤ 2 * cA f
  | .var i => hσ i
  | .neg f => ar1 _ _ (cA_sub σ' hσ f)
  | .andG l => ar1 _ _ (cL_sub σ' hσ l)
  | .orG l => ar1 _ _ (cL_sub σ' hσ l)
  | .modG _ l => ar1 _ _ (cL_sub σ' hσ l)
theorem cL_sub (σ' : Nat → AF) (hσ : ∀ i, cA (σ' i) ≤ 2) : ∀ l : AFL, cL (subL σ' l) ≤ 2 * cL l
  | .nil => Nat.le_succ 1
  | .cons f l => ar1 _ (cA f + cL l) (Nat.le_trans (Nat.add_le_add (cA_sub σ' hσ f) (cL_sub σ' hσ l))
      (Nat.le_of_eq (by generalize cA f = a; generalize cL l = b; lib_nat)))
end

theorem sg_dp (n c d q r : Nat) : dpA (sg n c d q r) ≤ 1 := by
  cases sg_cases n c d q r with
  | inl h => match h with | ⟨i, e⟩ => rw [e]; exact Nat.zero_le 1
  | inr h => match h with | ⟨b, e⟩ => rw [e]; cases b <;> exact Nat.le_refl 1

theorem sg_cA (n c d q r : Nat) : cA (sg n c d q r) ≤ 2 := by
  cases sg_cases n c d q r with
  | inl h => match h with | ⟨i, e⟩ => rw [e]; exact Nat.le_succ 1
  | inr h => match h with | ⟨b, e⟩ => rw [e]; cases b <;> exact Nat.le_refl 2

theorem sg_mod (P : Nat → Prop) (n c d q r : Nat) : modP P (sg n c d q r) := by
  cases sg_cases n c d q r with
  | inl h => match h with | ⟨i, e⟩ => rw [e]; exact True.intro
  | inr h => match h with | ⟨b, e⟩ => rw [e]; cases b <;> exact True.intro

/-- the 25 formulas. -/
def F5 (n : Nat) (f : AF) (k : Nat) : AF := subA (σ n (dv 5 k) (md 5 k)) f

/-- **w5_forms.** F5 (5 c + d) computes rch y n c d when f decides 0 -> 0 reachability on 25 (n + 2) bits. -/
theorem w5_forms (n : Nat) (f : AF)
    (hf : ∀ v : Nat → Bool, (∀ t, 25 * (n + 2) ≤ t → v t = false) → evA v f = rch v (n + 2) 0 0) :
    ∀ c d, c < 5 → d < 5 → ∀ y, evA y (F5 n f (5 * c + d)) = rch y n c d := by
  intro c d hc hd y
  have u := LibMod.md_unique hd (show 5 * c + d = 5 * c + d from rfl)
  show evA y (subA (σ n (dv 5 (5 * c + d)) (md 5 (5 * c + d))) f) = _
  rw [u.1, u.2, ev_sub]
  show evA (vv y n c d) f = _
  rw [hf (vv y n c d) (fun t ht => val_out y n c d t ht)]
  exact w5_reduce y n c d hc hd

theorem gsum_const (C : Nat) : ∀ N, gsum (fun _ => C) N = C * N
  | 0 => rfl
  | N + 1 => by show gsum (fun _ => C) N + C = C * N + C; rw [gsum_const C N]

/-- **comp_of_w5.** An ACC0 formula f of depth at most dd with moduli at most M deciding 0 -> 0 reachability on
    25 (n + 2) bits gives a CompG (AccG (fac M)) circuit for width-5 reachability on n layers with dd + 3 layers and
    at most (dd + 2) (2 (2 cA f * 25)) + 25 wires. -/
theorem comp_of_w5 (M n dd : Nat) (f : AF) (hn : 0 < n) (hd : dpA f ≤ dd) (hm : modP (fun m => m ≤ M) f)
    (hf : ∀ v : Nat → Bool, (∀ t, 25 * (n + 2) ≤ t → v t = false) → evA v f = rch v (n + 2) 0 0) :
    CompG (AccG (fac M)) n (dd + 3) ((dd + 2) * (2 * (2 * cA f * 25)) + 25) := by
  have h := comp_of_formsM M n (dd + 1) (F5 n f) hn
    (fun k _ => Nat.le_trans (dp_sub _ 1 (fun t => sg_dp _ _ _ _ _) f) (Nat.add_le_add_right hd 1))
    (fun k _ => mod_sub _ _ (fun t => sg_mod _ _ _ _ _ _) f hm) (w5_forms n f hf)
  refine w5_monoG (AccG (fac M)) n _ _ (dd + 3) _ h (Nat.le_refl _) ?_
  have s : gsum (fun k => cA (F5 n f k)) 25 ≤ 2 * cA f * 25 := by
    rw [← gsum_const (2 * cA f) 25]
    exact gle _ _ 25 (fun k _ => cA_sub _ (fun t => sg_cA _ _ _ _ _) f)
  exact Nat.add_le_add_right (Nat.mul_le_mul_left (dd + 2) (Nat.mul_le_mul_left 2 s)) 25

end LibAccW5Proj

#print axioms LibAccW5Proj.ev_cst
#print axioms LibAccW5Proj.sg_cases
#print axioms LibAccW5Proj.dm25
#print axioms LibAccW5Proj.val_at
#print axioms LibAccW5Proj.blt_of_lt
#print axioms LibAccW5Proj.blt_self
#print axioms LibAccW5Proj.blt_ge
#print axioms LibAccW5Proj.beq_ne_of_lt
#print axioms LibAccW5Proj.val_out
#print axioms LibAccW5Proj.pt5
#print axioms LibAccW5Proj.and_comm'
#print axioms LibAccW5Proj.rch_first
#print axioms LibAccW5Proj.val_last
#print axioms LibAccW5Proj.val_mid
#print axioms LibAccW5Proj.w5_reduce
#print axioms LibAccW5Proj.max_le'
#print axioms LibAccW5Proj.dp_sub
#print axioms LibAccW5Proj.dpL_sub
#print axioms LibAccW5Proj.mod_sub
#print axioms LibAccW5Proj.modL_sub
#print axioms LibAccW5Proj.ar1
#print axioms LibAccW5Proj.cA_sub
#print axioms LibAccW5Proj.cL_sub
#print axioms LibAccW5Proj.sg_dp
#print axioms LibAccW5Proj.sg_cA
#print axioms LibAccW5Proj.sg_mod
#print axioms LibAccW5Proj.w5_forms
#print axioms LibAccW5Proj.gsum_const
#print axioms LibAccW5Proj.comp_of_w5

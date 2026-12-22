import lib.acc.AccTriple
/-
  lib/acc/AccTopTab.lean — T46 shared library, P vs NP cell 5' (round 326, wall W53: general top accepting set).
  MOD_6 ∘ MOD_2 formulas with an arbitrary top function F : Z_6 → Bool (ComputesT: F (w0 + Σ w_i · parity_i mod 6)
  = [|x| ≡ 0 mod 5]). Over F_3 the output is H(u, g) with u = (−1)^v a single character (the mod-2 part of the top sum
  is one parity, parity_T) and g = z3(v) a sum of s + 1 characters (AccFormTab.ev_chars); every function of
  (v mod 2, v mod 3) is H(u, g) = (2 + 2u) Q_0(g) + (2 + u) Q_1(g) with Q_e quadratic by Lagrange over F_3 (top_val).
  So the MOD_5 table is a sum of 4 (1 + m + m^2) characters, m = s + 1 (top_tab, len_top), and with the Walsh count
  (AccModTBridge.nz_ge, AccWalshCount5.nz_count) top_lb: C(n, b + i) ≤ 4 (1 + m + m^2) + 1 for some i ∈ {1..4},
  n = a + b + 4.
    ComputesT, hv, Hform, pm6, z36, top_val, E_app, E_prod, E_one, E_const, parT, pm_v, oneL, QL, P0L, P1L, topL,
    top_ev, top_tab, lenQ, len_top, top_lb
  Lean 4 core only, proofs by hand, no axioms.
-/
namespace LibAccTopTab
open LibMod
open LibAccMod2Affine (sw)
open Found.Pnp2466 (Tab tadd tsc W chiT sumChi zadd zmul nz nz_sum)
open Found.Pnp2466.Z3
open Found.Pnp2467 (tmul prodL sum_app sum_prod len_app len_prod)
open Found.Pnp2504 (mbit modT)
open LibAccFormTab (FZ ev ev_tadd ev_tsc ev_tmul ev_zero tab_ext ind pm pm_add pm_md ev_chiT ev_modT z3 z3_md gsum asum v
  gsum_md2 chars ev_chars sw_zero_ind len_map)
open LibAccTriple (sw_acongr md2_sw md2_ind)
open LibAccWalshCount5 (ch nzc nz_count)
open LibAccModTBridge (nz_ge)

/-- the formula computes MOD_5 with top function F. -/
def ComputesT (n : Nat) (F : Nat → Bool) (w0 : Nat) (Gs : List (Prod Nat (Nat → Bool))) : Prop :=
  ∀ x : Nat → Bool, F (md 6 (v n w0 Gs x)) = Nat.beq (md 5 (sw (fun _ => 1) x n)) 0

def hv (b : Bool) : FZ := cond b a0 a1

/-- H(u, g) = (2 + 2u) Q_0(g) + (2 + u) Q_1(g), Q_e(g) = h_e0 + (h_e2 − h_e1) g + 2 (h_e0 + h_e1 + h_e2) g^2. -/
def Hform (F : Nat → Bool) (u g : FZ) : FZ :=
  zadd (zmul (zadd a2 (zmul a2 u))
      (zadd (hv (F 0)) (zadd (zmul (zadd (hv (F 2)) (zmul a2 (hv (F 4)))) g)
        (zmul (zmul a2 (zadd (hv (F 0)) (zadd (hv (F 4)) (hv (F 2))))) (zmul g g)))))
    (zmul (zadd a2 u)
      (zadd (hv (F 3)) (zadd (zmul (zadd (hv (F 5)) (zmul a2 (hv (F 1)))) g)
        (zmul (zmul a2 (zadd (hv (F 3)) (zadd (hv (F 1)) (hv (F 5))))) (zmul g g)))))

theorem pm6 (r q : Nat) : pm (r + 6 * q) = pm r := by
  rw [pm_md, show r + 6 * q = r + 2 * (3 * q) by lib_nat, md_add_mul (by decide : 0 < 2), ← pm_md]

theorem z36 (r q : Nat) : z3 (r + 6 * q) = z3 r := by
  rw [z3_md, show r + 6 * q = r + 3 * (2 * q) by lib_nat, md_add_mul (by decide : 0 < 3), ← z3_md]

/-- **Every function of v mod 6 is H(pm v, z3 v).** -/
theorem top_val (F : Nat → Bool) (v : Nat) : hv (F (md 6 v)) = Hform F (pm v) (z3 v) := by
  have e := spec 6 v
  have hr := md_lt (by decide : 0 < 6) v
  have k : pm v = pm (md 6 v) ∧ z3 v = z3 (md 6 v) := by
    conv => lhs; rw [e]
    conv => rhs; rw [e]
    rw [Nat.add_comm (6 * dv 6 v), pm6, z36, md_add_mul (by decide : 0 < 6), md_of_lt (by decide : 0 < 6) hr]
    exact ⟨rfl, rfl⟩
  rw [k.1, k.2]
  generalize md 6 v = r at hr
  match r, hr with
  | 0, _ => unfold Hform; cases F 0 <;> cases F 1 <;> cases F 2 <;> cases F 3 <;> cases F 4 <;> cases F 5 <;> rfl
  | 1, _ => unfold Hform; cases F 0 <;> cases F 1 <;> cases F 2 <;> cases F 3 <;> cases F 4 <;> cases F 5 <;> rfl
  | 2, _ => unfold Hform; cases F 0 <;> cases F 1 <;> cases F 2 <;> cases F 3 <;> cases F 4 <;> cases F 5 <;> rfl
  | 3, _ => unfold Hform; cases F 0 <;> cases F 1 <;> cases F 2 <;> cases F 3 <;> cases F 4 <;> cases F 5 <;> rfl
  | 4, _ => unfold Hform; cases F 0 <;> cases F 1 <;> cases F 2 <;> cases F 3 <;> cases F 4 <;> cases F 5 <;> rfl
  | 5, _ => unfold Hform; cases F 0 <;> cases F 1 <;> cases F 2 <;> cases F 3 <;> cases F 4 <;> cases F 5 <;> rfl
  | k + 6, hk => exact absurd hk (fun e => Nat.not_lt_zero k (Nat.lt_of_add_lt_add_right (show k + 6 < 0 + 6 from e)))

theorem E_app (n : Nat) (x : Nat → Bool) (A B : List (Prod FZ (Nat → Bool))) :
    ev n (sumChi n (A ++ B)) x = zadd (ev n (sumChi n A) x) (ev n (sumChi n B) x) := by
  rw [sum_app, ev_tadd]

theorem E_prod (n : Nat) (x : Nat → Bool) (A B : List (Prod FZ (Nat → Bool))) :
    ev n (sumChi n (prodL A B)) x = zmul (ev n (sumChi n A) x) (ev n (sumChi n B) x) := by
  rw [sum_prod, ev_tmul]

theorem E_one (n : Nat) (x : Nat → Bool) (c : FZ) (S : Nat → Bool) :
    ev n (sumChi n [(c, S)]) x = zmul c (pm (sw (ind S) x n)) := by
  show ev n (tadd n (tsc c n (chiT n S)) (sumChi n [])) x = _
  rw [ev_tadd, ev_tsc, ev_chiT]
  show zadd _ (ev n (Found.Pnp2466.zero n) x) = _
  rw [ev_zero]
  generalize zmul c (pm (sw (ind S) x n)) = z
  cases z <;> rfl

theorem E_const (n : Nat) (x : Nat → Bool) (c : FZ) : ev n (sumChi n [(c, fun _ => false)]) x = c := by
  rw [E_one, sw_zero_ind]
  cases c <;> rfl

/-- the parity set of the top sum. -/
def parT (Gs : List (Prod Nat (Nat → Bool))) (k : Nat) : Bool := Nat.beq (md 2 (asum Gs k)) 1

theorem pm_v (n w0 : Nat) (Gs : List (Prod Nat (Nat → Bool))) (x : Nat → Bool) :
    pm (v n w0 Gs x) = zmul (pm w0) (pm (sw (ind (parT Gs)) x n)) := by
  show pm (w0 + gsum n x Gs) = _
  rw [pm_add, pm_md (gsum n x Gs), gsum_md2, md2_sw, sw_acongr (fun j => md 2 (asum Gs j)) (ind (parT Gs)) x n
    (fun j _ => md2_ind _), ← pm_md]

def oneL (c : FZ) : List (Prod FZ (Nat → Bool)) := [(c, fun _ => false)]

def QL (h0 h1 h2 : FZ) (C : List (Prod FZ (Nat → Bool))) : List (Prod FZ (Nat → Bool)) :=
  oneL h0 ++ (prodL (oneL (zadd h2 (zmul a2 h1))) C ++ prodL (oneL (zmul a2 (zadd h0 (zadd h1 h2)))) (prodL C C))

def P0L (U : List (Prod FZ (Nat → Bool))) : List (Prod FZ (Nat → Bool)) := oneL a2 ++ prodL (oneL a2) U

def P1L (U : List (Prod FZ (Nat → Bool))) : List (Prod FZ (Nat → Bool)) := oneL a2 ++ U

def topL (F : Nat → Bool) (w0 : Nat) (Gs : List (Prod Nat (Nat → Bool))) : List (Prod FZ (Nat → Bool)) :=
  prodL (P0L [(pm w0, parT Gs)]) (QL (hv (F 0)) (hv (F 4)) (hv (F 2)) (chars w0 Gs))
    ++ prodL (P1L [(pm w0, parT Gs)]) (QL (hv (F 3)) (hv (F 1)) (hv (F 5)) (chars w0 Gs))

theorem top_ev (n : Nat) (F : Nat → Bool) (w0 : Nat) (Gs : List (Prod Nat (Nat → Bool))) (x : Nat → Bool) :
    ev n (sumChi n (topL F w0 Gs)) x = Hform F (pm (v n w0 Gs x)) (z3 (v n w0 Gs x)) := by
  unfold topL P0L P1L QL oneL
  repeat (first | rw [E_app] | rw [E_prod])
  repeat rw [E_const]
  rw [E_one, ev_chars, pm_v]
  rfl

/-- **The MOD_5 table is a sum of the characters of topL.** -/
theorem top_tab (n : Nat) (F : Nat → Bool) (w0 : Nat) (Gs : List (Prod Nat (Nat → Bool))) (hf : ComputesT n F w0 Gs) :
    modT 5 n 0 = sumChi n (topL F w0 Gs) :=
  tab_ext n _ _ (fun x => by
    rw [ev_modT, top_ev, ← top_val]
    show cond (Nat.beq ((0 + sw (fun _ => 1) x n) % 5) 0) a0 a1 = hv (F (md 6 (v n w0 Gs x)))
    rw [Nat.zero_add, LibNatMod.mod_eq_md (by decide : 0 < 5), ← hf x]
    rfl)

theorem lenQ (h0 h1 h2 : FZ) (C : List (Prod FZ (Nat → Bool))) :
    (QL h0 h1 h2 C).length = 1 + (1 * C.length + 1 * (C.length * C.length)) := by
  unfold QL
  rw [len_app, len_app, len_prod, len_prod, len_prod]
  rfl

theorem len_top (F : Nat → Bool) (w0 : Nat) (Gs : List (Prod Nat (Nat → Bool))) :
    (topL F w0 Gs).length = 4 * (1 + (Gs.length + 1) + (Gs.length + 1) * (Gs.length + 1)) := by
  have hc : (chars w0 Gs).length = Gs.length + 1 := by
    show (Gs.map (fun p => (z3 p.1, p.2))).length + 1 = Gs.length + 1
    rw [len_map]
  unfold topL
  rw [len_app, len_prod, len_prod, lenQ, lenQ, hc]
  show (1 + (1 * 1)) * _ + (1 + 1) * _ = _
  generalize Gs.length + 1 = m
  lib_nat

/-- **Size bound for MOD_6 ∘ MOD_2 formulas with an arbitrary top function: s gates computing MOD_5 on
  n = a + b + 4 bits give C(n, b + i) ≤ 4 (1 + m + m^2) + 1, m = s + 1, for some i ∈ {1, 2, 3, 4}.** -/
theorem top_lb (a b w0 : Nat) (F : Nat → Bool) (Gs : List (Prod Nat (Nat → Bool))) (hf : ComputesT (a + b + 4) F w0 Gs) :
    ch (a + b + 4) (b + 1) ≤ 4 * (1 + (Gs.length + 1) + (Gs.length + 1) * (Gs.length + 1)) + 1
      ∨ ch (a + b + 4) (b + 1 + 1) ≤ 4 * (1 + (Gs.length + 1) + (Gs.length + 1) * (Gs.length + 1)) + 1
      ∨ ch (a + b + 4) (b + 2 + 1) ≤ 4 * (1 + (Gs.length + 1) + (Gs.length + 1) * (Gs.length + 1)) + 1
      ∨ ch (a + b + 4) (b + 3 + 1) ≤ 4 * (1 + (Gs.length + 1) + (Gs.length + 1) * (Gs.length + 1)) + 1 := by
  have k : nzc (a + b + 4) ≤ 4 * (1 + (Gs.length + 1) + (Gs.length + 1) * (Gs.length + 1)) + 1 := by
    have q := nz_sum (a + b + 4) (topL F w0 Gs)
    rw [← top_tab (a + b + 4) F w0 Gs hf, len_top] at q
    exact Nat.le_trans (nz_ge _) (Nat.add_le_add_right q 1)
  match nz_count a b with
  | Or.inl r => exact Or.inl (Nat.le_trans r k)
  | Or.inr (Or.inl r) => exact Or.inr (Or.inl (Nat.le_trans r k))
  | Or.inr (Or.inr (Or.inl r)) => exact Or.inr (Or.inr (Or.inl (Nat.le_trans r k)))
  | Or.inr (Or.inr (Or.inr r)) => exact Or.inr (Or.inr (Or.inr (Nat.le_trans r k)))

end LibAccTopTab

#print axioms LibAccTopTab.pm6
#print axioms LibAccTopTab.z36
#print axioms LibAccTopTab.top_val
#print axioms LibAccTopTab.E_app
#print axioms LibAccTopTab.E_prod
#print axioms LibAccTopTab.E_one
#print axioms LibAccTopTab.E_const
#print axioms LibAccTopTab.pm_v
#print axioms LibAccTopTab.top_ev
#print axioms LibAccTopTab.top_tab
#print axioms LibAccTopTab.lenQ
#print axioms LibAccTopTab.len_top
#print axioms LibAccTopTab.top_lb

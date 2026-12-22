import lib.acc.AccTopTab
/-
  lib/acc/AccMidTab.lean — T46 shared library, P vs NP cell 5' (round 331, wall W56 (c): depth 3). Depth-3 MOD_6
  formulas over parities: middle gates are MOD_6 ∘ MOD_2 formulas with arbitrary top functions F_j (AccTopTab), their
  0/1 outputs M_j feed the top sum v = w0 + Σ_j w_j M_j, and the output is T (v mod 6) for an arbitrary T (ComputesD3).
  Over F_3 each M_j is a character sum midL (1 + |topL| characters, ev_mid), so z3(v) is a character sum GL (ev_GL)
  and (−1)^v = Π_j (1 + (pm w_j − 1) M_j) is a character sum UL (ev_UL); with AccTopTab.top_val the MOD_5 table is the
  character sum D3L (d3_tab), and d3_lb: C(n, b + i) ≤ |D3L| + 1 for some i ∈ {1..4}, n = a + b + 4.
    MidT, mval, msum, vtop, ComputesD3, midL, z3_bit, ev_mid, GL, ev_GL, pm_bit, UL, ev_UL, D3L, ev_D3, d3_tab, d3_lb
  Lean 4 core only, proofs by hand, no axioms.
-/
namespace LibAccMidTab
open LibMod
open LibAccMod2Affine (sw)
open Found.Pnp2466 (Tab sumChi zadd zmul nz nz_sum)
open Found.Pnp2466.Z3
open Found.Pnp2467 (prodL)
open Found.Pnp2504 (mbit modT)
open LibAccFormTab (FZ ev ev_modT tab_ext pm pm_add z3 z3_add z3_mul v)
open LibAccTopTab (hv Hform top_val E_app E_prod E_const oneL QL P0L P1L topL top_ev)
open LibAccWalshCount5 (ch nzc nz_count)
open LibAccModTBridge (nz_ge)

/-- a middle gate: weight w_j, top function F_j, constant and parity gates of its MOD_6 ∘ MOD_2 formula. -/
abbrev MidT := Prod Nat (Prod (Nat → Bool) (Prod Nat (List (Prod Nat (Nat → Bool)))))

def mval (n : Nat) (y : Nat → Bool) (m : MidT) : Nat := cond (m.2.1 (md 6 (v n m.2.2.1 m.2.2.2 y))) 1 0

def msum (n : Nat) (y : Nat → Bool) : List MidT → Nat
  | [] => 0
  | m :: Ms => m.1 * mval n y m + msum n y Ms

def vtop (n : Nat) (y : Nat → Bool) (w0 : Nat) (Ms : List MidT) : Nat := w0 + msum n y Ms

def ComputesD3 (n : Nat) (T : Nat → Bool) (w0 : Nat) (Ms : List MidT) : Prop :=
  ∀ y : Nat → Bool, T (md 6 (vtop n y w0 Ms)) = Nat.beq (md 5 (sw (fun _ => 1) y n)) 0

def midL (m : MidT) : List (Prod FZ (Nat → Bool)) := oneL a1 ++ prodL (oneL a2) (topL m.2.1 m.2.2.1 m.2.2.2)

theorem z3_bit (b : Bool) : zadd a1 (zmul a2 (hv b)) = z3 (cond b 1 0) := by cases b <;> rfl

theorem ev_mid (n : Nat) (y : Nat → Bool) (m : MidT) : ev n (sumChi n (midL m)) y = z3 (mval n y m) := by
  unfold midL oneL
  rw [E_app, E_const, E_prod, E_const, top_ev, ← top_val]
  exact z3_bit _

def GL (w0 : Nat) : List MidT → List (Prod FZ (Nat → Bool))
  | [] => oneL (z3 w0)
  | m :: Ms => prodL (oneL (z3 m.1)) (midL m) ++ GL w0 Ms

theorem ev_GL (n : Nat) (y : Nat → Bool) (w0 : Nat) : ∀ Ms, ev n (sumChi n (GL w0 Ms)) y = z3 (vtop n y w0 Ms)
  | [] => by
    show ev n (sumChi n (oneL (z3 w0))) y = z3 (w0 + 0)
    unfold oneL; rw [E_const]; rfl
  | m :: Ms => by
    show ev n (sumChi n (prodL (oneL (z3 m.1)) (midL m) ++ GL w0 Ms)) y = z3 (w0 + (m.1 * mval n y m + msum n y Ms))
    unfold oneL
    rw [E_app, E_prod, E_const, ev_mid, ev_GL n y w0 Ms]
    show _ = z3 (w0 + (m.1 * mval n y m + msum n y Ms))
    rw [show w0 + (m.1 * mval n y m + msum n y Ms) = m.1 * mval n y m + (w0 + msum n y Ms) by lib_nat, z3_add, z3_mul]
    rfl

theorem pm_bit (w : Nat) (b : Bool) : pm (w * cond b 1 0) = zadd a1 (zmul (zadd (pm w) a2) (z3 (cond b 1 0))) := by
  cases b
  · show pm (w * 0) = zadd a1 (zmul (zadd (pm w) a2) a0)
    rw [Nat.mul_zero]
    cases pm w <;> rfl
  · show pm (w * 1) = zadd a1 (zmul (zadd (pm w) a2) a1)
    rw [Nat.mul_one]
    cases pm w <;> rfl

def UL (w0 : Nat) : List MidT → List (Prod FZ (Nat → Bool))
  | [] => oneL (pm w0)
  | m :: Ms => prodL (oneL a1 ++ prodL (oneL (zadd (pm m.1) a2)) (midL m)) (UL w0 Ms)

theorem ev_UL (n : Nat) (y : Nat → Bool) (w0 : Nat) : ∀ Ms, ev n (sumChi n (UL w0 Ms)) y = pm (vtop n y w0 Ms)
  | [] => by
    show ev n (sumChi n (oneL (pm w0))) y = pm (w0 + 0)
    unfold oneL; rw [E_const]; rfl
  | m :: Ms => by
    show ev n (sumChi n (prodL (oneL a1 ++ prodL (oneL (zadd (pm m.1) a2)) (midL m)) (UL w0 Ms))) y
      = pm (w0 + (m.1 * mval n y m + msum n y Ms))
    unfold oneL
    rw [E_prod, E_app, E_const, E_prod, E_const, ev_mid, ev_UL n y w0 Ms]
    show _ = pm (w0 + (m.1 * mval n y m + msum n y Ms))
    rw [show w0 + (m.1 * mval n y m + msum n y Ms) = m.1 * mval n y m + (w0 + msum n y Ms) by lib_nat, pm_add]
    show _ = zmul (pm (m.1 * cond (m.2.1 (md 6 (v n m.2.2.1 m.2.2.2 y))) 1 0)) _
    rw [pm_bit]
    rfl

def D3L (T : Nat → Bool) (w0 : Nat) (Ms : List MidT) : List (Prod FZ (Nat → Bool)) :=
  prodL (P0L (UL w0 Ms)) (QL (hv (T 0)) (hv (T 4)) (hv (T 2)) (GL w0 Ms))
    ++ prodL (P1L (UL w0 Ms)) (QL (hv (T 3)) (hv (T 1)) (hv (T 5)) (GL w0 Ms))

theorem ev_D3 (n : Nat) (T : Nat → Bool) (w0 : Nat) (Ms : List MidT) (y : Nat → Bool) :
    ev n (sumChi n (D3L T w0 Ms)) y = Hform T (pm (vtop n y w0 Ms)) (z3 (vtop n y w0 Ms)) := by
  unfold D3L P0L P1L QL oneL
  repeat (first | rw [E_app] | rw [E_prod])
  repeat rw [E_const]
  rw [ev_UL, ev_GL]
  rfl

/-- **The MOD_5 table is the character sum D3L.** -/
theorem d3_tab (n : Nat) (T : Nat → Bool) (w0 : Nat) (Ms : List MidT) (hf : ComputesD3 n T w0 Ms) :
    modT 5 n 0 = sumChi n (D3L T w0 Ms) :=
  tab_ext n _ _ (fun y => by
    rw [ev_modT, ev_D3, ← top_val]
    show cond (Nat.beq ((0 + sw (fun _ => 1) y n) % 5) 0) a0 a1 = hv (T (md 6 (vtop n y w0 Ms)))
    rw [Nat.zero_add, LibNatMod.mod_eq_md (by decide : 0 < 5), ← hf y]
    rfl)

/-- **Depth-3 bound: C(n, b + i) ≤ |D3L| + 1 for some i ∈ {1..4}, n = a + b + 4.** -/
theorem d3_lb (a b w0 : Nat) (T : Nat → Bool) (Ms : List MidT) (hf : ComputesD3 (a + b + 4) T w0 Ms) :
    ch (a + b + 4) (b + 1) ≤ (D3L T w0 Ms).length + 1 ∨ ch (a + b + 4) (b + 1 + 1) ≤ (D3L T w0 Ms).length + 1
      ∨ ch (a + b + 4) (b + 2 + 1) ≤ (D3L T w0 Ms).length + 1 ∨ ch (a + b + 4) (b + 3 + 1) ≤ (D3L T w0 Ms).length + 1 := by
  have k : nzc (a + b + 4) ≤ (D3L T w0 Ms).length + 1 := by
    have q := nz_sum (a + b + 4) (D3L T w0 Ms)
    rw [← d3_tab (a + b + 4) T w0 Ms hf] at q
    exact Nat.le_trans (nz_ge _) (Nat.add_le_add_right q 1)
  match nz_count a b with
  | Or.inl r => exact Or.inl (Nat.le_trans r k)
  | Or.inr (Or.inl r) => exact Or.inr (Or.inl (Nat.le_trans r k))
  | Or.inr (Or.inr (Or.inl r)) => exact Or.inr (Or.inr (Or.inl (Nat.le_trans r k)))
  | Or.inr (Or.inr (Or.inr r)) => exact Or.inr (Or.inr (Or.inr (Nat.le_trans r k)))

end LibAccMidTab

#print axioms LibAccMidTab.z3_bit
#print axioms LibAccMidTab.ev_mid
#print axioms LibAccMidTab.ev_GL
#print axioms LibAccMidTab.pm_bit
#print axioms LibAccMidTab.ev_UL
#print axioms LibAccMidTab.ev_D3
#print axioms LibAccMidTab.d3_tab
#print axioms LibAccMidTab.d3_lb

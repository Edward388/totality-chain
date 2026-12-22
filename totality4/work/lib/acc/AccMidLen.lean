import lib.acc.AccMidTab
/-
  lib/acc/AccMidLen.lean — T46 shared library, P vs NP cell 5' (round 332, wall W56 (c)). Size bounds for the depth-3
  character sum D3L of AccMidTab: with every middle formula having at most s1 gates (okS), each middle character list
  has length ≤ K s1 = 1 + 4 (1 + (s1+1) + (s1+1)^2) (len_mid), |UL| ≤ (1 + K)^{s2} (len_UL), |GL| ≤ s2 K + 1 (len_GL),
  and |D3L| ≤ 2 (1 + (1+K)^{s2}) (1 + G + G^2) with G = s2 K + 1 (len_D3); d3_lbB restates AccMidTab.d3_lb with this
  bound BD3 s1 s2.
    KK, okS, pwr, len_mid, len_UL, len_GL, len_D3, BD3, d3_lbB
  Lean 4 core only, proofs by hand, no axioms.
-/
namespace LibAccMidLen
open Found.Pnp2466 (zadd zmul)
open Found.Pnp2466.Z3
open Found.Pnp2467 (prodL len_app len_prod)
open LibAccFormTab (FZ z3 pm)
open LibAccTopTab (oneL QL P0L P1L topL len_top lenQ)
open LibAccMidTab (MidT ComputesD3 midL GL UL D3L d3_lb)
open LibAccWalshCount5 (ch)

def KK (s1 : Nat) : Nat := 1 + 4 * (1 + (s1 + 1) + (s1 + 1) * (s1 + 1))

def okS (s1 : Nat) : List MidT → Prop
  | [] => True
  | m :: Ms => m.2.2.2.length ≤ s1 ∧ okS s1 Ms

def pwr (b : Nat) : Nat → Nat
  | 0 => 1
  | e + 1 => b * pwr b e

theorem len_mid (s1 : Nat) (m : MidT) (h : m.2.2.2.length ≤ s1) : (midL m).length ≤ KK s1 := by
  unfold midL
  rw [len_app, len_prod, len_top]
  show 1 + 1 * (4 * (1 + (m.2.2.2.length + 1) + (m.2.2.2.length + 1) * (m.2.2.2.length + 1))) ≤ KK s1
  rw [Nat.one_mul]
  have h1 : m.2.2.2.length + 1 ≤ s1 + 1 := Nat.succ_le_succ h
  exact Nat.add_le_add_left (Nat.mul_le_mul_left 4 (Nat.add_le_add (Nat.add_le_add_left h1 1) (Nat.mul_le_mul h1 h1))) 1

theorem len_UL (s1 w0 : Nat) : ∀ Ms, okS s1 Ms → (UL w0 Ms).length ≤ pwr (1 + KK s1) Ms.length
  | [], _ => Nat.le_refl 1
  | m :: Ms, ⟨h1, h2⟩ => by
    show (prodL (oneL a1 ++ prodL (oneL (zadd (pm m.1) a2)) (midL m)) (UL w0 Ms)).length ≤ (1 + KK s1) * pwr (1 + KK s1) Ms.length
    rw [len_prod, len_app, len_prod]
    show (1 + 1 * (midL m).length) * (UL w0 Ms).length ≤ _
    rw [Nat.one_mul]
    exact Nat.mul_le_mul (Nat.add_le_add_left (len_mid s1 m h1) 1) (len_UL s1 w0 Ms h2)

theorem len_GL (s1 w0 : Nat) : ∀ Ms, okS s1 Ms → (GL w0 Ms).length ≤ Ms.length * KK s1 + 1
  | [], _ => by show 1 ≤ 0 * KK s1 + 1; rw [Nat.zero_mul]; exact Nat.le_refl 1
  | m :: Ms, ⟨h1, h2⟩ => by
    show (prodL (oneL (z3 m.1)) (midL m) ++ GL w0 Ms).length ≤ (Ms.length + 1) * KK s1 + 1
    rw [len_app, len_prod]
    show 1 * (midL m).length + (GL w0 Ms).length ≤ _
    rw [Nat.one_mul, show (Ms.length + 1) * KK s1 + 1 = KK s1 + (Ms.length * KK s1 + 1) by
      generalize KK s1 = K; generalize Ms.length = L; lib_nat]
    exact Nat.add_le_add (len_mid s1 m h1) (len_GL s1 w0 Ms h2)

def BD3 (s1 s2 : Nat) : Nat :=
  2 * ((1 + pwr (1 + KK s1) s2) * (1 + (s2 * KK s1 + 1) + (s2 * KK s1 + 1) * (s2 * KK s1 + 1)))

theorem len_D3 (s1 : Nat) (T : Nat → Bool) (w0 : Nat) (Ms : List MidT) (h : okS s1 Ms) :
    (D3L T w0 Ms).length ≤ BD3 s1 Ms.length := by
  unfold D3L P0L P1L
  rw [len_app, len_prod, len_prod, lenQ, lenQ, len_app, len_app, len_prod]
  show (1 + 1 * (UL w0 Ms).length) * (1 + (1 * (GL w0 Ms).length + 1 * ((GL w0 Ms).length * (GL w0 Ms).length)))
    + (1 + (UL w0 Ms).length) * (1 + (1 * (GL w0 Ms).length + 1 * ((GL w0 Ms).length * (GL w0 Ms).length))) ≤ _
  show _ ≤ 2 * ((1 + pwr (1 + KK s1) Ms.length) * (1 + (Ms.length * KK s1 + 1) + (Ms.length * KK s1 + 1) * (Ms.length * KK s1 + 1)))
  have hu := len_UL s1 w0 Ms h
  have hg := len_GL s1 w0 Ms h
  generalize (UL w0 Ms).length = U at hu
  generalize (GL w0 Ms).length = G at hg
  generalize pwr (1 + KK s1) Ms.length = P at hu
  generalize Ms.length * KK s1 + 1 = H at hg
  rw [Nat.one_mul, Nat.one_mul, Nat.one_mul]
  have e1 : (1 + U) * (1 + (G + G * G)) ≤ (1 + P) * (1 + H + H * H) := by
    rw [show 1 + H + H * H = 1 + (H + H * H) by lib_nat]
    exact Nat.mul_le_mul (Nat.add_le_add_left hu 1) (Nat.add_le_add_left (Nat.add_le_add hg (Nat.mul_le_mul hg hg)) 1)
  rw [Nat.two_mul]
  exact Nat.add_le_add e1 e1

/-- **Depth-3 bound with explicit size: C(n, b + i) ≤ BD3 s1 s2 + 1 for some i ∈ {1..4}.** -/
theorem d3_lbB (a b w0 s1 : Nat) (T : Nat → Bool) (Ms : List MidT) (h : okS s1 Ms)
    (hf : ComputesD3 (a + b + 4) T w0 Ms) :
    ch (a + b + 4) (b + 1) ≤ BD3 s1 Ms.length + 1 ∨ ch (a + b + 4) (b + 1 + 1) ≤ BD3 s1 Ms.length + 1
      ∨ ch (a + b + 4) (b + 2 + 1) ≤ BD3 s1 Ms.length + 1 ∨ ch (a + b + 4) (b + 3 + 1) ≤ BD3 s1 Ms.length + 1 := by
  have q : (D3L T w0 Ms).length + 1 ≤ BD3 s1 Ms.length + 1 := Nat.add_le_add_right (len_D3 s1 T w0 Ms h) 1
  match d3_lb a b w0 T Ms hf with
  | Or.inl r => exact Or.inl (Nat.le_trans r q)
  | Or.inr (Or.inl r) => exact Or.inr (Or.inl (Nat.le_trans r q))
  | Or.inr (Or.inr (Or.inl r)) => exact Or.inr (Or.inr (Or.inl (Nat.le_trans r q)))
  | Or.inr (Or.inr (Or.inr r)) => exact Or.inr (Or.inr (Or.inr (Nat.le_trans r q)))

end LibAccMidLen

#print axioms LibAccMidLen.len_mid
#print axioms LibAccMidLen.len_UL
#print axioms LibAccMidLen.len_GL
#print axioms LibAccMidLen.len_D3
#print axioms LibAccMidLen.d3_lbB

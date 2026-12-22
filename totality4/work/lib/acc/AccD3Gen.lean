import lib.acc.AccMidLen
import lib.acc.AccTopGen
/-
  lib/acc/AccD3Gen.lean — T46 shared library, P vs NP cell 5' (round 333, wall W56 (c): depth 3, target MOD_5).
  General depth-3 MOD_6 formulas: bottom gates f(Σ a_j x_j mod 6) (AccGenBlocks), middle gates
  M_j = [F_j(c_j + Σ w · bottom mod 6)], top T(w0 + Σ_j w_j M_j mod 6), all functions arbitrary (ComputesD3G). The
  F_3 window blocks of AccGenMain applied to all s1 bottom gates at once turn every middle formula into a MOD_6 ∘ MOD_2
  formula with the same F_j (mval_tr, restrictD3), so AccMidLen.d3_lbB applies (blocks_lbD3); truncation and windows as
  before (computes_restrictD3, mixed_winD3, d3_main), and d3_exp: on n ≥ (2 s1 + 3^k) · 4 (2b + 8) bits with
  s1 < 2 · 3^k, 2^(b+1) ≤ BD3 s1 s2 + 1, where BD3 s1 s2 = 2 (1 + (1+K)^{s2}) (1 + G + G^2), K = O(s1^2),
  G = s2 K + 1. Hence s2 · log s1 + log s2 = Ω(n / s1): depth-3 size Ω(√(n / log n)).
    MidG, mvalG, msumG, vtopG, ComputesD3G, allBot, trM, okAll, okG3_app, okAll_of, mval_tr, msum_tr, okS_tr, len_trM,
    restrictD3, blocks_lbD3, msumG_trunc, computes_restrictD3, mixed_EGD3, mixed_winD3, d3_main, d3_exp
  Lean 4 core only, proofs by hand, no axioms.
-/
namespace LibAccD3Gen
open LibMod
open LibAccMod2Affine (sw)
open LibAccFormTab (gsum len_map)
open LibAccBlocks (embB fibN swB md5_sw md5_c)
open LibAccCompress (cntA winS fib_md3 fib_md5 beta_lt)
open LibAccMixedWin (trc sw_trunc pfx alvE cls_pig)
open LibAccGenBlocks (gsG okG3 trG csum gs_G add6)
open LibAccGenWin (gsG_trunc gA okG3_of)
open LibAccGenMain (Ew win3 h0_main)
open LibAccTopGen (chT chT_exp)
open LibAccMidTab (MidT mval msum ComputesD3)
open LibAccMidLen (okS BD3 d3_lbB)
open LibAccLucasT (pw3)
open LibAccMixedMain (pw3_pos)
open LibAccMixedExp (pw2)

/-- a general middle gate: weight, top function, constant, general bottom gates. -/
abbrev MidG := Prod Nat (Prod (Nat → Bool) (Prod Nat (List (Prod Nat (Prod (Nat → Nat) (Nat → Nat))))))

def mvalG (n : Nat) (x : Nat → Bool) (m : MidG) : Nat := cond (m.2.1 (md 6 (m.2.2.1 + gsG n x m.2.2.2))) 1 0

def msumG (n : Nat) (x : Nat → Bool) : List MidG → Nat
  | [] => 0
  | m :: Ms => m.1 * mvalG n x m + msumG n x Ms

def vtopG (n : Nat) (x : Nat → Bool) (w0 : Nat) (Ms : List MidG) : Nat := w0 + msumG n x Ms

def ComputesD3G (n : Nat) (T : Nat → Bool) (w0 : Nat) (Ms : List MidG) : Prop :=
  ∀ x : Nat → Bool, T (md 6 (vtopG n x w0 Ms)) = Nat.beq (md 5 (sw (fun _ => 1) x n)) 0

/-- all bottom gates. -/
def allBot : List MidG → List (Prod Nat (Prod (Nat → Nat) (Nat → Nat)))
  | [] => []
  | m :: Ms => m.2.2.2 ++ allBot Ms

def trM (D : Nat → Bool) (bm : Nat → Nat) (n : Nat) (m : MidG) : MidT :=
  (m.1, (m.2.1, (m.2.2.1 + csum m.2.2.2, m.2.2.2.map (trG D bm n))))

def okAll (D : Nat → Bool) (bm : Nat → Nat) (n mm : Nat) : List MidG → Prop
  | [] => True
  | m :: Ms => okG3 D bm n mm m.2.2.2 ∧ okAll D bm n mm Ms

theorem okG3_app (D : Nat → Bool) (bm : Nat → Nat) (n mm : Nat) :
    ∀ A B : List (Prod Nat (Prod (Nat → Nat) (Nat → Nat))), okG3 D bm n mm (A ++ B) → okG3 D bm n mm A ∧ okG3 D bm n mm B
  | [], _, h => ⟨trivial, h⟩
  | _ :: A, B, ⟨h1, h2⟩ => ⟨⟨h1, (okG3_app D bm n mm A B h2).1⟩, (okG3_app D bm n mm A B h2).2⟩

theorem okAll_of (D : Nat → Bool) (bm : Nat → Nat) (n mm : Nat) : ∀ Ms, okG3 D bm n mm (allBot Ms) → okAll D bm n mm Ms
  | [], _ => trivial
  | _ :: Ms, h => ⟨(okG3_app D bm n mm _ _ h).1, okAll_of D bm n mm Ms (okG3_app D bm n mm _ _ h).2⟩

theorem mval_tr (D : Nat → Bool) (bm : Nat → Nat) (n mm : Nat) (hb : ∀ j, j < n → D j = true → bm j < mm)
    (y : Nat → Bool) (m : MidG) (h : okG3 D bm n mm m.2.2.2) :
    mvalG n (embB D bm y) m = mval mm y (trM D bm n m) := by
  have e : md 6 (m.2.2.1 + csum m.2.2.2 + gsum mm y (m.2.2.2.map (trG D bm n))) = md 6 (m.2.2.1 + gsG n (embB D bm y) m.2.2.2) := by
    rw [Nat.add_assoc]
    exact (add6 _ _ _ _ rfl (gs_G D bm n mm hb y _ h)).symm
  show cond (m.2.1 (md 6 (m.2.2.1 + gsG n (embB D bm y) m.2.2.2))) 1 0
    = cond (m.2.1 (md 6 (m.2.2.1 + csum m.2.2.2 + gsum mm y (m.2.2.2.map (trG D bm n))))) 1 0
  rw [e]

theorem msum_tr (D : Nat → Bool) (bm : Nat → Nat) (n mm : Nat) (hb : ∀ j, j < n → D j = true → bm j < mm)
    (y : Nat → Bool) : ∀ Ms, okAll D bm n mm Ms → msumG n (embB D bm y) Ms = msum mm y (Ms.map (trM D bm n))
  | [], _ => rfl
  | m :: Ms, ⟨h1, h2⟩ => by
    show m.1 * mvalG n (embB D bm y) m + msumG n (embB D bm y) Ms
      = (trM D bm n m).1 * mval mm y (trM D bm n m) + msum mm y (Ms.map (trM D bm n))
    rw [mval_tr D bm n mm hb y m h1, msum_tr D bm n mm hb y Ms h2]
    rfl

theorem len_app2 {X : Type} : ∀ A B : List X, (A ++ B).length = A.length + B.length
  | [], B => (Nat.zero_add _).symm
  | _ :: A, B => by show (A ++ B).length + 1 = A.length + 1 + B.length; rw [len_app2 A B]; lib_nat

theorem okS_tr (D : Nat → Bool) (bm : Nat → Nat) (n : Nat) :
    ∀ Ms s1, (allBot Ms).length ≤ s1 → okS s1 (Ms.map (trM D bm n))
  | [], _, _ => trivial
  | m :: Ms, s1, h => by
    rw [show allBot (m :: Ms) = m.2.2.2 ++ allBot Ms from rfl, len_app2] at h
    refine ⟨?_, okS_tr D bm n Ms s1 (Nat.le_trans (Nat.le_add_left _ _) h)⟩
    show (m.2.2.2.map (trG D bm n)).length ≤ s1
    rw [len_map]
    exact Nat.le_trans (Nat.le_add_right _ _) h

/-- **Block restriction of general depth-3 formulas.** -/
theorem restrictD3 (D : Nat → Bool) (bm : Nat → Nat) (n mm c w0 : Nat) (T : Nat → Bool) (Ms : List MidG)
    (hb : ∀ j, j < n → D j = true → bm j < mm) (hok : okG3 D bm n mm (allBot Ms))
    (hc1 : 0 < c) (hc2 : c < 5) (sz : ∀ k, k < mm → md 5 (fibN D bm (fun _ => 1) n k) = c)
    (hf : ComputesD3G n T w0 Ms) : ComputesD3 mm T w0 (Ms.map (trM D bm n)) := by
  intro y
  have r := hf (embB D bm y)
  show T (md 6 (w0 + msum mm y (Ms.map (trM D bm n)))) = _
  rw [← msum_tr D bm n mm hb y Ms (okAll_of D bm n mm Ms hok), ← md5_c c _ hc1 hc2, ← md5_sw _ c y mm sz,
    ← swB D bm (fun _ => 1) y mm n hb]
  exact r

theorem blocks_lbD3 (D : Nat → Bool) (bm : Nat → Nat) (n a b c w0 : Nat) (T : Nat → Bool) (Ms : List MidG)
    (hb : ∀ j, j < n → D j = true → bm j < a + 2 + b + 4) (hok : okG3 D bm n (a + 2 + b + 4) (allBot Ms))
    (hc1 : 0 < c) (hc2 : c < 5) (sz : ∀ k, k < a + 2 + b + 4 → md 5 (fibN D bm (fun _ => 1) n k) = c)
    (hf : ComputesD3G n T w0 Ms) : chT (a + 2 + b + 4) b (BD3 (allBot Ms).length Ms.length + 1) := by
  have r := d3_lbB (a + 2) b w0 (allBot Ms).length T (Ms.map (trM D bm n))
    (okS_tr D bm n Ms _ (Nat.le_refl _)) (restrictD3 D bm n _ c w0 T Ms hb hok hc1 hc2 sz hf)
  rw [len_map] at r
  exact r

theorem msumG_trunc (x : Nat → Bool) (n' n : Nat) (h : n' ≤ n) : ∀ Ms, msumG n (trc n' x) Ms = msumG n' x Ms
  | [] => rfl
  | m :: Ms => by
    show m.1 * cond (m.2.1 (md 6 (m.2.2.1 + gsG n (trc n' x) m.2.2.2))) 1 0 + msumG n (trc n' x) Ms
      = m.1 * cond (m.2.1 (md 6 (m.2.2.1 + gsG n' x m.2.2.2))) 1 0 + msumG n' x Ms
    rw [gsG_trunc x n' n h, msumG_trunc x n' n h Ms]

theorem computes_restrictD3 (n n' w0 : Nat) (T : Nat → Bool) (Ms : List MidG) (h : n' ≤ n)
    (hf : ComputesD3G n T w0 Ms) : ComputesD3G n' T w0 Ms := by
  intro x
  have r := hf (trc n' x)
  show T (md 6 (w0 + msumG n' x Ms)) = Nat.beq (md 5 (sw (fun _ => 1) x n')) 0
  rw [← msumG_trunc x n' n h, ← sw_trunc (fun _ => 1) x n' n h]
  exact r

theorem mixed_EGD3 (Ms : List MidG) (L W w0 a b c : Nat) (T : Nat → Bool) (E : Nat → Bool) (hL : 0 < L)
    (hc1 : 0 < c) (hc2 : c < 5)
    (h3 : ∀ w i, i < (allBot Ms).length → md 3 (winS L E (gA (allBot Ms) i) w) = 0)
    (hm : cntA (alvE L E c) W = a + 2 + b + 4) (hf : ComputesD3G (L * W) T w0 Ms) :
    chT (a + 2 + b + 4) b (BD3 (allBot Ms).length Ms.length + 1) := by
  refine blocks_lbD3 (fun j => alvE L E c (dv L j) && E j) (fun j => cntA (alvE L E c) (dv L j)) _ a b c w0 T Ms ?_ ?_
    hc1 hc2 ?_ hf
  · intro j hj hd
    rw [← hm]
    exact beta_lt L hL (alvE L E c) E W j hj hd
  · exact okG3_of _ _ _ _ (allBot Ms) (fun i hi k _ => fib_md3 _ _ _ _ W (fun w _ => h3 w i hi) k)
  · intro k hk'
    rw [← hm] at hk'
    exact fib_md5 _ _ _ _ W c hc2 (fun w hw => Nat.eq_of_beq_eq_true hw) k hk'

theorem mixed_winD3 (Ms : List MidG) (L W w0 a b : Nat) (T : Nat → Bool) (E : Nat → Bool) (hL : 0 < L)
    (h3 : ∀ w i, i < (allBot Ms).length → md 3 (winS L E (gA (allBot Ms) i) w) = 0)
    (h0 : ∀ w, md 5 (winS L E (fun _ => 1) w) ≠ 0) (hW : 4 * (a + 2 + b + 4) ≤ W)
    (hf : ComputesD3G (L * W) T w0 Ms) : chT (a + 2 + b + 4) b (BD3 (allBot Ms).length Ms.length + 1) :=
  match cls_pig L E h0 W _ hW with
  | ⟨c, hc1, hc2, hT⟩ =>
    match pfx (alvE L E c) W _ hT with
    | ⟨W', hW', hc⟩ =>
      mixed_EGD3 Ms L W' w0 a b c T E hL hc1 hc2 h3 hc
        (computes_restrictD3 (L * W) (L * W') w0 T Ms (Nat.mul_le_mul_left L hW') hf)

theorem d3_main (Ms : List MidG) (k W w0 a b : Nat) (T : Nat → Bool)
    (hs : (allBot Ms).length < 2 * pw3 k) (hW : 4 * (a + 2 + b + 4) ≤ W)
    (hf : ComputesD3G ((2 * (allBot Ms).length + pw3 k) * W) T w0 Ms) :
    chT (a + 2 + b + 4) b (BD3 (allBot Ms).length Ms.length + 1) :=
  mixed_winD3 Ms (2 * (allBot Ms).length + pw3 k) W w0 a b T (Ew (allBot Ms) k)
    (Nat.lt_of_lt_of_le (pw3_pos k) (Nat.le_add_left _ _))
    (fun w i hi => win3 (allBot Ms) k w i hi) (fun w => h0_main (allBot Ms) k hs w) hW hf

/-- **Depth-3 bound (cell 5', wall W56, target MOD_5): a depth-3 MOD_6 formula with s1 < 2 · 3^k bottom gates
  f(Σ a_j x_j mod 6), s2 middle gates and arbitrary gate functions everywhere, computing MOD_5 on
  n ≥ (2 s1 + 3^k) · 4 (2b + 8) bits, satisfies 2^(b+1) ≤ BD3 s1 s2 + 1.** -/
theorem d3_exp (Ms : List MidG) (k n b w0 : Nat) (T : Nat → Bool)
    (hs : (allBot Ms).length < 2 * pw3 k)
    (hn : (2 * (allBot Ms).length + pw3 k) * (4 * (b + 2 + 2 + b + 4)) ≤ n)
    (hf : ComputesD3G n T w0 Ms) : pw2 (b + 1) ≤ BD3 (allBot Ms).length Ms.length + 1 :=
  chT_exp b _ (d3_main Ms k (4 * (b + 2 + 2 + b + 4)) w0 (b + 2) b T hs (Nat.le_refl _)
    (computes_restrictD3 n _ w0 T Ms hn hf))

end LibAccD3Gen

#print axioms LibAccD3Gen.okG3_app
#print axioms LibAccD3Gen.okAll_of
#print axioms LibAccD3Gen.mval_tr
#print axioms LibAccD3Gen.msum_tr
#print axioms LibAccD3Gen.len_app2
#print axioms LibAccD3Gen.okS_tr
#print axioms LibAccD3Gen.restrictD3
#print axioms LibAccD3Gen.blocks_lbD3
#print axioms LibAccD3Gen.msumG_trunc
#print axioms LibAccD3Gen.computes_restrictD3
#print axioms LibAccD3Gen.mixed_EGD3
#print axioms LibAccD3Gen.mixed_winD3
#print axioms LibAccD3Gen.d3_main
#print axioms LibAccD3Gen.d3_exp

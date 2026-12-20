/-
  ym/VTrBox — T45, W-pos: nonnegativity of a sparse polynomial Σ (p − q)·Z^e on Z ∈ [l/D, 1] from a SHORT list:
  each Z^e is replaced by its alternating binomial truncation in x = 1 − Z (BonfK: odd order below, even order above),
      p·Tr e (2i+1) − q·Tr e (2i) ≤ (p − q)·Z^e,
  everything is scaled by D^N·N! (N = 2i + 1), and the resulting polynomial of degree N in X = D·x is checked on
  [0, d] with VBox1.check1.  The numbers have a few hundred bits whatever the degree e is (the dense check
  VRcCell.cert2 works with e² numbers of e·log D bits).
      ch_ff     k!·C(e, k) = e(e−1)⋯(e−k+1)
      row_top   value of the row of one monomial
      cert3     chk = true  ⇒  0 ≤ val ms on [l/D, 1]
  Lean 4 core only, no axioms.
-/
import ym.TrDiff
import ym.VRcCell
import ym.VRemI
import ym.N0BandM
import ym.VQChunk
import lib.NatSub

namespace VTrBox

open DetChain LinkIntegral SU2Char PolyBox VSparse

variable {R : Type} (K : CRing R) (O : YMChain.ORing K)

/-- falling factorial e(e−1)⋯(e−k+1) -/
def ff (e : Nat) : Nat → Nat
  | 0 => 1
  | k + 1 => ff e k * (e - k)

def fa : Nat → Nat
  | 0 => 1
  | k + 1 => (k + 1) * fa k

/-- weights D^j·(k+j)!/k! -/
def wt (D : Nat) : Nat → Nat → Nat
  | 0, _ => 1
  | j + 1, k => D * (k + 1) * wt D j (k + 1)

def dp (D : Nat) : Nat → Nat
  | 0 => 1
  | k + 1 => dp D k * D

def sw (s : Bool) (a b : Nat) : Nat × Nat := match s with
  | true => (a, b)
  | false => (b, a)

/-- the coefficients of one monomial (p − q)·Z^e, from index k on, j steps before the last one -/
def row (D e p q : Nat) : Nat → Nat → Nat → Bool → List (Nat × Nat)
  | 0, _, f, _ => [(0, p * f)]
  | j + 1, k, f, s => sw s (p * (f * wt D (j + 1) k)) (q * (f * wt D (j + 1) k)) :: row D e p q j (k + 1) (f * (e - k)) (!s)

def tot (D N : Nat) : List (Nat × Nat × (Nat × Nat)) → List (Nat × Nat)
  | [] => []
  | (e, _, c) :: r => zipAdd add0 (row D e c.1 c.2 N 0 1 true) (tot D N r)

def chk (D d i : Nat) (ms : List (Nat × Nat × (Nat × Nat))) : Bool :=
  VBox1.check1 0 d (i + i + 1) (tot D (i + i + 1) ms)

/-- Horner value -/
def hv (X : R) : List (Nat × Nat) → R
  | [] => K.zero
  | c :: r => K.add (ev0 K c) (K.mul X (hv X r))

theorem hv_ev (X : R) : ∀ (a : List (Nat × Nat)) (n : Nat), evB K (ev0 K) X K.one a n = hv K X a
  | [], _ => rfl
  | c :: r, n => by
    show K.add (K.mul (ev0 K c) (LibRing.pw K K.one n)) (K.mul X (evB K (ev0 K) X K.one r (n - 1))) = K.add (ev0 K c) (K.mul X (hv K X r))
    rw [hv_ev X r (n - 1), VRcLink.pw_one]
    generalize hv K X r = t
    generalize ev0 K c = a
    lib_ring

theorem hv_zip (X : R) (u v : List (Nat × Nat)) : hv K X (zipAdd add0 u v) = K.add (hv K X u) (hv K X v) := by
  have h := PolyBox.ev_zip K add0 (ev0 K) (hadd0 K) X K.one u v 0
  rw [hv_ev, hv_ev, hv_ev] at h
  exact h

theorem ss (e : Nat) : ∀ k, (e + 1) - (k + 1) = e - k
  | 0 => rfl
  | k + 1 => congrArg Nat.pred (ss e k)

theorem ff_up (e : Nat) : ∀ k, ff (e + 1) (k + 1) = (e + 1) * ff e k
  | 0 => by
    show 1 * (e + 1) = (e + 1) * 1
    lib_nat
  | k + 1 => by
    show ff (e + 1) (k + 1) * ((e + 1) - (k + 1)) = (e + 1) * (ff e k * (e - k))
    rw [ff_up e k, ss]
    generalize ff e k = a
    generalize e - k = b
    lib_nat

theorem ff_over (e : Nat) : ∀ m, ff e (e + 1 + m) = 0
  | 0 => by
    show ff e e * (e - e) = 0
    rw [LibNatSub.sub_eq_zero (Nat.le_refl e)]
    rfl
  | m + 1 => by
    show ff e (e + 1 + m) * (e - (e + 1 + m)) = 0
    rw [ff_over e m]
    generalize e - (e + 1 + m) = b
    lib_nat

theorem ff_pas (e k : Nat) : ff (e + 1) (k + 1) = ff e (k + 1) + (k + 1) * ff e k := by
  rw [ff_up]
  show (e + 1) * ff e k = ff e k * (e - k) + (k + 1) * ff e k
  cases Nat.lt_or_ge e k with
  | inl h =>
    have ⟨m, hm⟩ := VQChunk.le_ex h
    have z : ff e k = 0 := by rw [hm]; exact ff_over e m
    rw [z]
    generalize e - k = b
    lib_nat
  | inr h =>
    have ⟨c, hc⟩ := VQChunk.le_ex h
    rw [hc, LibNatSub.add_sub_l k c]
    generalize ff (k + c) k = a
    lib_nat

theorem ff0 (k : Nat) : ff 0 (k + 1) = 0 := by
  show ff 0 k * (0 - k) = 0
  rw [LibNatSub.sub_eq_zero (Nat.zero_le k)]
  rfl

theorem ch_ff : ∀ e k, K.mul (cN K (fa k)) (TrDiff.Ch K e k) = cN K (ff e k)
  | 0, 0 => by
    show K.mul (K.add K.one K.zero) K.one = K.add K.one K.zero
    lib_ring
  | 0, k + 1 => by
    rw [ff0]
    show K.mul (cN K (fa (k + 1))) K.zero = K.zero
    generalize cN K (fa (k + 1)) = a
    lib_ring
  | e + 1, 0 => by
    show K.mul (K.add K.one K.zero) K.one = K.add K.one K.zero
    lib_ring
  | e + 1, k + 1 => by
    have i1 := ch_ff e (k + 1)
    have i0 := ch_ff e k
    rw [TrDiff.ch_succ, ff_pas, SU2Char.cN_add K (ff e (k + 1)), SU2CharExp.cN_mul K (k + 1) (ff e k), ← i1, ← i0,
      show cN K (fa (k + 1)) = K.mul (cN K (k + 1)) (cN K (fa k)) from SU2CharExp.cN_mul K (k + 1) (fa k)]
    generalize cN K (fa k) = a
    generalize cN K (k + 1) = b
    generalize TrDiff.Ch K e (k + 1) = c
    generalize TrDiff.Ch K e k = d
    lib_ring

theorem wt_top (D : Nat) : ∀ k j, wt D (k + j) 0 = dp D k * (fa k * wt D j k)
  | 0, j => by
    rw [Nat.zero_add]
    show wt D j 0 = 1 * (1 * wt D j 0)
    generalize wt D j 0 = a
    lib_nat
  | k + 1, j => by
    rw [show k + 1 + j = k + (j + 1) by lib_nat, wt_top D k (j + 1)]
    show dp D k * (fa k * (D * (k + 1) * wt D j (k + 1))) = dp D k * D * ((k + 1) * fa k * wt D j (k + 1))
    generalize dp D k = a
    generalize fa k = b
    generalize wt D j (k + 1) = c
    lib_nat

theorem pw_dp (D : Nat) (x : R) : ∀ k, pwR K (K.mul (cN K D) x) k = K.mul (cN K (dp D k)) (pwR K x k)
  | 0 => by
    show K.one = K.mul (K.add K.one K.zero) K.one
    lib_ring
  | k + 1 => by
    show K.mul (pwR K (K.mul (cN K D) x) k) (K.mul (cN K D) x) = K.mul (cN K (dp D k * D)) (K.mul (pwR K x k) x)
    rw [pw_dp D x k, SU2CharExp.cN_mul K (dp D k) D]
    generalize cN K (dp D k) = a
    generalize cN K D = d
    generalize pwR K x k = p
    lib_ring

/-- one scaled term -/
theorem term_eq (D e k j : Nat) (x : R) :
    K.mul (cN K (wt D (k + j) 0)) (K.mul (TrDiff.Ch K e k) (pwR K x k))
      = K.mul (K.mul (cN K (ff e k)) (cN K (wt D j k))) (pwR K (K.mul (cN K D) x) k) := by
  rw [wt_top, SU2CharExp.cN_mul K (dp D k), SU2CharExp.cN_mul K (fa k), pw_dp, ← ch_ff K e k]
  generalize cN K (dp D k) = a
  generalize cN K (fa k) = b
  generalize cN K (wt D j k) = c
  generalize TrDiff.Ch K e k = d
  generalize pwR K x k = p
  lib_ring

def sg (s : Bool) : R := match s with
  | true => K.one
  | false => K.neg K.one

theorem sg_not (s : Bool) : sg K (!s) = K.neg (sg K s) := by
  cases s with
  | true => rfl
  | false => show K.one = K.neg (K.neg K.one); lib_ring

theorem ev_sw (s : Bool) (p q w : Nat) :
    ev0 K (sw s (p * w) (q * w)) = K.mul (sg K s) (K.mul (ev0 K (p, q)) (cN K w)) := by
  cases s with
  | true =>
    show K.add (cN K (p * w)) (K.neg (cN K (q * w))) = K.mul K.one (K.mul (K.add (cN K p) (K.neg (cN K q))) (cN K w))
    rw [SU2CharExp.cN_mul K p w, SU2CharExp.cN_mul K q w]
    generalize cN K p = a
    generalize cN K q = b
    generalize cN K w = c
    lib_ring
  | false =>
    show K.add (cN K (q * w)) (K.neg (cN K (p * w))) = K.mul (K.neg K.one) (K.mul (K.add (cN K p) (K.neg (cN K q))) (cN K w))
    rw [SU2CharExp.cN_mul K p w, SU2CharExp.cN_mul K q w]
    generalize cN K p = a
    generalize cN K q = b
    generalize cN K w = c
    lib_ring

theorem row_eq (D e p q : Nat) (Z : R) : ∀ (j k : Nat) (s : Bool), sg K s = AltSplit.sgn K (k + 1) →
    K.mul (pwR K (K.mul (cN K D) (K.add K.one (K.neg Z))) (k + 1))
        (hv K (K.mul (cN K D) (K.add K.one (K.neg Z))) (row D e p q j (k + 1) (ff e (k + 1)) s))
      = K.mul (cN K (wt D (k + 1 + j) 0))
          (K.add (K.mul (ev0 K (p, q)) (K.add (BonfK.Tr K Z e (k + j)) (K.neg (BonfK.Tr K Z e k))))
            (K.neg (K.mul (cN K p) (K.mul (TrDiff.Ch K e (k + 1 + j)) (pwR K (K.add K.one (K.neg Z)) (k + 1 + j))))))
  | 0, k, s, _ => by
    have t := term_eq K D e (k + 1) 0 (K.add K.one (K.neg Z))
    have w1 : cN K (wt D 0 (k + 1)) = K.add K.one K.zero := rfl
    rw [w1] at t
    show K.mul _ (K.add (K.add K.zero (K.neg (cN K (p * ff e (k + 1))))) (K.mul _ K.zero)) =
      K.mul (cN K (wt D (k + 1 + 0) 0)) (K.add (K.mul (ev0 K (p, q)) (K.add (BonfK.Tr K Z e k) (K.neg (BonfK.Tr K Z e k))))
            (K.neg (K.mul (cN K p) (K.mul (TrDiff.Ch K e (k + 1)) (pwR K (K.add K.one (K.neg Z)) (k + 1))))))
    rw [SU2CharExp.cN_mul K p (ff e (k + 1))]
    have r : K.mul (cN K (wt D (k + 1 + 0) 0)) (K.add (K.mul (ev0 K (p, q)) (K.add (BonfK.Tr K Z e k) (K.neg (BonfK.Tr K Z e k))))
            (K.neg (K.mul (cN K p) (K.mul (TrDiff.Ch K e (k + 1)) (pwR K (K.add K.one (K.neg Z)) (k + 1))))))
        = K.neg (K.mul (cN K p) (K.mul (cN K (wt D (k + 1 + 0) 0)) (K.mul (TrDiff.Ch K e (k + 1)) (pwR K (K.add K.one (K.neg Z)) (k + 1))))) := by
      generalize cN K (wt D (k + 1 + 0) 0) = a
      generalize ev0 K (p, q) = b
      generalize BonfK.Tr K Z e k = c
      generalize TrDiff.Ch K e (k + 1) = d
      generalize pwR K (K.add K.one (K.neg Z)) (k + 1) = f
      generalize cN K p = g
      lib_ring
    rw [r, t]
    generalize pwR K (K.mul (cN K D) (K.add K.one (K.neg Z))) (k + 1) = a
    generalize cN K (ff e (k + 1)) = b
    generalize cN K p = g
    generalize K.mul (cN K D) (K.add K.one (K.neg Z)) = X
    lib_ring
  | j + 1, k, s, hs => by
    have hs' : sg K (!s) = AltSplit.sgn K (k + 1 + 1) := by rw [sg_not, hs, AltSplit.sgn_succ K (k + 1)]
    have ih := row_eq D e p q Z j (k + 1) (!s) hs'
    have t := term_eq K D e (k + 1) (j + 1) (K.add K.one (K.neg Z))
    have d := TrDiff.tr_diff K Z e k
    rw [show k + 1 + 1 + j = k + 1 + (j + 1) by lib_nat] at ih
    show K.mul _ (K.add (ev0 K (sw s (p * (ff e (k + 1) * wt D (j + 1) (k + 1))) (q * (ff e (k + 1) * wt D (j + 1) (k + 1)))))
      (K.mul (K.mul (cN K D) (K.add K.one (K.neg Z)))
        (hv K (K.mul (cN K D) (K.add K.one (K.neg Z))) (row D e p q j (k + 1 + 1) (ff e (k + 1 + 1)) (!s))))) = _
    rw [ev_sw, hs, show k + (j + 1) = k + 1 + j by lib_nat, SU2CharExp.cN_mul K (ff e (k + 1))]
    have e2 : pwR K (K.mul (cN K D) (K.add K.one (K.neg Z))) (k + 1 + 1)
        = K.mul (pwR K (K.mul (cN K D) (K.add K.one (K.neg Z))) (k + 1)) (K.mul (cN K D) (K.add K.one (K.neg Z))) := rfl
    rw [e2] at ih
    generalize hv K (K.mul (cN K D) (K.add K.one (K.neg Z))) (row D e p q j (k + 1 + 1) (ff e (k + 1 + 1)) (!s)) = H at ih ⊢
    generalize pwR K (K.mul (cN K D) (K.add K.one (K.neg Z))) (k + 1) = P at ih t ⊢
    generalize K.mul (cN K D) (K.add K.one (K.neg Z)) = X at ih ⊢
    generalize K.mul (TrDiff.Ch K e (k + 1 + (j + 1))) (pwR K (K.add K.one (K.neg Z)) (k + 1 + (j + 1))) = L at ih ⊢
    generalize K.mul (TrDiff.Ch K e (k + 1)) (pwR K (K.add K.one (K.neg Z)) (k + 1)) = M at t d
    rw [d] at ih
    generalize cN K (wt D (k + 1 + (j + 1)) 0) = W at ih t ⊢
    generalize cN K (ff e (k + 1)) = F at t ⊢
    generalize cN K (wt D (j + 1) (k + 1)) = w at t ⊢
    generalize BonfK.Tr K Z e (k + 1 + j) = T1 at ih ⊢
    generalize BonfK.Tr K Z e k = T0 at ih ⊢
    generalize AltSplit.sgn K (k + 1) = σ at ih ⊢
    generalize ev0 K (p, q) = c at ih ⊢
    generalize cN K p = g at ih ⊢
    have r1 : K.mul P (K.add (K.mul σ (K.mul c (K.mul F w))) (K.mul X H))
        = K.add (K.mul (K.mul σ c) (K.mul (K.mul F w) P)) (K.mul (K.mul P X) H) := by lib_ring
    rw [r1, ih, ← t]
    lib_ring

/-- the whole row of one monomial -/
theorem row_top (D e p q M : Nat) (Z : R) :
    hv K (K.mul (cN K D) (K.add K.one (K.neg Z))) (row D e p q (M + 1) 0 1 true)
      = K.mul (cN K (wt D (M + 1) 0)) (K.add (K.mul (ev0 K (p, q)) (BonfK.Tr K Z e M))
          (K.neg (K.mul (cN K p) (K.mul (TrDiff.Ch K e (M + 1)) (pwR K (K.add K.one (K.neg Z)) (M + 1)))))) := by
  have m := row_eq K D e p q Z M 0 false (by
    show K.neg K.one = AltSplit.sgn K 1
    rw [AltSplit.sgn_one])
  rw [show 0 + 1 + M = M + 1 by lib_nat, show 0 + M = M by lib_nat, BonfK.tr_zero] at m
  have e1 : pwR K (K.mul (cN K D) (K.add K.one (K.neg Z))) (0 + 1) = K.mul K.one (K.mul (cN K D) (K.add K.one (K.neg Z))) := rfl
  rw [e1] at m
  show K.add (ev0 K (sw true (p * (1 * wt D (M + 1) 0)) (q * (1 * wt D (M + 1) 0))))
      (K.mul (K.mul (cN K D) (K.add K.one (K.neg Z)))
        (hv K (K.mul (cN K D) (K.add K.one (K.neg Z))) (row D e p q M (0 + 1) (ff e (0 + 1)) false))) = _
  rw [ev_sw, show 1 * wt D (M + 1) 0 = wt D (M + 1) 0 by (generalize wt D (M + 1) 0 = a; lib_nat)]
  generalize hv K (K.mul (cN K D) (K.add K.one (K.neg Z))) (row D e p q M (0 + 1) (ff e (0 + 1)) false) = H at m ⊢
  generalize K.mul (cN K D) (K.add K.one (K.neg Z)) = X at m ⊢
  generalize K.mul (TrDiff.Ch K e (M + 1)) (pwR K (K.add K.one (K.neg Z)) (M + 1)) = L at m ⊢
  generalize cN K (wt D (M + 1) 0) = W at m ⊢
  generalize BonfK.Tr K Z e M = T at m ⊢
  generalize ev0 K (p, q) = c at m ⊢
  generalize cN K p = g at m ⊢
  have e3 : K.mul X H = K.mul (K.mul K.one X) H := by lib_ring
  rw [e3, m]
  show K.add (K.mul K.one (K.mul c W)) _ = _
  lib_ring

/-- **one monomial: the row is a lower bound** -/
theorem row_le (h1 : O.le K.zero K.one) (D e p q i : Nat) (Z : R) (z0 : O.le K.zero Z) (z1 : O.le Z K.one) :
    O.le (hv K (K.mul (cN K D) (K.add K.one (K.neg Z))) (row D e p q (i + i + 1) 0 1 true))
      (K.mul (cN K (wt D (i + i + 1) 0)) (K.mul (ev0 K (p, q)) (LibRing.pw K Z e))) := by
  rw [row_top, ← N0BandM.pwR_pw]
  have up := BonfK.up_even K O h1 Z z0 z1 e i
  have lo := BonfK.lo_odd K O h1 Z z0 z1 e i
  rw [show 2 * i = i + i by lib_nat] at up lo
  rw [TrDiff.tr_diff K Z e (i + i), AltSplit.sgn_succ K (i + i), AltSplit.sgn_add K i i, AltSplit.sgn_sq K i] at lo
  apply N0CellC.mul_le_l K O _ _ _ (SU2CharExp.cN_nn K O h1 _)
  have a := N0CellC.mul_le_l K O _ _ _ (SU2CharExp.cN_nn K O h1 p) lo
  have b := VThetaErr.neg_le K O _ _ (N0CellC.mul_le_l K O _ _ _ (SU2CharExp.cN_nn K O h1 q) up)
  refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ (O.add_le_add _ _ _ _ a b) (N0Close.le_eq K O _ _ ?_))
  · show K.add (K.mul (K.add (cN K p) (K.neg (cN K q))) _) _ = _
    generalize K.mul (TrDiff.Ch K e (i + i + 1)) (pwR K (K.add K.one (K.neg Z)) (i + i + 1)) = L
    generalize BonfK.Tr K Z e (i + i) = T
    generalize cN K p = g
    generalize cN K q = h
    lib_ring
  · show _ = K.mul (K.add (cN K p) (K.neg (cN K q))) (pwR K Z e)
    generalize pwR K Z e = P
    generalize cN K p = g
    generalize cN K q = h
    lib_ring

theorem tot_le (h1 : O.le K.zero K.one) (D i : Nat) (Z : R) (z0 : O.le K.zero Z) (z1 : O.le Z K.one) :
    ∀ ms : List (Nat × Nat × (Nat × Nat)),
      O.le (hv K (K.mul (cN K D) (K.add K.one (K.neg Z))) (tot D (i + i + 1) ms))
        (K.mul (cN K (wt D (i + i + 1) 0)) (val K Z K.one ms))
  | [] => N0Close.le_eq K O _ _ (by
      show K.zero = K.mul (cN K (wt D (i + i + 1) 0)) K.zero
      generalize cN K (wt D (i + i + 1) 0) = a
      lib_ring)
  | (e, f, (p, q)) :: r => by
    show O.le (hv K _ (zipAdd add0 (row D e p q (i + i + 1) 0 1 true) (tot D (i + i + 1) r)))
      (K.mul (cN K (wt D (i + i + 1) 0)) (K.add (K.mul (K.mul (ev0 K (p, q)) (LibRing.pw K Z e)) (LibRing.pw K K.one f)) (val K Z K.one r)))
    rw [hv_zip, VRcLink.pw_one]
    have s := O.add_le_add _ _ _ _ (row_le K O h1 D e p q i Z z0 z1) (tot_le h1 D i Z z0 z1 r)
    refine O.le_trans _ _ _ s (N0Close.le_eq K O _ _ ?_)
    generalize cN K (wt D (i + i + 1) 0) = a
    generalize ev0 K (p, q) = b
    generalize LibRing.pw K Z e = c
    generalize val K Z K.one r = d
    lib_ring

theorem wt_pos (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (s : Nat) : ∀ j k, YMChain.Pos K O (cN K (wt (s + 1) j k))
  | 0, _ => B2Box.pos_succ K O h1 h10 0
  | j + 1, k => by
    show YMChain.Pos K O (cN K ((s + 1) * (k + 1) * wt (s + 1) j (k + 1)))
    rw [SU2CharExp.cN_mul K ((s + 1) * (k + 1)), SU2CharExp.cN_mul K (s + 1) (k + 1)]
    exact B2Box.pos_mul K O _ _ (B2Box.pos_mul K O _ _ (B2Box.pos_succ K O h1 h10 s) (B2Box.pos_succ K O h1 h10 k))
      (wt_pos h1 h10 s j (k + 1))

/-- **the short certificate** -/
theorem cert3 (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Z : R) (s l d i : Nat) (hd : s + 1 = l + (d + 1))
    (ms : List (Nat × Nat × (Nat × Nat))) (hc : chk (s + 1) (d + 1) i ms = true)
    (hlo : O.le (cN K l) (K.mul (cN K (s + 1)) Z)) (hhi : O.le (K.mul (cN K (s + 1)) Z) (cN K (s + 1))) :
    O.le K.zero (val K Z K.one ms) := by
  have sp := B2Box.pos_succ K O h1 h10 s
  have z0 : O.le K.zero Z := B2Box.nn_cancel K O _ _ sp (O.le_trans _ _ _ (SU2CharExp.cN_nn K O h1 l) hlo)
  have x0' := B2Box.sub_nn K O _ _ hhi
  have x0 : O.le K.zero (K.mul (cN K (s + 1)) (K.add K.one (K.neg Z))) :=
    O.le_trans _ _ _ x0' (N0Close.le_eq K O _ _ (by generalize cN K (s + 1) = c; lib_ring))
  have z1' := B2Box.nn_cancel K O _ _ sp x0
  have z1 : O.le Z K.one := by
    have t := O.add_le_add _ _ _ _ (O.le_refl Z) z1'
    refine O.le_trans _ _ _ (N0Close.le_eq K O _ _ ?_) (O.le_trans _ _ _ t (N0Close.le_eq K O _ _ ?_))
    · lib_ring
    · lib_ring
  have cs : cN K (s + 1) = K.add (cN K l) (cN K (d + 1)) := by rw [hd]; exact SU2Char.cN_add K l (d + 1)
  have hb := VBox1.box1_nn K O h1 (K.mul (cN K (s + 1)) (K.add K.one (K.neg Z))) K.one
    (K.mul (cN K (s + 1)) (K.add K.one (K.neg Z))) (K.add (K.mul (cN K (s + 1)) Z) (K.neg (cN K l))) 0 (d + 1) (i + i + 1)
    (by show _ = K.add _ (K.mul K.zero K.one)
        generalize K.mul (cN K (s + 1)) (K.add K.one (K.neg Z)) = X
        lib_ring)
    (by have r : K.add (K.mul (cN K (s + 1)) (K.add K.one (K.neg Z))) (K.add (K.mul (cN K (s + 1)) Z) (K.neg (cN K l)))
            = K.add (cN K (s + 1)) (K.neg (cN K l)) := by
          generalize cN K (s + 1) = a
          generalize cN K l = b
          lib_ring
        rw [r, cs]
        generalize cN K (d + 1) = a
        generalize cN K l = b
        lib_ring)
    x0 (B2Box.sub_nn K O _ _ hlo) _ hc
  rw [hv_ev] at hb
  have h := B2Box.nn_cancel K O _ _ (B2Box.pos_pw K O h1 h10 _ (B2Box.pos_succ K O h1 h10 d) (i + i + 1)) hb
  exact B2Box.nn_cancel K O _ _ (wt_pos K O h1 h10 s (i + i + 1) 0)
    (O.le_trans _ _ _ h (tot_le K O h1 (s + 1) i Z z0 z1 ms))

end VTrBox

#print axioms VTrBox.ch_ff
#print axioms VTrBox.row_eq
#print axioms VTrBox.row_top
#print axioms VTrBox.row_le
#print axioms VTrBox.tot_le
#print axioms VTrBox.wt_pos
#print axioms VTrBox.cert3

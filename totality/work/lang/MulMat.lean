/-
  lang/MulMat — the norm of S[y]/(G) over S as a determinant, and its multiplicativity (Trager norms, LGL P2d-0, T4).
  S a commutative ring with a zero test, G = h ++ [1] monic of degree m = h.length, Q = S[y]/(G) (lang/PolQuotZ),
  θ the class of y. The coordinates of a ∈ Q are the coefficients of its reduced polynomial. The (transposed)
  multiplication matrix of g has the columns i < m
      T_g[i] : j ↦ coord_i (g θ^j),
  and the norm is N(g) = det_m T_g. Expanding z = Σ_s coord_s(z) θ^s gives
      coord_i (g1 g2 θ^j) = Σ_l coord_l (g2 θ^j) · coord_i (g1 θ^l),                         (col_mul)
  i.e. T_(g1 g2) = T_(g2) T_(g1) column by column, hence with DetMulN
      N(g1 g2) = N(g2) · N(g1).                                                               (norm_mul)
    coord, short, coord_add, coord_scal, coord_zero      coordinates are additive and S-linear
    Ssum, Hs, ssum_mul, ssum_ev, expand                  z = Σ_s ι(coord_s z) θ^s (Horner form)
    pwQ, Tcol, colsF, TM, normQ, len_colsF, vals_ext, comb_H, col_mul, peq_cols, norm_mul
  Lean 4 core plus lang/AdjRootZ, lang/DetMulN, lang/NormDvd; proofs by hand (lib_ring), no axioms.
-/
import lang.AdjRootZ
import lang.DetMulN
import lang.NormDvd

namespace MulMat

open DetChain DetN
open LibPoly (ev)
open Found.Mot57 (coef Ext)
open Found.Mot58 (addR scal coef_add coef_scal)
open Found.Mot60 (ZTest PolT mk polRing mk_val ext_mk)
open HenselDeg (mk_scal len_scal)
open PolQuot (len_trim len_addR_le)
open PolQuotZ (QT qRing qred red red_len red_short)
open AdjRootZ (iota theta ev_class qred_mul)

variable {R : Type} (K : CRing R) (Z : ZTest K) (h : List R)

/-! ## Coordinates -/

/-- the i-th coordinate (coefficient of the reduced polynomial). -/
def coord (i : Nat) (a : QT K Z h) : R := coef K a.1.1 i

theorem short (a : QT K Z h) : a.1.1.length ≤ h.length := by
  have e := red_len K Z h a.1
  rw [a.2] at e
  exact e

theorem coord_add (i : Nat) (a b : QT K Z h) :
    coord K Z h i ((qRing K Z h).add a b) = K.add (coord K Z h i a) (coord K Z h i b) := by
  have hs : ((polRing K Z).add a.1 b.1).1.length ≤ h.length :=
    Nat.le_trans (len_trim Z.isZ _) (len_addR_le K h.length a.1.1 b.1.1 (short K Z h a) (short K Z h b))
  show coef K (red K Z h ((polRing K Z).add a.1 b.1)).1 i = _
  rw [red_short K Z h _ hs]
  show coef K (mk K Z (addR K a.1.1 b.1.1)).1 i = _
  rw [ext_mk K Z _ i, coef_add]
  rfl

theorem coord_scal (i : Nat) (c : R) (w : QT K Z h) :
    coord K Z h i ((qRing K Z h).mul ((iota K Z h).f c) w) = K.mul c (coord K Z h i w) := by
  have hw : qred K Z h w.1 = w := Subtype.ext w.2
  have e : qred K Z h ((polRing K Z).mul (mk K Z [c]) w.1) = (qRing K Z h).mul (qred K Z h (mk K Z [c])) w :=
    (qred_mul K Z h (mk K Z [c]) w.1).trans (congrArg ((qRing K Z h).mul (qred K Z h (mk K Z [c]))) hw)
  have e2 : (polRing K Z).mul (mk K Z [c]) w.1 = mk K Z (scal K c w.1.1) := by
    rw [mk_scal, mk_val]
  have hs : (mk K Z (scal K c w.1.1)).1.length ≤ h.length :=
    Nat.le_trans (len_trim Z.isZ _) (Nat.le_trans (Nat.le_of_eq (len_scal K c w.1.1)) (short K Z h w))
  show coord K Z h i ((qRing K Z h).mul (qred K Z h (mk K Z [c])) w) = _
  rw [← e, e2]
  show coef K (red K Z h (mk K Z (scal K c w.1.1))).1 i = _
  rw [red_short K Z h _ hs, ext_mk K Z _ i, coef_scal]
  rfl

theorem coord_zero (i : Nat) : coord K Z h i (qRing K Z h).zero = K.zero :=
  congrArg (fun x : PolT K Z => coef K x.1 i) (red_short K Z h (polRing K Z).zero (Nat.zero_le _))

/-! ## Expansion in powers of θ -/

/-- Σ_(s<t) ι(f s) θ^s, in Horner form. -/
def Ssum : Nat → (Nat → R) → QT K Z h
  | 0, _ => (qRing K Z h).zero
  | t + 1, f => (qRing K Z h).add ((iota K Z h).f (f 0)) ((qRing K Z h).mul (theta K Z h) (Ssum t (shc f)))

/-- Σ_(s<t) f(s) · coord_i (g θ^s), recursively. -/
def Hs (i : Nat) : Nat → (Nat → R) → QT K Z h → R
  | 0, _, _ => K.zero
  | t + 1, f, g => K.add (K.mul (f 0) (coord K Z h i g)) (Hs i t (shc f) ((qRing K Z h).mul g (theta K Z h)))

theorem ssum_mul (i : Nat) : ∀ (t : Nat) (f : Nat → R) (g : QT K Z h),
    coord K Z h i ((qRing K Z h).mul g (Ssum K Z h t f)) = Hs K Z h i t f g
  | 0, _, g => by
    show coord K Z h i ((qRing K Z h).mul g (qRing K Z h).zero) = K.zero
    rw [mul_zero (qRing K Z h)]
    exact coord_zero K Z h i
  | t + 1, f, g => by
    have e : (qRing K Z h).mul g ((qRing K Z h).add ((iota K Z h).f (f 0))
          ((qRing K Z h).mul (theta K Z h) (Ssum K Z h t (shc f))))
        = (qRing K Z h).add ((qRing K Z h).mul ((iota K Z h).f (f 0)) g)
          ((qRing K Z h).mul ((qRing K Z h).mul g (theta K Z h)) (Ssum K Z h t (shc f))) := by
      lib_ring
    show coord K Z h i ((qRing K Z h).mul g ((qRing K Z h).add ((iota K Z h).f (f 0))
        ((qRing K Z h).mul (theta K Z h) (Ssum K Z h t (shc f))))) = _
    rw [e, coord_add, coord_scal, ssum_mul i t (shc f) ((qRing K Z h).mul g (theta K Z h))]
    rfl

theorem ssum_ev : ∀ (t : Nat) (q : List R) (f : Nat → R), (∀ s, f s = coef K q s) → q.length ≤ t →
    Ssum K Z h t f = ev (qRing K Z h) (q.map (iota K Z h).f) (theta K Z h)
  | 0, [], _, _, _ => rfl
  | 0, _ :: _, _, _, hl => absurd hl (Nat.not_succ_le_zero _)
  | t + 1, [], f, hf, _ => by
    have ih := ssum_ev t [] (shc f) (fun s => hf (s + 1)) (Nat.zero_le t)
    show (qRing K Z h).add ((iota K Z h).f (f 0)) ((qRing K Z h).mul (theta K Z h) (Ssum K Z h t (shc f)))
      = (qRing K Z h).zero
    rw [ih, hf 0]
    show (qRing K Z h).add ((iota K Z h).f K.zero) ((qRing K Z h).mul (theta K Z h) (qRing K Z h).zero)
      = (qRing K Z h).zero
    rw [(iota K Z h).zero]
    lib_ring
  | t + 1, c :: q, f, hf, hl => by
    have ih := ssum_ev t q (shc f) (fun s => hf (s + 1)) (Nat.le_of_succ_le_succ hl)
    show (qRing K Z h).add ((iota K Z h).f (f 0)) ((qRing K Z h).mul (theta K Z h) (Ssum K Z h t (shc f)))
      = (qRing K Z h).add ((iota K Z h).f c) ((qRing K Z h).mul (theta K Z h)
          (ev (qRing K Z h) (q.map (iota K Z h).f) (theta K Z h)))
    rw [ih]
    exact congrArg (fun u => (qRing K Z h).add ((iota K Z h).f u) ((qRing K Z h).mul (theta K Z h)
      (ev (qRing K Z h) (q.map (iota K Z h).f) (theta K Z h)))) (hf 0)

/-- **z = Σ_(s<m) ι(coord_s z) θ^s.** -/
theorem expand (z : QT K Z h) : Ssum K Z h h.length (fun s => coord K Z h s z) = z :=
  (ssum_ev K Z h h.length z.1.1 _ (fun _ => rfl) (short K Z h z)).trans
    ((ev_class K Z h z.1.1).trans ((congrArg (qred K Z h) (mk_val K Z z.1)).trans (Subtype.ext z.2)))

/-! ## The multiplication matrix -/

/-- θ^j. -/
def pwQ (j : Nat) : QT K Z h := NormDvd.pw (qRing K Z h) (theta K Z h) j

/-- the column i of the transposed multiplication matrix: j ↦ coord_i (g θ^j). -/
def Tcol (g : QT K Z h) (i : Nat) : Nat → R := fun j => coord K Z h i ((qRing K Z h).mul g (pwQ K Z h j))

/-- the columns F 0, F 1, …, F (t − 1). -/
def colsF (F : Nat → Nat → R) : Nat → List (Nat → R)
  | 0 => []
  | t + 1 => F 0 :: colsF (fun i => F (i + 1)) t

/-- the transposed multiplication matrix of g. -/
def TM (g : QT K Z h) : List (Nat → R) := colsF (Tcol K Z h g) h.length

/-- **the norm** N(g) = det T_g. -/
def normQ (g : QT K Z h) : R := det K h.length (TM K Z h g)

theorem len_colsF : ∀ (t : Nat) (F : Nat → Nat → R), (colsF F t).length = t
  | 0, _ => rfl
  | t + 1, F => congrArg (· + 1) (len_colsF t (fun i => F (i + 1)))

theorem vals_ext : ∀ (t : Nat) (b b' : Nat → R), (∀ l, b l = b' l) → DetMulN.vals t b = DetMulN.vals t b'
  | 0, _, _, _ => rfl
  | t + 1, b, b', hb => by
    show b 0 :: DetMulN.vals t (shc b) = b' 0 :: DetMulN.vals t (shc b')
    rw [hb 0, vals_ext t (shc b) (shc b') (fun l => hb (l + 1))]

theorem comb_H (i j : Nat) : ∀ (t : Nat) (F : Nat → Nat → R) (g : QT K Z h),
    comb K (zipL (DetMulN.vals t (Tcol K Z h g i)) (colsF F t)) j = Hs K Z h i t (fun s => F s j) g
  | 0, _, _ => rfl
  | t + 1, F, g => by
    have e1 : coord K Z h i ((qRing K Z h).mul g (pwQ K Z h 0)) = coord K Z h i g := by
      have e : (qRing K Z h).mul g (pwQ K Z h 0) = g := by
        show (qRing K Z h).mul g (qRing K Z h).one = g
        rw [(qRing K Z h).mul_comm, (qRing K Z h).one_mul]
      rw [e]
    have e2 : DetMulN.vals t (shc (Tcol K Z h g i)) = DetMulN.vals t (Tcol K Z h ((qRing K Z h).mul g (theta K Z h)) i) :=
      vals_ext t _ _ (fun l => by
        show coord K Z h i ((qRing K Z h).mul g ((qRing K Z h).mul (pwQ K Z h l) (theta K Z h)))
          = coord K Z h i ((qRing K Z h).mul ((qRing K Z h).mul g (theta K Z h)) (pwQ K Z h l))
        have e : (qRing K Z h).mul g ((qRing K Z h).mul (pwQ K Z h l) (theta K Z h))
            = (qRing K Z h).mul ((qRing K Z h).mul g (theta K Z h)) (pwQ K Z h l) := by lib_ring
        rw [e])
    show K.add (K.mul (coord K Z h i ((qRing K Z h).mul g (pwQ K Z h 0))) (F 0 j))
        (K.mul K.one (comb K (zipL (DetMulN.vals t (shc (Tcol K Z h g i))) (colsF (fun i => F (i + 1)) t)) j))
      = K.add (K.mul (F 0 j) (coord K Z h i g)) (Hs K Z h i t (fun s => F (s + 1) j) ((qRing K Z h).mul g (theta K Z h)))
    rw [e1, e2, comb_H i j t (fun i => F (i + 1)) ((qRing K Z h).mul g (theta K Z h))]
    show K.add (K.mul (coord K Z h i g) (F 0 j))
        (K.mul K.one (Hs K Z h i t (fun s => F (s + 1) j) ((qRing K Z h).mul g (theta K Z h))))
      = K.add (K.mul (F 0 j) (coord K Z h i g)) (Hs K Z h i t (fun s => F (s + 1) j) ((qRing K Z h).mul g (theta K Z h)))
    lib_ring

/-- **T_(g1 g2) = T_(g2) T_(g1), column by column.** -/
theorem col_mul (g1 g2 : QT K Z h) (i j : Nat) :
    Tcol K Z h ((qRing K Z h).mul g1 g2) i j = DetMulN.mulC K (TM K Z h g2) (Tcol K Z h g1 i) j := by
  have e : (qRing K Z h).mul ((qRing K Z h).mul g1 g2) (pwQ K Z h j)
      = (qRing K Z h).mul g1 (Ssum K Z h h.length (fun s => coord K Z h s ((qRing K Z h).mul g2 (pwQ K Z h j)))) := by
    rw [expand, (qRing K Z h).mul_assoc]
  show coord K Z h i ((qRing K Z h).mul ((qRing K Z h).mul g1 g2) (pwQ K Z h j))
    = comb K (zipL (DetMulN.vals (colsF (Tcol K Z h g2) h.length).length (Tcol K Z h g1 i))
        (colsF (Tcol K Z h g2) h.length)) j
  rw [e, ssum_mul, len_colsF]
  exact (comb_H K Z h i j h.length (Tcol K Z h g2) g1).symm

theorem peq_cols (m : Nat) (A : List (Nat → R)) : ∀ (t : Nat) (F1 F12 : Nat → Nat → R),
    (∀ i j, F12 i j = DetMulN.mulC K A (F1 i) j) →
    PeqB m (colsF F12 t) ((colsF F1 t).map (DetMulN.mulC K A))
  | 0, _, _, _ => trivial
  | t + 1, F1, F12, hF => ⟨fun r _ => hF 0 r,
      peq_cols m A t (fun i => F1 (i + 1)) (fun i => F12 (i + 1)) (fun i j => hF (i + 1) j)⟩

/-- **N(g1 g2) = N(g2) N(g1).** -/
theorem norm_mul (g1 g2 : QT K Z h) :
    normQ K Z h ((qRing K Z h).mul g1 g2) = K.mul (normQ K Z h g2) (normQ K Z h g1) := by
  show det K h.length (colsF (Tcol K Z h ((qRing K Z h).mul g1 g2)) h.length)
    = K.mul (det K h.length (colsF (Tcol K Z h g2) h.length)) (det K h.length (colsF (Tcol K Z h g1) h.length))
  rw [det_congr K h.length _ _ (peq_cols K h.length (TM K Z h g2) h.length (Tcol K Z h g1)
    (Tcol K Z h ((qRing K Z h).mul g1 g2)) (fun i j => col_mul K Z h g1 g2 i j))]
  exact DetMulN.det_mul K h.length (TM K Z h g2) (TM K Z h g1) (len_colsF _ _) (len_colsF _ _)

end MulMat

#print axioms MulMat.short
#print axioms MulMat.coord_add
#print axioms MulMat.coord_scal
#print axioms MulMat.coord_zero
#print axioms MulMat.ssum_mul
#print axioms MulMat.ssum_ev
#print axioms MulMat.expand
#print axioms MulMat.len_colsF
#print axioms MulMat.vals_ext
#print axioms MulMat.comb_H
#print axioms MulMat.col_mul
#print axioms MulMat.peq_cols
#print axioms MulMat.norm_mul

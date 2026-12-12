/-
  lib/BernBivIvl.lean — T46 shared library (G1878): the tensor Bernstein check of lib/BernBiv on rational boxes
  L₁/q₁ ≤ x ≤ (L₁ + s₁)/q₁, L₂/q₂ ≤ y ≤ (L₂ + s₂)/q₂ (all of q, s ≥ 1), over every ordered ring with 1 ≠ 0.
  Rows (polynomials in y) are padded to length m, moved to the y-interval (LibBernInterval.ivl) and put in Bernstein form;
  the columns of the result are polynomials in x, each checked on the x-interval by LibBernInterval.bern_ivl.

    len_addL_le, len_smul', len_mulLin, len_shift, len_scl, len_ivl
    row_ivl          (S·Q)·F(u, v) = (S·Q)^m·A(y)   for the moved row form F
    sum_ivl          (S·Q)·Σ_i x^i F_i(u, v) = (S·Q)^m·P(x, y)
    bivIvlOK         the check
    biv_ivl_sound    bivIvlOK ⇒ (x, y) in the box ⇒ 0 ≤ P(x, y)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.BernBiv

namespace LibBernBivIvl
open DetChain LibRing YMChain LibBernCheck LibBernInterval LibBernBiv

def rowsIvl (m : Nat) (q L s : Int) : List (List Int) → List (List Int)
  | [] => []
  | row :: rows => bern (ivl (padTo m row) q L s) :: rowsIvl m q L s rows

def colsIvl (r : Nat) (q L s : Int) : List (List Int) → Bool
  | [] => true
  | c :: cs => allNN (elevN r (bern (ivl c q L s))) && colsIvl r q L s cs

def bivIvlOK (rows : List (List Int)) (mm r qn1 sn1 : Nat) (L1 : Int) (qn2 sn2 : Nat) (L2 : Int) : Bool :=
  lenOK (mm + 1) rows &&
    colsIvl r (Int.ofNat (qn1 + 1)) L1 (Int.ofNat (sn1 + 1))
      (transp (rowsIvl (mm + 1) (Int.ofNat (qn2 + 1)) L2 (Int.ofNat (sn2 + 1)) rows))

theorem len_addL_le : ∀ F G : List Int, F.length ≤ G.length → (addL F G).length = G.length
  | [], _, _ => rfl
  | _ :: _, [], h => absurd h (Nat.not_succ_le_zero _)
  | _ :: as, _ :: bs, h => congrArg Nat.succ (len_addL_le as bs (Nat.le_of_succ_le_succ h))

theorem len_smul' (c : Int) : ∀ T : List Int, (smul c T).length = T.length
  | [] => rfl
  | _ :: as => congrArg Nat.succ (len_smul' c as)

theorem len_addL_ge : ∀ F G : List Int, G.length ≤ F.length → (addL F G).length = F.length
  | [], [], _ => rfl
  | [], _ :: _, h => absurd h (Nat.not_succ_le_zero _)
  | _ :: _, [], _ => rfl
  | _ :: as, _ :: bs, h => congrArg Nat.succ (len_addL_ge as bs (Nat.le_of_succ_le_succ h))

theorem len_mulLin (L : Int) (T : List Int) : (mulLin L T).length = T.length + 1 :=
  len_addL_ge (0 :: T) (smul L T) (by rw [len_smul']; exact Nat.le_succ _)

theorem len_shift (L : Int) : ∀ a : List Int, (shift L a).length = a.length
  | [] => rfl
  | a :: rest => by
    show (addL [a] (mulLin L (shift L rest))).length = rest.length + 1
    rw [len_addL_le [a] _ (by rw [len_mulLin]; exact Nat.succ_le_succ (Nat.zero_le _)), len_mulLin, len_shift L rest]

theorem len_scl (q : Int) : ∀ a : List Int, (scl q a).length = a.length
  | [] => rfl
  | _ :: rest => congrArg Nat.succ (len_scl q rest)

theorem len_sclUp' (s : Int) : ∀ T : List Int, (sclUp s T).length = T.length
  | [] => rfl
  | _ :: as => congrArg Nat.succ ((len_smul' s (sclUp s as)).trans (len_sclUp' s as))

theorem len_ivl (a : List Int) (q L s : Int) : (ivl a q L s).length = a.length :=
  (len_sclUp' s _).trans ((len_shift L _).trans (len_scl q a))

theorem allLen_rowsIvl (mm : Nat) (q L s : Int) : ∀ rows : List (List Int), lenOK (mm + 1) rows = true →
    AllLen (mm + 1) (rowsIvl (mm + 1) q L s rows)
  | [], _ => trivial
  | row :: rows, h => by
    have h2 : (Nat.ble row.length (mm + 1) && lenOK (mm + 1) rows) = true := h
    cases hb : Nat.ble row.length (mm + 1) with
    | false => rw [hb] at h2; exact Bool.noConfusion h2
    | true =>
      rw [hb] at h2
      exact ⟨len_bern_of mm _ ((len_ivl _ q L s).trans (len_padTo (mm + 1) row (Nat.le_of_ble_eq_true hb))),
        allLen_rowsIvl mm q L s rows h2⟩

section
variable {R : Type} (K : CRing R)

/-- **One row:** (S·Q)·F(u, v) = (S·Q)^m·A(y), F the Bernstein form of the moved, padded row. -/
theorem row_ivl (A : List Int) (m : Nat) (hA : A.length ≤ m) (q L s : Int) (y : R) :
    K.mul (K.mul (castZ K s) (castZ K q))
      (evalF K (bern (ivl (padTo m A) q L s)) (K.add (K.mul (castZ K q) y) (K.neg (castZ K L)))
        (K.add (K.add (castZ K L) (castZ K s)) (K.neg (K.mul (castZ K q) y))))
      = K.mul (pw K (K.mul (castZ K s) (castZ K q)) m) (pev K A y) := by
  have huv : K.add (K.add (K.mul (castZ K q) y) (K.neg (castZ K L))) (K.add (K.add (castZ K L) (castZ K s)) (K.neg (K.mul (castZ K q) y)))
      = castZ K s := by
    generalize K.mul (castZ K q) y = Y; generalize castZ K L = C; generalize castZ K s = S; lib_ring
  rw [ev_bern, huv]
  have hb := hev_sclUp K s (K.add (K.mul (castZ K q) y) (K.neg (castZ K L))) (shift L (scl q (padTo m A)))
  rw [len_shift, len_scl, len_padTo m A hA, pev_shift, pev_scl,
    show K.add (K.add (K.mul (castZ K q) y) (K.neg (castZ K L))) (castZ K L) = K.mul (castZ K q) y by
      generalize K.mul (castZ K q) y = Y; generalize castZ K L = C; lib_ring] at hb
  have hq := hev_q K (castZ K q) (padTo m A) y
  rw [len_padTo m A hA, pev_padTo] at hq
  show K.mul (K.mul (castZ K s) (castZ K q)) (hev K (sclUp s (shift L (scl q (padTo m A)))) _ (castZ K s)) = _
  rw [show K.mul (K.mul (castZ K s) (castZ K q)) (hev K (sclUp s (shift L (scl q (padTo m A)))) (K.add (K.mul (castZ K q) y) (K.neg (castZ K L))) (castZ K s))
      = K.mul (castZ K q) (K.mul (castZ K s) (hev K (sclUp s (shift L (scl q (padTo m A)))) (K.add (K.mul (castZ K q) y) (K.neg (castZ K L))) (castZ K s))) by
    generalize hev K _ _ _ = H; generalize castZ K s = S; generalize castZ K q = Q; lib_ring, hb,
    show K.mul (castZ K q) (K.mul (pw K (castZ K s) m) (hev K (padTo m A) (K.mul (castZ K q) y) (castZ K q)))
      = K.mul (pw K (castZ K s) m) (K.mul (castZ K q) (hev K (padTo m A) (K.mul (castZ K q) y) (castZ K q))) by
    generalize hev K _ _ _ = H; generalize castZ K q = Q; generalize pw K (castZ K s) m = P; lib_ring, hq,
    LibEuler.mul_pw_r]
  generalize pev K A y = V; generalize pw K (castZ K s) m = P1; generalize pw K (castZ K q) m = P2; lib_ring

/-- **All rows:** (S·Q)·Σ_i x^i F_i(u, v) = (S·Q)^m·P(x, y). -/
theorem sum_ivl (mm : Nat) (q L s : Int) (x y : R) : ∀ rows : List (List Int), lenOK (mm + 1) rows = true →
    K.mul (K.mul (castZ K s) (castZ K q))
      (sumF K (rowsIvl (mm + 1) q L s rows) x (K.add (K.mul (castZ K q) y) (K.neg (castZ K L)))
        (K.add (K.add (castZ K L) (castZ K s)) (K.neg (K.mul (castZ K q) y))))
      = K.mul (pw K (K.mul (castZ K s) (castZ K q)) (mm + 1)) (pev2 K rows x y)
  | [], _ => by show K.mul _ K.zero = K.mul _ K.zero; lib_ring
  | row :: rows, h => by
    have h2 : (Nat.ble row.length (mm + 1) && lenOK (mm + 1) rows) = true := h
    cases hb : Nat.ble row.length (mm + 1) with
    | false => rw [hb] at h2; exact Bool.noConfusion h2
    | true =>
      rw [hb] at h2
      have hr := row_ivl K row (mm + 1) (Nat.le_of_ble_eq_true hb) q L s y
      have ih := sum_ivl mm q L s x y rows h2
      show K.mul (K.mul (castZ K s) (castZ K q))
          (K.add (evalF K (bern (ivl (padTo (mm + 1) row) q L s)) _ _) (K.mul x (sumF K (rowsIvl (mm + 1) q L s rows) x _ _)))
        = K.mul (pw K (K.mul (castZ K s) (castZ K q)) (mm + 1)) (K.add (pev K row y) (K.mul x (pev2 K rows x y)))
      rw [show ∀ E W : R, K.mul (K.mul (castZ K s) (castZ K q)) (K.add E (K.mul x W))
          = K.add (K.mul (K.mul (castZ K s) (castZ K q)) E) (K.mul x (K.mul (K.mul (castZ K s) (castZ K q)) W)) from
        fun E W => by generalize castZ K s = S; generalize castZ K q = Q; lib_ring, hr, ih]
      generalize pw K (K.mul (castZ K s) (castZ K q)) (mm + 1) = P; generalize pev K row y = V
      generalize pev2 K rows x y = W; lib_ring

variable (O : ORing K) (h10 : K.one ≠ K.zero)

include h10 in
theorem cols_ivl_nn (r qn sn : Nat) (L : Int) (x : R)
    (hlo : O.le K.zero (K.add (K.mul (castN K (qn + 1)) x) (K.neg (castZ K L))))
    (hhi : O.le K.zero (K.add (K.add (castZ K L) (castN K (sn + 1))) (K.neg (K.mul (castN K (qn + 1)) x)))) :
    ∀ T : List (List Int), colsIvl r (Int.ofNat (qn + 1)) L (Int.ofNat (sn + 1)) T = true → ∀ c, c ∈ colVals K T x → O.le K.zero c
  | [], _, _, hc => nomatch hc
  | col :: cols, h, c, hc => by
    have h2 : (allNN (elevN r (bern (ivl col (Int.ofNat (qn + 1)) L (Int.ofNat (sn + 1))))) &&
        colsIvl r (Int.ofNat (qn + 1)) L (Int.ofNat (sn + 1)) cols) = true := h
    cases hb : allNN (elevN r (bern (ivl col (Int.ofNat (qn + 1)) L (Int.ofNat (sn + 1))))) with
    | false => rw [hb] at h2; exact Bool.noConfusion h2
    | true =>
      rw [hb] at h2
      cases hc with
      | head => exact bern_ivl K O h10 col qn sn L r hb x hlo hhi
      | tail _ hc' => exact cols_ivl_nn r qn sn L x hlo hhi cols h2 c hc'

include h10 in
/-- **Tensor Bernstein soundness on a rational box.** -/
theorem biv_ivl_sound (rows : List (List Int)) (mm r qn1 sn1 : Nat) (L1 : Int) (qn2 sn2 : Nat) (L2 : Int)
    (h : bivIvlOK rows mm r qn1 sn1 L1 qn2 sn2 L2 = true) (x y : R)
    (hxl : O.le K.zero (K.add (K.mul (castN K (qn1 + 1)) x) (K.neg (castZ K L1))))
    (hxh : O.le K.zero (K.add (K.add (castZ K L1) (castN K (sn1 + 1))) (K.neg (K.mul (castN K (qn1 + 1)) x))))
    (hyl : O.le K.zero (K.add (K.mul (castN K (qn2 + 1)) y) (K.neg (castZ K L2))))
    (hyh : O.le K.zero (K.add (K.add (castZ K L2) (castN K (sn2 + 1))) (K.neg (K.mul (castN K (qn2 + 1)) y)))) :
    O.le K.zero (pev2 K rows x y) := by
  have h2 : (lenOK (mm + 1) rows && colsIvl r (Int.ofNat (qn1 + 1)) L1 (Int.ofNat (sn1 + 1))
      (transp (rowsIvl (mm + 1) (Int.ofNat (qn2 + 1)) L2 (Int.ofNat (sn2 + 1)) rows))) = true := h
  cases hb : lenOK (mm + 1) rows with
  | false => rw [hb] at h2; exact Bool.noConfusion h2
  | true =>
    rw [hb] at h2
    have hs := sum_ivl K mm (Int.ofNat (qn2 + 1)) L2 (Int.ofNat (sn2 + 1)) x y rows hb
    have eS : castZ K (Int.ofNat (sn2 + 1)) = castN K (sn2 + 1) := rfl
    have eQ : castZ K (Int.ofNat (qn2 + 1)) = castN K (qn2 + 1) := rfl
    rw [eS, eQ, ev_transp K (mm + 1) x _ _ _ (allLen_rowsIvl mm _ L2 _ rows hb)] at hs
    have hE := evalFR_nn K O _ _ hyl hyh _ (cols_ivl_nn K O h10 r qn1 sn1 L1 x hxl hxh _ h2)
    have hSQ : O.le K.zero (K.mul (castN K (sn2 + 1)) (castN K (qn2 + 1))) :=
      O.mul_nonneg _ _ (LibLCHeat.castN_nonneg K O _) (LibLCHeat.castN_nonneg K O _)
    have hSQ0 : K.mul (castN K (sn2 + 1)) (castN K (qn2 + 1)) ≠ K.zero := fun e =>
      castN_succ_ne K O h10 qn2 (O.pos_mul_eq_zero _ _ (LibLCHeat.castN_nonneg K O _) (castN_succ_ne K O h10 sn2) e)
    have h3 := O.mul_nonneg _ _ hSQ hE
    rw [hs] at h3
    exact cancel_nn K O _ _ (LibChebPow.pw_nonneg K O _ hSQ _) (pw_pos K O h10 _ hSQ hSQ0 _) h3

end

/-- Example: 1 − x − y + 2xy ≥ 0 on [0, 1/2] × [1/2, 1] (here: x-interval 0 ≤ 2x ≤ 1, y-interval 1 ≤ 2y ≤ 2). -/
example : bivIvlOK [[1, -1], [-1, 2]] 1 0 1 0 0 1 0 1 = true := rfl

end LibBernBivIvl

#print axioms LibBernBivIvl.len_addL_le
#print axioms LibBernBivIvl.len_smul'
#print axioms LibBernBivIvl.len_addL_ge
#print axioms LibBernBivIvl.len_mulLin
#print axioms LibBernBivIvl.len_shift
#print axioms LibBernBivIvl.len_scl
#print axioms LibBernBivIvl.len_sclUp'
#print axioms LibBernBivIvl.len_ivl
#print axioms LibBernBivIvl.allLen_rowsIvl
#print axioms LibBernBivIvl.row_ivl
#print axioms LibBernBivIvl.sum_ivl
#print axioms LibBernBivIvl.cols_ivl_nn
#print axioms LibBernBivIvl.biv_ivl_sound

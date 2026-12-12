/-
  lib/BernBiv.lean — T46 shared library (G1877): a computable tensor Bernstein check for polynomials in two variables
  on [0, 1]², with soundness over every ordered ring.
  P(x, y) = Σ_i x^i A_i(y) is given by its rows A_i (integer lists, low degree first). Each row is padded to length m and
  put in Bernstein form in y; the columns of the result are polynomials in x, each checked by lib/BernCheck.

    padTo, pev_padTo, len_padTo
    zipCons, transp           transposition of the row forms
    evalFR, colVals, sumF     forms with ring coefficients; column values; Σ_i x^i (row form)_i
    ev_zipCons, ev_transp     Σ_i x^i F_i(u, v) = Σ_k col_k(x) u^k v^(e−k)
    biOK rows m r             the check (row lengths ≤ m + 1, every column passes allNN (elevN r (bern col)))
    biv_sound                 biOK ⇒ 0 ≤ x ≤ 1, 0 ≤ y ≤ 1 ⇒ 0 ≤ P(x, y)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.BernPos

namespace LibBernBiv
open DetChain LibRing YMChain LibBernCheck LibBernInterval

def padTo : Nat → List Int → List Int
  | 0, l => l
  | m + 1, [] => 0 :: padTo m []
  | m + 1, c :: cs => c :: padTo m cs

def zipCons : List Int → List (List Int) → List (List Int)
  | [], _ => []
  | c :: cs, [] => [c] :: zipCons cs []
  | c :: cs, t :: ts => (c :: t) :: zipCons cs ts

def transp : List (List Int) → List (List Int)
  | [] => []
  | F :: Fs => zipCons F (transp Fs)

def bernRows (m : Nat) : List (List Int) → List (List Int)
  | [] => []
  | row :: rows => bern (padTo m row) :: bernRows m rows

def lenOK (m : Nat) : List (List Int) → Bool
  | [] => true
  | row :: rows => Nat.ble row.length m && lenOK m rows

def colsOK (r : Nat) : List (List Int) → Bool
  | [] => true
  | c :: cs => allNN (elevN r (bern c)) && colsOK r cs

def biOK (rows : List (List Int)) (m r : Nat) : Bool := lenOK (m + 1) rows && colsOK r (transp (bernRows (m + 1) rows))

/-- every list has length m -/
def AllLen (m : Nat) : List (List Int) → Prop
  | [] => True
  | F :: Fs => F.length = m ∧ AllLen m Fs

theorem len_padTo : ∀ (m : Nat) (l : List Int), l.length ≤ m → (padTo m l).length = m
  | 0, [], _ => rfl
  | 0, _ :: _, h => absurd h (Nat.not_succ_le_zero _)
  | m + 1, [], _ => congrArg Nat.succ (len_padTo m [] (Nat.zero_le m))
  | m + 1, _ :: cs, h => congrArg Nat.succ (len_padTo m cs (Nat.le_of_succ_le_succ h))

theorem len_bern_of (mm : Nat) : ∀ l : List Int, l.length = mm + 1 → (bern l).length = mm + 1
  | [], h => Nat.noConfusion h
  | a :: rest, h => (len_bern a rest).trans h

theorem len_zipCons : ∀ (F : List Int) (T : List (List Int)), (T = [] ∨ T.length = F.length) → (zipCons F T).length = F.length
  | [], _, _ => rfl
  | _ :: cs, [], _ => congrArg Nat.succ (len_zipCons cs [] (Or.inl rfl))
  | _ :: cs, _ :: ts, h => by
    cases h with
    | inl h => cases h
    | inr h => exact congrArg Nat.succ (len_zipCons cs ts (Or.inr (Nat.succ.inj h)))

theorem transp_len (m : Nat) : ∀ Fs : List (List Int), AllLen m Fs → transp Fs = [] ∨ (transp Fs).length = m
  | [], _ => Or.inl rfl
  | F :: Fs, ⟨hF, hFs⟩ => by
    have h := transp_len m Fs hFs
    refine Or.inr ?_
    show (zipCons F (transp Fs)).length = m
    rw [len_zipCons F (transp Fs) (by rw [hF]; exact h), hF]

section
variable {R : Type} (K : CRing R)

def evalFR : List R → R → R → R
  | [], _, _ => K.zero
  | c :: cs, u, v => K.add (K.mul c (pw K v cs.length)) (K.mul u (evalFR cs u v))

def colVals : List (List Int) → R → List R
  | [], _ => []
  | col :: cols, x => pev K col x :: colVals cols x

def sumF : List (List Int) → R → R → R → R
  | [], _, _, _ => K.zero
  | F :: Fs, x, u, v => K.add (evalF K F u v) (K.mul x (sumF Fs x u v))

def pev2 : List (List Int) → R → R → R
  | [], _, _ => K.zero
  | row :: rows, x, y => K.add (pev K row y) (K.mul x (pev2 rows x y))

theorem len_colVals (x : R) : ∀ T : List (List Int), (colVals K T x).length = T.length
  | [] => rfl
  | _ :: ts => congrArg Nat.succ (len_colVals x ts)

theorem pev_padTo : ∀ (m : Nat) (l : List Int) (x : R), pev K (padTo m l) x = pev K l x
  | 0, _, _ => rfl
  | m + 1, [], x => by
    show K.add (castZ K 0) (K.mul x (pev K (padTo m []) x)) = K.zero
    rw [pev_padTo m [] x]; show K.add K.zero (K.mul x K.zero) = K.zero; lib_ring
  | m + 1, c :: cs, x => by
    show K.add (castZ K c) (K.mul x (pev K (padTo m cs) x)) = K.add (castZ K c) (K.mul x (pev K cs x))
    rw [pev_padTo m cs x]

/-- **Σ over a row form and the column values.** -/
theorem ev_zipCons (x u v : R) : ∀ (F : List Int) (T : List (List Int)), (T = [] ∨ T.length = F.length) →
    evalFR K (colVals K (zipCons F T) x) u v = K.add (evalF K F u v) (K.mul x (evalFR K (colVals K T x) u v))
  | [], [], _ => by show K.zero = K.add K.zero (K.mul x K.zero); lib_ring
  | [], _ :: _, h => by
    cases h with
    | inl h => cases h
    | inr h => exact Nat.noConfusion h
  | c :: cs, [], _ => by
    have hl : (colVals K (zipCons cs []) x).length = cs.length :=
      (len_colVals K x _).trans (len_zipCons cs [] (Or.inl rfl))
    show K.add (K.mul (pev K [c] x) (pw K v (colVals K (zipCons cs []) x).length)) (K.mul u (evalFR K (colVals K (zipCons cs []) x) u v))
      = K.add (K.add (K.mul (castZ K c) (pw K v cs.length)) (K.mul u (evalF K cs u v))) (K.mul x K.zero)
    rw [hl, ev_zipCons x u v cs [] (Or.inl rfl)]
    show K.add (K.mul (K.add (castZ K c) (K.mul x K.zero)) (pw K v cs.length))
      (K.mul u (K.add (evalF K cs u v) (K.mul x K.zero))) = _
    generalize castZ K c = C; generalize pw K v cs.length = P; generalize evalF K cs u v = E; lib_ring
  | c :: cs, t :: ts, h => by
    have h' : ts.length = cs.length := by
      cases h with
      | inl h => cases h
      | inr h => exact Nat.succ.inj h
    have hl : (colVals K (zipCons cs ts) x).length = cs.length :=
      (len_colVals K x _).trans (len_zipCons cs ts (Or.inr h'))
    have hl2 : (colVals K ts x).length = cs.length := (len_colVals K x ts).trans h'
    show K.add (K.mul (pev K (c :: t) x) (pw K v (colVals K (zipCons cs ts) x).length)) (K.mul u (evalFR K (colVals K (zipCons cs ts) x) u v))
      = K.add (K.add (K.mul (castZ K c) (pw K v cs.length)) (K.mul u (evalF K cs u v)))
          (K.mul x (K.add (K.mul (pev K t x) (pw K v (colVals K ts x).length)) (K.mul u (evalFR K (colVals K ts x) u v))))
    rw [hl, hl2, ev_zipCons x u v cs ts (Or.inr h')]
    show K.add (K.mul (K.add (castZ K c) (K.mul x (pev K t x))) (pw K v cs.length))
      (K.mul u (K.add (evalF K cs u v) (K.mul x (evalFR K (colVals K ts x) u v)))) = _
    generalize castZ K c = C; generalize pw K v cs.length = P; generalize evalF K cs u v = E
    generalize pev K t x = Q; generalize evalFR K (colVals K ts x) u v = W; lib_ring

theorem ev_transp (m : Nat) (x u v : R) : ∀ Fs : List (List Int), AllLen m Fs →
    sumF K Fs x u v = evalFR K (colVals K (transp Fs) x) u v
  | [], _ => rfl
  | F :: Fs, ⟨hF, hFs⟩ => by
    show K.add (evalF K F u v) (K.mul x (sumF K Fs x u v)) = evalFR K (colVals K (zipCons F (transp Fs)) x) u v
    rw [ev_zipCons K x u v F (transp Fs) (by rw [hF]; exact transp_len m Fs hFs), ev_transp m x u v Fs hFs]

theorem allLen_bernRows (mm : Nat) : ∀ rows : List (List Int), lenOK (mm + 1) rows = true → AllLen (mm + 1) (bernRows (mm + 1) rows)
  | [], _ => trivial
  | row :: rows, h => by
    have h2 : (Nat.ble row.length (mm + 1) && lenOK (mm + 1) rows) = true := h
    cases hb : Nat.ble row.length (mm + 1) with
    | false => rw [hb] at h2; exact Bool.noConfusion h2
    | true =>
      rw [hb] at h2
      exact ⟨len_bern_of mm _ (len_padTo (mm + 1) row (Nat.le_of_ble_eq_true hb)), allLen_bernRows mm rows h2⟩

theorem sumF_rows (mm : Nat) (x y : R) : ∀ rows : List (List Int),
    sumF K (bernRows (mm + 1) rows) x y (K.add K.one (K.neg y)) = pev2 K rows x y
  | [] => rfl
  | row :: rows => by
    show K.add (evalF K (bern (padTo (mm + 1) row)) y (K.add K.one (K.neg y))) (K.mul x (sumF K (bernRows (mm + 1) rows) x y _))
      = K.add (pev K row y) (K.mul x (pev2 K rows x y))
    rw [ev_bern, show K.add y (K.add K.one (K.neg y)) = K.one by lib_ring, hev_one, pev_padTo, sumF_rows mm x y rows]

variable (O : ORing K)

theorem evalFR_nn (u v : R) (hu : O.le K.zero u) (hv : O.le K.zero v) :
    ∀ cs : List R, (∀ c, c ∈ cs → O.le K.zero c) → O.le K.zero (evalFR K cs u v)
  | [], _ => O.le_refl _
  | c :: cs, h => by
    have e := O.add_le_add _ _ _ _ (O.mul_nonneg _ _ (h c (.head _)) (LibChebPow.pw_nonneg K O v hv cs.length))
      (O.mul_nonneg _ _ hu (evalFR_nn u v hu hv cs (fun c' hc' => h c' (.tail _ hc'))))
    rw [show K.add K.zero K.zero = K.zero by lib_ring] at e
    exact e

theorem cols_nn (r : Nat) (x : R) (hx : O.le K.zero x) (hx1 : O.le K.zero (K.add K.one (K.neg x))) :
    ∀ T : List (List Int), colsOK r T = true → ∀ c, c ∈ colVals K T x → O.le K.zero c
  | [], _, _, hc => nomatch hc
  | col :: cols, h, c, hc => by
    have h2 : (allNN (elevN r (bern col)) && colsOK r cols) = true := h
    cases hb : allNN (elevN r (bern col)) with
    | false => rw [hb] at h2; exact Bool.noConfusion h2
    | true =>
      rw [hb] at h2
      cases hc with
      | head => exact bern_unit_elev K O r col hb x hx hx1
      | tail _ hc' => exact cols_nn r x hx hx1 cols h2 c hc'

/-- **Tensor Bernstein soundness on [0, 1]².** -/
theorem biv_sound (rows : List (List Int)) (mm r : Nat) (h : biOK rows mm r = true) (x y : R)
    (hx : O.le K.zero x) (hx1 : O.le K.zero (K.add K.one (K.neg x)))
    (hy : O.le K.zero y) (hy1 : O.le K.zero (K.add K.one (K.neg y))) : O.le K.zero (pev2 K rows x y) := by
  have h2 : (lenOK (mm + 1) rows && colsOK r (transp (bernRows (mm + 1) rows))) = true := h
  cases hb : lenOK (mm + 1) rows with
  | false => rw [hb] at h2; exact Bool.noConfusion h2
  | true =>
    rw [hb] at h2
    rw [← sumF_rows K mm x y rows, ev_transp K (mm + 1) x y _ _ (allLen_bernRows mm rows hb)]
    exact evalFR_nn K O y _ hy hy1 _ (cols_nn K O r x hx hx1 _ h2)

end

/-- Example: 1 − x − y + 2xy ≥ 0 on [0, 1]² (rows: 1 − y, −1 + 2y). -/
example : biOK [[1, -1], [-1, 2]] 1 0 = true := rfl

theorem demo {R : Type} (K : CRing R) (O : ORing K) (x y : R) (hx : O.le K.zero x) (hx1 : O.le K.zero (K.add K.one (K.neg x)))
    (hy : O.le K.zero y) (hy1 : O.le K.zero (K.add K.one (K.neg y))) : O.le K.zero (pev2 K [[1, -1], [-1, 2]] x y) :=
  biv_sound K O [[1, -1], [-1, 2]] 1 0 rfl x y hx hx1 hy hy1

end LibBernBiv

#print axioms LibBernBiv.len_padTo
#print axioms LibBernBiv.len_bern_of
#print axioms LibBernBiv.len_zipCons
#print axioms LibBernBiv.transp_len
#print axioms LibBernBiv.len_colVals
#print axioms LibBernBiv.pev_padTo
#print axioms LibBernBiv.ev_zipCons
#print axioms LibBernBiv.ev_transp
#print axioms LibBernBiv.allLen_bernRows
#print axioms LibBernBiv.sumF_rows
#print axioms LibBernBiv.evalFR_nn
#print axioms LibBernBiv.cols_nn
#print axioms LibBernBiv.biv_sound
#print axioms LibBernBiv.demo

/-
  lang/VandN — the Vandermonde determinant on DetNChain over any commutative ring (LGL P2d-0, T4, splitting ring).
  Columns V_k = (j ↦ x_k^j), k < t. With the Newton polynomials P_0 = 1, P_(j+1) = (y − x_j) P_j and the
  unitriangular matrix U (column l: j ↦ coeff_l P_j), U V has entries P_j(x_k), which vanish for j > k, so
      det_t V = Π_(k<t) P_k(x_k) = Π_(k<t) Π_(i<k) (x_k − x_i)                               (vand_det, np_ev)
  (DetMulN.det_mul for U V, DetTri.det_tri for det U = 1, DetUpper.det_upper for the upper triangular U V).
    sumT, sumT_congr, sumT_mul, sumT_zero, comb_sum, sum_ev     column combinations as sums
    NP, coef_lin0, coef_linS, np_len, np_high, np_top, prodE, np_ev, lt_succ_cases, np_zero   Newton polynomials
    diagP, tri_cols, dg_cols, diag_one, det1, upper_cols, map_colsG   triangular determinants of colsF matrices
    vand_det                                                    the theorem
  Lean 4 core plus lang/LinFacM, lang/DetMulN, lang/DetUpper, lang/NormScalar, lang/RootScale; proofs by hand, no axioms.
-/
import lang.LinFacM
import lang.DetMulN
import lang.DetUpper
import lang.NormScalar
import lang.RootScale

namespace VandN

open DetChain DetN DetTri
open LibPoly (ev)
open Found.Mot57 (coef)
open Found.Mot58 (addR scal coef_add coef_scal)
open MulMat (colsF len_colsF)
open NormScalar (z0_cols map_shc_cols peq_cols2)
open NormDvd (pw)
open LinFacM (lin)
open RootScale (ev_addR ev_scal)

variable {R : Type} (K : CRing R)

/-! ## Sums -/

/-- Σ_(l<t) f l. -/
def sumT : Nat → (Nat → R) → R
  | 0, _ => K.zero
  | t + 1, f => K.add (f 0) (sumT t (shc f))

theorem sumT_congr : ∀ (t : Nat) (f g : Nat → R), (∀ l, f l = g l) → sumT K t f = sumT K t g
  | 0, _, _, _ => rfl
  | t + 1, f, g, h => by
    show K.add (f 0) (sumT K t (shc f)) = K.add (g 0) (sumT K t (shc g))
    rw [h 0, sumT_congr t (shc f) (shc g) (fun l => h (l + 1))]

theorem sumT_mul (a : R) : ∀ (t : Nat) (g : Nat → R), sumT K t (fun l => K.mul a (g l)) = K.mul a (sumT K t g)
  | 0, _ => (mul_zero K a).symm
  | t + 1, g => by
    show K.add (K.mul a (g 0)) (sumT K t (fun l => K.mul a (shc g l))) = K.mul a (K.add (g 0) (sumT K t (shc g)))
    rw [sumT_mul a t (shc g)]
    lib_ring

theorem sumT_zero : ∀ (t : Nat) (f : Nat → R), (∀ l, f l = K.zero) → sumT K t f = K.zero
  | 0, _, _ => rfl
  | t + 1, f, h => by
    show K.add (f 0) (sumT K t (shc f)) = K.zero
    rw [h 0, sumT_zero t (shc f) (fun l => h (l + 1)), K.zero_add]

theorem comb_sum (j : Nat) : ∀ (t : Nat) (b : Nat → R) (F : Nat → Nat → R),
    comb K (zipL (DetMulN.vals t b) (colsF F t)) j = sumT K t (fun l => K.mul (b l) (F l j))
  | 0, _, _ => rfl
  | t + 1, b, F =>
    congrArg (K.add (K.mul (b 0) (F 0 j))) ((K.one_mul _).trans (comb_sum j t (shc b) (fun i => F (i + 1))))

theorem sum_ev (y : R) : ∀ (t : Nat) (p : List R), p.length ≤ t →
    sumT K t (fun l => K.mul (pw K y l) (coef K p l)) = ev K p y
  | 0, [], _ => rfl
  | 0, _ :: _, h => absurd h (Nat.not_succ_le_zero _)
  | t + 1, [], _ => sumT_zero K (t + 1) _ (fun _ => mul_zero K _)
  | t + 1, c :: q, h => by
    have e : sumT K t (fun l => K.mul (pw K y (l + 1)) (coef K (c :: q) (l + 1)))
        = K.mul y (sumT K t (fun l => K.mul (pw K y l) (coef K q l))) := by
      rw [← sumT_mul]
      exact sumT_congr K t _ _ (fun l => by
        show K.mul (K.mul (pw K y l) y) (coef K q l) = K.mul y (K.mul (pw K y l) (coef K q l))
        lib_ring)
    show K.add (K.mul K.one c) (sumT K t (fun l => K.mul (pw K y (l + 1)) (coef K (c :: q) (l + 1))))
      = K.add c (K.mul y (ev K q y))
    rw [e, sum_ev y t q (Nat.le_of_succ_le_succ h), K.one_mul]

/-! ## Newton polynomials -/

/-- P_0 = 1, P_(j+1) = (y − x_j) P_j. -/
def NP (x : Nat → R) : Nat → List R
  | 0 => [K.one]
  | j + 1 => lin K (x j) (NP x j)

theorem coef_lin0 (r : R) (q : List R) : coef K (lin K r q) 0 = K.add K.zero (K.mul (K.neg r) (coef K q 0)) := by
  show coef K (addR K (K.zero :: q) (scal K (K.neg r) q)) 0 = _
  rw [coef_add, coef_scal]
  rfl

theorem coef_linS (r : R) (q : List R) (l : Nat) :
    coef K (lin K r q) (l + 1) = K.add (coef K q l) (K.mul (K.neg r) (coef K q (l + 1))) := by
  show coef K (addR K (K.zero :: q) (scal K (K.neg r) q)) (l + 1) = _
  rw [coef_add, coef_scal]
  rfl

theorem np_len (x : Nat → R) : ∀ j : Nat, (NP K x j).length ≤ j + 1
  | 0 => Nat.le_refl 1
  | j + 1 => PolQuot.len_addR_le K (j + 2) _ _ (Nat.succ_le_succ (np_len x j))
      (Nat.le_trans (Nat.le_of_eq (HenselDeg.len_scal K _ _)) (Nat.le_succ_of_le (np_len x j)))

theorem np_high (x : Nat → R) : ∀ j l : Nat, j < l → coef K (NP K x j) l = K.zero
  | 0, 0, h => absurd h (Nat.lt_irrefl 0)
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, h => absurd h (Nat.not_lt_zero _)
  | j + 1, l + 1, h => by
    show coef K (lin K (x j) (NP K x j)) (l + 1) = K.zero
    rw [coef_linS, np_high x j l (Nat.lt_of_succ_lt_succ h), np_high x j (l + 1) (Nat.lt_trans (Nat.lt_of_succ_lt_succ h) (Nat.lt_succ_self l)), mul_zero K, K.zero_add]

theorem np_top (x : Nat → R) : ∀ j : Nat, coef K (NP K x j) j = K.one
  | 0 => rfl
  | j + 1 => by
    show coef K (lin K (x j) (NP K x j)) (j + 1) = K.one
    rw [coef_linS, np_top x j, np_high K x j (j + 1) (Nat.lt_succ_self j), mul_zero K, K.add_comm, K.zero_add]

/-- Π_(i<j) (y − x_i). -/
def prodE (x : Nat → R) (y : R) : Nat → R
  | 0 => K.one
  | j + 1 => K.mul (K.add y (K.neg (x j))) (prodE x y j)

theorem np_ev (x : Nat → R) (y : R) : ∀ j : Nat, ev K (NP K x j) y = prodE K x y j
  | 0 => by
    show K.add K.one (K.mul y K.zero) = K.one
    rw [mul_zero K, K.add_comm, K.zero_add]
  | j + 1 => by
    show ev K (addR K (K.zero :: NP K x j) (scal K (K.neg (x j)) (NP K x j))) y
      = K.mul (K.add y (K.neg (x j))) (prodE K x y j)
    rw [ev_addR, ev_scal, ← np_ev x y j]
    show K.add (K.add K.zero (K.mul y (ev K (NP K x j) y))) (K.mul (K.neg (x j)) (ev K (NP K x j) y)) = _
    lib_ring

theorem lt_succ_cases : ∀ k j : Nat, k < j + 1 → k < j ∨ k = j
  | 0, 0, _ => Or.inr rfl
  | 0, _ + 1, _ => Or.inl (Nat.zero_lt_succ _)
  | _ + 1, 0, h => absurd (Nat.lt_of_succ_lt_succ h) (Nat.not_lt_zero _)
  | k + 1, j + 1, h => match lt_succ_cases k j (Nat.lt_of_succ_lt_succ h) with
    | Or.inl hl => Or.inl (Nat.succ_lt_succ hl)
    | Or.inr he => Or.inr (congrArg Nat.succ he)

/-- P_j(x_k) = 0 for k < j. -/
theorem np_zero (x : Nat → R) : ∀ j k : Nat, k < j → ev K (NP K x j) (x k) = K.zero
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | j + 1, k, h => by
    rw [np_ev]
    show K.mul (K.add (x k) (K.neg (x j))) (prodE K x (x k) j) = K.zero
    cases lt_succ_cases k j h with
    | inl hl =>
      rw [← np_ev, np_zero x j k hl, mul_zero K]
    | inr he =>
      rw [he, K.add_neg, zero_mul' K]

/-! ## Triangular colsF matrices -/

/-- the diagonal product G 0 0 · G 1 1 ⋯ (through shifts). -/
def diagP : Nat → (Nat → Nat → R) → R
  | 0, _ => K.one
  | t + 1, G => K.mul (G 0 0) (diagP t (fun i j => G (i + 1) (j + 1)))

theorem tri_cols : ∀ (t : Nat) (G : Nat → Nat → R), (∀ l j, j < l → G l j = K.zero) → Tri K t (colsF G t)
  | 0, _, _ => trivial
  | t + 1, G, hG => ⟨z0_cols K t (fun i => G (i + 1)) (fun i => hG (i + 1) 0 (Nat.zero_lt_succ i)), by
      rw [map_shc_cols]
      exact tri_cols t (fun i j => G (i + 1) (j + 1)) (fun l j h => hG (l + 1) (j + 1) (Nat.succ_lt_succ h))⟩

theorem dg_cols : ∀ (t : Nat) (G : Nat → Nat → R), dg K t (colsF G t) = diagP K t G
  | 0, _ => rfl
  | t + 1, G => by
    show K.mul (G 0 0) (dg K t ((colsF (fun i => G (i + 1)) t).map shc)) = K.mul (G 0 0) (diagP K t (fun i j => G (i + 1) (j + 1)))
    rw [map_shc_cols, dg_cols t (fun i j => G (i + 1) (j + 1))]

theorem diag_one : ∀ (t : Nat) (G : Nat → Nat → R), (∀ l, G l l = K.one) → diagP K t G = K.one
  | 0, _, _ => rfl
  | t + 1, G, h => by
    show K.mul (G 0 0) (diagP K t (fun i j => G (i + 1) (j + 1))) = K.one
    rw [h 0, diag_one t (fun i j => G (i + 1) (j + 1)) (fun l => h (l + 1)), K.one_mul]

theorem det1 (c : Nat → R) : det K 1 [c] = c 0 :=
  (det_first K 0 c [] trivial).trans ((K.mul_comm _ _).trans (K.one_mul _))

theorem upper_cols : ∀ (t : Nat) (G : Nat → Nat → R), (∀ k j, k < j → G k j = K.zero) →
    det K t (colsF G t) = diagP K t G
  | 0, _, _ => rfl
  | t + 1, G, hG => by
    have hz : DetUpper.ZBl K 1 [G 0] := ⟨fun i hi => hG 0 i hi, trivial⟩
    have e := DetUpper.det_upper K t 1 [G 0] (colsF (fun i => G (i + 1)) t) rfl (len_colsF t _) hz
    show det K (t + 1) ([G 0] ++ colsF (fun i => G (i + 1)) t) = K.mul (G 0 0) (diagP K t (fun i j => G (i + 1) (j + 1)))
    rw [e, det1]
    show K.mul (G 0 0) (det K t ((colsF (fun i => G (i + 1)) t).map shc)) = _
    rw [map_shc_cols, upper_cols t (fun i j => G (i + 1) (j + 1)) (fun k j h => hG (k + 1) (j + 1) (Nat.succ_lt_succ h))]

theorem map_colsG (f : (Nat → R) → Nat → R) : ∀ (t : Nat) (F : Nat → Nat → R),
    (colsF F t).map f = colsF (fun k => f (F k)) t
  | 0, _ => rfl
  | t + 1, F => congrArg (List.cons (f (F 0))) (map_colsG f t (fun i => F (i + 1)))

/-! ## The Vandermonde determinant -/

/-- **det_t (x_k^j) = Π_(k<t) P_k(x_k)** (= Π_(k<t) Π_(i<k) (x_k − x_i), np_ev). -/
theorem vand_det (x : Nat → R) (t : Nat) :
    det K t (colsF (fun k j => pw K (x k) j) t) = diagP K t (fun k j => ev K (NP K x j) (x k)) := by
  have hU : det K t (colsF (fun l j => coef K (NP K x j) l) t) = K.one :=
    (det_tri K t _ (len_colsF t _) (tri_cols K t _ (fun l j h => np_high K x j l h))).trans
      ((dg_cols K t _).trans (diag_one K t _ (fun l => np_top K x l)))
  have hm := DetMulN.det_mul K t (colsF (fun l j => coef K (NP K x j) l) t) (colsF (fun k j => pw K (x k) j) t)
    (len_colsF t _) (len_colsF t _)
  rw [hU, K.one_mul, map_colsG] at hm
  rw [← hm, det_congr K t _ _ (peq_cols2 t t
    (fun k => DetMulN.mulC K (colsF (fun l j => coef K (NP K x j) l) t) (fun j => pw K (x k) j))
    (fun k j => ev K (NP K x j) (x k)) (fun k j _ hj => by
    show comb K (zipL (DetMulN.vals (colsF (fun l j => coef K (NP K x j) l) t).length (fun j => pw K (x k) j))
      (colsF (fun l j => coef K (NP K x j) l) t)) j = _
    rw [len_colsF, comb_sum]
    exact sum_ev K (x k) t (NP K x j) (Nat.le_trans (np_len K x j) hj)))]
  exact upper_cols K t _ (fun k j h => np_zero K x j k h)

end VandN

#print axioms VandN.sumT_congr
#print axioms VandN.sumT_mul
#print axioms VandN.sumT_zero
#print axioms VandN.comb_sum
#print axioms VandN.sum_ev
#print axioms VandN.coef_lin0
#print axioms VandN.coef_linS
#print axioms VandN.np_len
#print axioms VandN.np_high
#print axioms VandN.np_top
#print axioms VandN.np_ev
#print axioms VandN.lt_succ_cases
#print axioms VandN.np_zero
#print axioms VandN.tri_cols
#print axioms VandN.dg_cols
#print axioms VandN.diag_one
#print axioms VandN.det1
#print axioms VandN.upper_cols
#print axioms VandN.map_colsG
#print axioms VandN.vand_det

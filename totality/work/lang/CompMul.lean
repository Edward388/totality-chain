/-
  lang/CompMul — the transposed multiplication matrix of θ is the companion matrix (LGL P2d-0, K7c, MG9d-3c-3h).
  In Q = R[y]/(G), G = h ++ [1] monic of degree n = |h| (lang/PolQuotZ), the power θ^n reduces to −h:
      y^n = (−h) + G coefficientwise (mono_split, mono_ext), so red (y^n) = −h (red_top) and
      coord_i (θ^n) = −h_i                                                                         (coord_top),
  while coord_j (θ^(i+1)) = [j = i + 1] for i + 1 < n (lang/NormScalar.coord_pw). Over ℤ the transposed
  multiplication matrix mulMatT h g (entry (i, j) = coord_j (g θ^i)) of θ is therefore the matrix
  lang/CompCP.compT k (coef h) when n = k + 1 (tcol_theta, mt_theta), and by lang/CompCP.comp_cp
      charPoly (mulMatT h θ) = h ++ [1] = G                                                         (cp_theta)
  coefficientwise.
    mono_split, mono_ext, len_negR, red_top, coord_top, uv_beq, le_of_beq_false, mulMatT, lst_ext, mtx_ext,
    tcol_theta, mt_theta, gc_coef, cp_theta
  Lean 4 core plus lang/NormScalar, lang/CompCP; proofs by hand (lib_ring), no axioms.
-/
import lang.NormScalar
import lang.CompCP
import lib.RingTac

namespace CompMul

open DetChain LibRing
open Found.Mot57 (coef Ext)
open Found.Mot58 (addR negR coef_add coef_neg)
open Found.Mot60 (ZTest mk polRing mk_eq ext_mk)
open HenselDeg (mk_add)
open PolQuot (len_trim)
open PolQuotZ (QT qRing qred red red_short red_congr Gm)
open AdjRootZ (theta)
open MulMat (coord pwQ Tcol)
open NormScalar (mono pw_mono coord_pw)
open DetMulN (uv)

section
variable {R : Type} (K : CRing R) (Z : ZTest K)

theorem mono_split : ∀ (h : List R) (i : Nat),
    coef K (mono K h.length) i = K.add (K.neg (coef K h i)) (coef K (h ++ [K.one]) i)
  | [], i => by
    show coef K [K.one] i = K.add (K.neg K.zero) (coef K [K.one] i)
    rw [DetN.neg_zero' K, K.zero_add]
  | a :: _, 0 => by
    show K.zero = K.add (K.neg a) a
    lib_ring
  | _ :: h, i + 1 => mono_split h i

/-- **y^n = (−h) + (h ++ [1]) coefficientwise.** -/
theorem mono_ext (h : List R) : Ext K (mono K h.length) (addR K (negR K h) (h ++ [K.one])) := fun i => by
  rw [coef_add, coef_neg]
  exact mono_split K h i

theorem len_negR : ∀ h : List R, (negR K h).length = h.length
  | [] => rfl
  | _ :: h => congrArg (· + 1) (len_negR h)

/-- **y^n reduces to −h.** -/
theorem red_top (h : List R) : red K Z h (mk K Z (mono K h.length)) = mk K Z (negR K h) := by
  have e : mk K Z (mono K h.length) =
      (polRing K Z).add (mk K Z (negR K h)) ((polRing K Z).mul (polRing K Z).one (Gm K Z h)) := by
    rw [mk_eq K Z _ _ (mono_ext K h), mk_add]
    show (polRing K Z).add (mk K Z (negR K h)) (Gm K Z h) = _
    lib_ring
  rw [red_congr K Z h _ _ ⟨(polRing K Z).one, e⟩]
  exact red_short K Z h _ (Nat.le_trans (len_trim Z.isZ _) (Nat.le_of_eq (len_negR K h)))

/-- **coord_i (θ^n) = −h_i.** -/
theorem coord_top (h : List R) (i : Nat) : coord K Z h i (pwQ K Z h h.length) = K.neg (coef K h i) := by
  rw [pw_mono]
  show coef K (red K Z h (mk K Z (mono K h.length))).1 i = _
  rw [red_top]
  exact (ext_mk K Z _ i).trans (coef_neg K h i)

end

open LibInt (intR)
open LocDich (intZT)
open GalRep (Mat entry charPoly)
open NumField (PEqMod)
open CompDet (Gc)
open CompCP (Fc compT)

theorem uv_beq : ∀ a b : Nat, uv intR a b = cond (Nat.beq b a) 1 0
  | 0, 0 => rfl
  | 0, _ + 1 => rfl
  | _ + 1, 0 => rfl
  | a + 1, b + 1 => uv_beq a b

theorem le_of_beq_false : ∀ i k : Nat, i < k + 1 → Nat.beq i k = false → i + 1 ≤ k
  | 0, 0, _, hb => nomatch hb
  | 0, k + 1, _, _ => Nat.succ_le_succ (Nat.zero_le k)
  | _ + 1, 0, hi, _ => absurd (Nat.le_of_succ_le_succ hi) (Nat.not_succ_le_zero _)
  | i + 1, k + 1, hi, hb => Nat.succ_le_succ (le_of_beq_false i k (Nat.lt_of_succ_lt_succ hi) hb)

/-- **the transposed integer multiplication matrix of g**: entry (i, j) = coord_j (g θ^i). -/
def mulMatT (h : List Int) (g : QT intR intZT h) : Mat :=
  MulMatMod.mtx (fun i j => Tcol intR intZT h g j i) h.length h.length

theorem lst_ext : ∀ (n : Nat) (f g : Nat → Int), (∀ j, j < n → f j = g j) →
    MulMatMod.lst f n = MulMatMod.lst g n
  | 0, _, _, _ => rfl
  | n + 1, f, g, e => by
    show f 0 :: MulMatMod.lst (fun j => f (j + 1)) n = g 0 :: MulMatMod.lst (fun j => g (j + 1)) n
    rw [e 0 (Nat.succ_le_succ (Nat.zero_le n)),
      lst_ext n (fun j => f (j + 1)) (fun j => g (j + 1)) (fun j hj => e (j + 1) (Nat.succ_le_succ hj))]

theorem mtx_ext (n : Nat) : ∀ (t : Nat) (F G : Nat → Nat → Int), (∀ i j, i < t → j < n → F i j = G i j) →
    MulMatMod.mtx F n t = MulMatMod.mtx G n t
  | 0, _, _, _ => rfl
  | t + 1, F, G, e => by
    show MulMatMod.lst (F 0) n :: MulMatMod.mtx (fun i => F (i + 1)) n t =
      MulMatMod.lst (G 0) n :: MulMatMod.mtx (fun i => G (i + 1)) n t
    rw [lst_ext n (F 0) (G 0) (fun j hj => e 0 j (Nat.succ_le_succ (Nat.zero_le t)) hj),
      mtx_ext n t (fun i => F (i + 1)) (fun i => G (i + 1)) (fun i j hi hj => e (i + 1) j (Nat.succ_le_succ hi) hj)]

/-- **the entries of mulMatT h θ are those of the transposed companion matrix.** -/
theorem tcol_theta (h : List Int) (k : Nat) (hn : h.length = k + 1) (i j : Nat) (hi : i < k + 1) :
    Tcol intR intZT h (theta intR intZT h) j i = Fc (coef intR h) k i j := by
  show coord intR intZT h j ((qRing intR intZT h).mul (theta intR intZT h) (pwQ intR intZT h i)) = _
  rw [(qRing intR intZT h).mul_comm]
  show coord intR intZT h j (pwQ intR intZT h (i + 1)) = cond (Nat.beq i k) (-(coef intR h j)) _
  cases hb : Nat.beq i k with
  | true =>
    have e : i = k := Nat.eq_of_beq_eq_true hb
    subst e
    show coord intR intZT h j (pwQ intR intZT h (i + 1)) = -(coef intR h j)
    rw [← hn]
    exact coord_top intR intZT h j
  | false =>
    show coord intR intZT h j (pwQ intR intZT h (i + 1)) = cond (Nat.beq j (i + 1)) 1 0
    have hl : i + 1 + 1 ≤ h.length := by
      rw [hn]
      exact Nat.succ_le_succ (le_of_beq_false i k hi hb)
    rw [coord_pw intR intZT h j (i + 1) hl]
    exact uv_beq (i + 1) j

theorem mt_theta (h : List Int) (k : Nat) (hn : h.length = k + 1) :
    mulMatT h (theta intR intZT h) = compT k (coef intR h) := by
  show MulMatMod.mtx (fun i j => Tcol intR intZT h (theta intR intZT h) j i) h.length h.length =
    MulMatMod.mtx (Fc (coef intR h) k) (k + 1) (k + 1)
  rw [hn]
  exact mtx_ext (k + 1) (k + 1) _ _ (fun i j hi _ => tcol_theta h k hn i j hi)

theorem gc_coef : ∀ h : List Int, Gc (coef intR h) h.length = h ++ [1]
  | [] => rfl
  | a :: h => congrArg (List.cons a) (gc_coef h)

/-- **the characteristic polynomial of the transposed multiplication matrix of θ is G = h ++ [1].** -/
theorem cp_theta (h : List Int) (k : Nat) (hn : h.length = k + 1) :
    PEqMod 0 (charPoly (k + 1) (mulMatT h (theta intR intZT h))) (h ++ [1]) := by
  have g := gc_coef h
  rw [hn] at g
  rw [mt_theta h k hn, ← g]
  exact CompCP.comp_cp k (coef intR h)

end CompMul

#print axioms CompMul.mono_split
#print axioms CompMul.mono_ext
#print axioms CompMul.len_negR
#print axioms CompMul.red_top
#print axioms CompMul.coord_top
#print axioms CompMul.uv_beq
#print axioms CompMul.le_of_beq_false
#print axioms CompMul.mulMatT
#print axioms CompMul.lst_ext
#print axioms CompMul.mtx_ext
#print axioms CompMul.tcol_theta
#print axioms CompMul.mt_theta
#print axioms CompMul.gc_coef
#print axioms CompMul.cp_theta

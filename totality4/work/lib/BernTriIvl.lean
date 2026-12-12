/-
  lib/BernTriIvl.lean — T46 shared library (G1891): the three-variable tensor Bernstein check of lib/BernTri on rational
  boxes. The innermost (z) polynomials are moved to the z-interval (LibBernBivIvl.rowsIvl) and put in Bernstein form; the
  (x, y)-slices are checked on the (x, y)-box by LibBernBivIvl.bivIvlOK.

    blocksIvl, triIvlOK
    ev_tri_ivl       (S·Q)·Σ_i x^i evalFR (colVals T_i y) u v = (S·Q)^m·P(x, y, z)
    tri_ivl_sound    triIvlOK ⇒ (x, y, z) in the box ⇒ 0 ≤ P(x, y, z)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.BernTri
import lib.BernBivIvl

namespace LibBernTriIvl
open DetChain LibRing YMChain LibBernCheck LibBernInterval LibBernBiv LibBernBivIvl LibBernTri

def blocksIvl (m : Nat) (q L s : Int) : List (List (List Int)) → List (List (List Int))
  | [] => []
  | R :: Rs => transp (rowsIvl m q L s (padRows R)) :: blocksIvl m q L s Rs

def slicesIvlOK (mm r qn1 sn1 : Nat) (L1 : Int) (qn2 sn2 : Nat) (L2 : Int) : List (List (List Int)) → Bool
  | [] => true
  | S :: Ss => bivIvlOK S mm r qn1 sn1 L1 qn2 sn2 L2 && slicesIvlOK mm r qn1 sn1 L1 qn2 sn2 L2 Ss

def triIvlOK (rows3 : List (List (List Int))) (m mm r qn1 sn1 : Nat) (L1 : Int) (qn2 sn2 : Nat) (L2 : Int)
    (qn3 sn3 : Nat) (L3 : Int) : Bool :=
  lenOK3 (m + 1) rows3 &&
    slicesIvlOK mm r qn1 sn1 L1 qn2 sn2 L2 (transpG (blocksIvl (m + 1) (Int.ofNat (qn3 + 1)) L3 (Int.ofNat (sn3 + 1)) rows3))

theorem blocksIvl_len (mm : Nat) (q L s : Int) : ∀ Rs : List (List (List Int)), lenOK3 (mm + 1) Rs = true →
    AllLenG (mm + 1) (blocksIvl (mm + 1) q L s Rs)
  | [], _ => trivial
  | R :: Rs, h => by
    have h2 : (lenOK (mm + 1) R && lenOK3 (mm + 1) Rs) = true := h
    cases hb : lenOK (mm + 1) R with
    | false => rw [hb] at h2; exact Bool.noConfusion h2
    | true =>
      rw [hb] at h2
      refine ⟨?_, blocksIvl_len mm q L s Rs h2⟩
      have hA := allLen_rowsIvl mm q L s (padRows R) (lenOK_pad mm R hb)
      cases R with
      | nil =>
        show (zipCons (bern (ivl (padTo (mm + 1) [0]) q L s)) []).length = mm + 1
        rw [len_zipCons _ [] (Or.inl rfl)]; exact hA.1
      | cons r rs =>
        show (zipCons (bern (ivl (padTo (mm + 1) r) q L s)) (transp (rowsIvl (mm + 1) q L s rs))).length = mm + 1
        rw [len_zipCons _ _ (by rw [hA.1]; exact transp_len (mm + 1) _ hA.2), hA.1]

section
variable {R : Type} (K : CRing R)

theorem ev_tri_ivl (mm : Nat) (q L s : Int) (x y z : R) : ∀ rows3 : List (List (List Int)), lenOK3 (mm + 1) rows3 = true →
    K.mul (K.mul (castZ K s) (castZ K q))
      (sumB K (blocksIvl (mm + 1) q L s rows3) x y (K.add (K.mul (castZ K q) z) (K.neg (castZ K L)))
        (K.add (K.add (castZ K L) (castZ K s)) (K.neg (K.mul (castZ K q) z))))
      = K.mul (pw K (K.mul (castZ K s) (castZ K q)) (mm + 1)) (pev3 K rows3 x y z)
  | [], _ => by show K.mul _ K.zero = K.mul _ K.zero; lib_ring
  | B :: Bs, h => by
    have h2 : (lenOK (mm + 1) B && lenOK3 (mm + 1) Bs) = true := h
    cases hb : lenOK (mm + 1) B with
    | false => rw [hb] at h2; exact Bool.noConfusion h2
    | true =>
      rw [hb] at h2
      have hS := sum_ivl K mm q L s y z (padRows B) (lenOK_pad mm B hb)
      rw [ev_transp K (mm + 1) y _ _ _ (allLen_rowsIvl mm q L s (padRows B) (lenOK_pad mm B hb)), pev2_padRows] at hS
      have ih := ev_tri_ivl mm q L s x y z Bs h2
      show K.mul (K.mul (castZ K s) (castZ K q))
          (K.add (evalFR K (colVals K (transp (rowsIvl (mm + 1) q L s (padRows B))) y) _ _)
            (K.mul x (sumB K (blocksIvl (mm + 1) q L s Bs) x y _ _)))
        = K.mul (pw K (K.mul (castZ K s) (castZ K q)) (mm + 1)) (K.add (pev2 K B y z) (K.mul x (pev3 K Bs x y z)))
      rw [show ∀ E W : R, K.mul (K.mul (castZ K s) (castZ K q)) (K.add E (K.mul x W))
          = K.add (K.mul (K.mul (castZ K s) (castZ K q)) E) (K.mul x (K.mul (K.mul (castZ K s) (castZ K q)) W)) from
        fun E W => by generalize castZ K s = S; generalize castZ K q = Q; lib_ring, hS, ih]
      generalize pw K (K.mul (castZ K s) (castZ K q)) (mm + 1) = P; generalize pev2 K B y z = V
      generalize pev3 K Bs x y z = W; lib_ring

variable (O : ORing K) (h10 : K.one ≠ K.zero)

include h10 in
theorem slices_ivl_nn (mm r qn1 sn1 : Nat) (L1 : Int) (qn2 sn2 : Nat) (L2 : Int) (x y : R)
    (hxl : O.le K.zero (K.add (K.mul (castN K (qn1 + 1)) x) (K.neg (castZ K L1))))
    (hxh : O.le K.zero (K.add (K.add (castZ K L1) (castN K (sn1 + 1))) (K.neg (K.mul (castN K (qn1 + 1)) x))))
    (hyl : O.le K.zero (K.add (K.mul (castN K (qn2 + 1)) y) (K.neg (castZ K L2))))
    (hyh : O.le K.zero (K.add (K.add (castZ K L2) (castN K (sn2 + 1))) (K.neg (K.mul (castN K (qn2 + 1)) y)))) :
    ∀ Ss : List (List (List Int)), slicesIvlOK mm r qn1 sn1 L1 qn2 sn2 L2 Ss = true → ∀ c, c ∈ sliceVals K Ss x y → O.le K.zero c
  | [], _, _, hc => nomatch hc
  | S :: Ss, h, c, hc => by
    have h2 : (bivIvlOK S mm r qn1 sn1 L1 qn2 sn2 L2 && slicesIvlOK mm r qn1 sn1 L1 qn2 sn2 L2 Ss) = true := h
    cases hb : bivIvlOK S mm r qn1 sn1 L1 qn2 sn2 L2 with
    | false => rw [hb] at h2; exact Bool.noConfusion h2
    | true =>
      rw [hb] at h2
      cases hc with
      | head => exact biv_ivl_sound K O h10 S mm r qn1 sn1 L1 qn2 sn2 L2 hb x y hxl hxh hyl hyh
      | tail _ hc' => exact slices_ivl_nn mm r qn1 sn1 L1 qn2 sn2 L2 x y hxl hxh hyl hyh Ss h2 c hc'

include h10 in
/-- **Three-variable tensor Bernstein soundness on a rational box.** -/
theorem tri_ivl_sound (rows3 : List (List (List Int))) (m mm r qn1 sn1 : Nat) (L1 : Int) (qn2 sn2 : Nat) (L2 : Int)
    (qn3 sn3 : Nat) (L3 : Int) (h : triIvlOK rows3 m mm r qn1 sn1 L1 qn2 sn2 L2 qn3 sn3 L3 = true) (x y z : R)
    (hxl : O.le K.zero (K.add (K.mul (castN K (qn1 + 1)) x) (K.neg (castZ K L1))))
    (hxh : O.le K.zero (K.add (K.add (castZ K L1) (castN K (sn1 + 1))) (K.neg (K.mul (castN K (qn1 + 1)) x))))
    (hyl : O.le K.zero (K.add (K.mul (castN K (qn2 + 1)) y) (K.neg (castZ K L2))))
    (hyh : O.le K.zero (K.add (K.add (castZ K L2) (castN K (sn2 + 1))) (K.neg (K.mul (castN K (qn2 + 1)) y))))
    (hzl : O.le K.zero (K.add (K.mul (castN K (qn3 + 1)) z) (K.neg (castZ K L3))))
    (hzh : O.le K.zero (K.add (K.add (castZ K L3) (castN K (sn3 + 1))) (K.neg (K.mul (castN K (qn3 + 1)) z)))) :
    O.le K.zero (pev3 K rows3 x y z) := by
  have h2 : (lenOK3 (m + 1) rows3 && slicesIvlOK mm r qn1 sn1 L1 qn2 sn2 L2
      (transpG (blocksIvl (m + 1) (Int.ofNat (qn3 + 1)) L3 (Int.ofNat (sn3 + 1)) rows3))) = true := h
  cases hb : lenOK3 (m + 1) rows3 with
  | false => rw [hb] at h2; exact Bool.noConfusion h2
  | true =>
    rw [hb] at h2
    have hE := ev_tri_ivl K m (Int.ofNat (qn3 + 1)) L3 (Int.ofNat (sn3 + 1)) x y z rows3 hb
    have eS : castZ K (Int.ofNat (sn3 + 1)) = castN K (sn3 + 1) := rfl
    have eQ : castZ K (Int.ofNat (qn3 + 1)) = castN K (qn3 + 1) := rfl
    rw [eS, eQ, ev_slices K (m + 1) x y _ _ _ (blocksIvl_len m _ L3 _ rows3 hb)] at hE
    have hN := evalFR_nn K O _ _ hzl hzh _ (slices_ivl_nn K O h10 mm r qn1 sn1 L1 qn2 sn2 L2 x y hxl hxh hyl hyh _ h2)
    have hSQ : O.le K.zero (K.mul (castN K (sn3 + 1)) (castN K (qn3 + 1))) :=
      O.mul_nonneg _ _ (LibLCHeat.castN_nonneg K O _) (LibLCHeat.castN_nonneg K O _)
    have hSQ0 : K.mul (castN K (sn3 + 1)) (castN K (qn3 + 1)) ≠ K.zero := fun e =>
      castN_succ_ne K O h10 qn3 (O.pos_mul_eq_zero _ _ (LibLCHeat.castN_nonneg K O _) (castN_succ_ne K O h10 sn3) e)
    have h3 := O.mul_nonneg _ _ hSQ hN
    rw [hE] at h3
    exact cancel_nn K O _ _ (LibChebPow.pw_nonneg K O _ hSQ _) (pw_pos K O h10 _ hSQ hSQ0 _) h3

end

/-- Example: (1 − x)(1 − y)(1 − z) + xyz ≥ 0 on [0, 1/2]³ (each interval 0 ≤ 2t ≤ 1). -/
example : triIvlOK [[[1, -1], [-1, 1]], [[-1, 1], [1, 0]]] 1 1 0 1 0 0 1 0 0 1 0 0 = true := rfl

end LibBernTriIvl

#print axioms LibBernTriIvl.blocksIvl_len
#print axioms LibBernTriIvl.ev_tri_ivl
#print axioms LibBernTriIvl.slices_ivl_nn
#print axioms LibBernTriIvl.tri_ivl_sound

/-
  lib/BernTri.lean — T46 shared library (G1885–G1887): a computable tensor Bernstein check for polynomials in three
  variables on [0, 1]³, with soundness over every ordered ring.
  P(x, y, z) = Σ_i x^i B_i(y, z), B_i = Σ_j y^j C_ij(z) (nested integer lists). Each C_ij is put in Bernstein form in z;
  for each z-basis index l the slice Q_l(x, y) = Σ_i Σ_j x^i y^j c_ijl is checked on [0, 1]² by LibBernBiv.biOK, and
  P = Σ_l Q_l(x, y)·z^l (1 − z)^(m−1−l).

    zipConsG, transpG       transposition of lists of lists (generic)
    pev3                    Σ_i x^i pev2 B_i y z
    padRows                 [] ↦ [[0]] (so that every transposed block has full length)
    ev_slices               Σ_i x^i evalFR (colVals T_i y) z v = evalFR (slice values) z v     (LinBasis, G1885)
    ev_tri                  P(x, y, z) = Σ_l Q_l(x, y) z^l v^(m−1−l)                         (G1886)
    triOK, tri_sound        the check and its soundness on [0, 1]³                              (G1887)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.BernBiv

namespace LibBernTri
open DetChain LibRing YMChain LibBernCheck LibBernInterval LibBernBiv

def zipConsG {α : Type} : List α → List (List α) → List (List α)
  | [], _ => []
  | c :: cs, [] => [c] :: zipConsG cs []
  | c :: cs, t :: ts => (c :: t) :: zipConsG cs ts

def transpG {α : Type} : List (List α) → List (List α)
  | [] => []
  | F :: Fs => zipConsG F (transpG Fs)

def padRows : List (List Int) → List (List Int)
  | [] => [[0]]
  | r :: rs => r :: rs

def blocks (m : Nat) : List (List (List Int)) → List (List (List Int))
  | [] => []
  | R :: Rs => transp (bernRows m (padRows R)) :: blocks m Rs

def lenOK3 (m : Nat) : List (List (List Int)) → Bool
  | [] => true
  | R :: Rs => lenOK m R && lenOK3 m Rs

def slicesOK (mm r : Nat) : List (List (List Int)) → Bool
  | [] => true
  | S :: Ss => biOK S mm r && slicesOK mm r Ss

def triOK (rows3 : List (List (List Int))) (m mm r : Nat) : Bool :=
  lenOK3 (m + 1) rows3 && slicesOK mm r (transpG (blocks (m + 1) rows3))

def AllLenG {α : Type} (m : Nat) : List (List α) → Prop
  | [] => True
  | F :: Fs => F.length = m ∧ AllLenG m Fs

theorem len_zipConsG {α : Type} : ∀ (F : List α) (T : List (List α)), (T = [] ∨ T.length = F.length) →
    (zipConsG F T).length = F.length
  | [], _, _ => rfl
  | _ :: cs, [], _ => congrArg Nat.succ (len_zipConsG cs [] (Or.inl rfl))
  | _ :: cs, _ :: ts, h => by
    cases h with
    | inl h => cases h
    | inr h => exact congrArg Nat.succ (len_zipConsG cs ts (Or.inr (Nat.succ.inj h)))

theorem transpG_len {α : Type} (m : Nat) : ∀ Fs : List (List α), AllLenG m Fs → transpG Fs = [] ∨ (transpG Fs).length = m
  | [], _ => Or.inl rfl
  | F :: Fs, ⟨hF, hFs⟩ => by
    have h := transpG_len m Fs hFs
    refine Or.inr ?_
    show (zipConsG F (transpG Fs)).length = m
    rw [len_zipConsG F (transpG Fs) (by rw [hF]; exact h), hF]

theorem lenOK_pad (m : Nat) (R : List (List Int)) (h : lenOK (m + 1) R = true) : lenOK (m + 1) (padRows R) = true := by
  cases R with
  | nil => rfl
  | cons r rs => exact h

theorem blocks_len (mm : Nat) : ∀ Rs : List (List (List Int)), lenOK3 (mm + 1) Rs = true → AllLenG (mm + 1) (blocks (mm + 1) Rs)
  | [], _ => trivial
  | R :: Rs, h => by
    have h2 : (lenOK (mm + 1) R && lenOK3 (mm + 1) Rs) = true := h
    cases hb : lenOK (mm + 1) R with
    | false => rw [hb] at h2; exact Bool.noConfusion h2
    | true =>
      rw [hb] at h2
      refine ⟨?_, blocks_len mm Rs h2⟩
      have hA := allLen_bernRows mm (padRows R) (lenOK_pad mm R hb)
      cases R with
      | nil =>
        show (transp [bern (padTo (mm + 1) [0])]).length = mm + 1
        show (zipCons (bern (padTo (mm + 1) [0])) []).length = mm + 1
        rw [len_zipCons _ [] (Or.inl rfl)]; exact hA.1
      | cons r rs =>
        cases transp_len (mm + 1) _ hA with
        | inl h0 =>
          have : (transp (bernRows (mm + 1) (r :: rs))).length = mm + 1 := by
            show (zipCons (bern (padTo (mm + 1) r)) (transp (bernRows (mm + 1) rs))).length = mm + 1
            rw [len_zipCons _ _ (by rw [hA.1]; exact transp_len (mm + 1) _ hA.2), hA.1]
          exact this
        | inr h1 => exact h1

section
variable {R : Type} (K : CRing R)

def pev3 : List (List (List Int)) → R → R → R → R
  | [], _, _, _ => K.zero
  | B :: Bs, x, y, z => K.add (pev2 K B y z) (K.mul x (pev3 Bs x y z))

def sliceVals : List (List (List Int)) → R → R → List R
  | [], _, _ => []
  | S :: Ss, x, y => pev2 K S x y :: sliceVals Ss x y

theorem len_sliceVals (x y : R) : ∀ Ss : List (List (List Int)), (sliceVals K Ss x y).length = Ss.length
  | [] => rfl
  | _ :: ss => congrArg Nat.succ (len_sliceVals x y ss)

theorem pev2_padRows (R0 : List (List Int)) (y z : R) : pev2 K (padRows R0) y z = pev2 K R0 y z := by
  cases R0 with
  | nil =>
    show K.add (K.add (castZ K 0) (K.mul z K.zero)) (K.mul y K.zero) = K.zero
    show K.add (K.add K.zero (K.mul z K.zero)) (K.mul y K.zero) = K.zero; lib_ring
  | cons r rs => rfl

/-- **LinBasis step:** one more x-block in front of the slices. -/
theorem ev_zipConsG (x y u v : R) : ∀ (T : List (List Int)) (Ss : List (List (List Int))), (Ss = [] ∨ Ss.length = T.length) →
    evalFR K (sliceVals K (zipConsG T Ss) x y) u v
      = K.add (evalFR K (colVals K T y) u v) (K.mul x (evalFR K (sliceVals K Ss x y) u v))
  | [], [], _ => by show K.zero = K.add K.zero (K.mul x K.zero); lib_ring
  | [], _ :: _, h => by
    cases h with
    | inl h => cases h
    | inr h => exact Nat.noConfusion h
  | c :: cs, [], _ => by
    have hl : (sliceVals K (zipConsG cs []) x y).length = cs.length :=
      (len_sliceVals K x y _).trans (len_zipConsG cs [] (Or.inl rfl))
    have hl2 : (colVals K cs y).length = cs.length := len_colVals K y cs
    show K.add (K.mul (pev2 K [c] x y) (pw K v (sliceVals K (zipConsG cs []) x y).length))
        (K.mul u (evalFR K (sliceVals K (zipConsG cs []) x y) u v))
      = K.add (K.add (K.mul (pev K c y) (pw K v (colVals K cs y).length)) (K.mul u (evalFR K (colVals K cs y) u v))) (K.mul x K.zero)
    rw [hl, hl2, ev_zipConsG x y u v cs [] (Or.inl rfl)]
    show K.add (K.mul (K.add (pev K c y) (K.mul x K.zero)) (pw K v cs.length))
      (K.mul u (K.add (evalFR K (colVals K cs y) u v) (K.mul x K.zero))) = _
    generalize pev K c y = C; generalize pw K v cs.length = P; generalize evalFR K (colVals K cs y) u v = E; lib_ring
  | c :: cs, t :: ts, h => by
    have h' : ts.length = cs.length := by
      cases h with
      | inl h => cases h
      | inr h => exact Nat.succ.inj h
    have hl : (sliceVals K (zipConsG cs ts) x y).length = cs.length :=
      (len_sliceVals K x y _).trans (len_zipConsG cs ts (Or.inr h'))
    have hl2 : (colVals K cs y).length = cs.length := len_colVals K y cs
    have hl3 : (sliceVals K ts x y).length = cs.length := (len_sliceVals K x y ts).trans h'
    show K.add (K.mul (pev2 K (c :: t) x y) (pw K v (sliceVals K (zipConsG cs ts) x y).length))
        (K.mul u (evalFR K (sliceVals K (zipConsG cs ts) x y) u v))
      = K.add (K.add (K.mul (pev K c y) (pw K v (colVals K cs y).length)) (K.mul u (evalFR K (colVals K cs y) u v)))
          (K.mul x (K.add (K.mul (pev2 K t x y) (pw K v (sliceVals K ts x y).length)) (K.mul u (evalFR K (sliceVals K ts x y) u v))))
    rw [hl, hl2, hl3, ev_zipConsG x y u v cs ts (Or.inr h')]
    show K.add (K.mul (K.add (pev K c y) (K.mul x (pev2 K t x y))) (pw K v cs.length))
      (K.mul u (K.add (evalFR K (colVals K cs y) u v) (K.mul x (evalFR K (sliceVals K ts x y) u v)))) = _
    generalize pev K c y = C; generalize pw K v cs.length = P; generalize evalFR K (colVals K cs y) u v = E
    generalize pev2 K t x y = Q; generalize evalFR K (sliceVals K ts x y) u v = W; lib_ring

def sumB : List (List (List Int)) → R → R → R → R → R
  | [], _, _, _, _ => K.zero
  | T :: Ts, x, y, u, v => K.add (evalFR K (colVals K T y) u v) (K.mul x (sumB Ts x y u v))

/-- **LinBasis (G1885):** Σ_i x^i evalFR (colVals T_i y) = evalFR (slice values). -/
theorem ev_slices (m : Nat) (x y u v : R) : ∀ Ts : List (List (List Int)), AllLenG m Ts →
    sumB K Ts x y u v = evalFR K (sliceVals K (transpG Ts) x y) u v
  | [], _ => rfl
  | T :: Ts, ⟨hT, hTs⟩ => by
    show K.add (evalFR K (colVals K T y) u v) (K.mul x (sumB K Ts x y u v)) = evalFR K (sliceVals K (zipConsG T (transpG Ts)) x y) u v
    rw [ev_zipConsG K x y u v T (transpG Ts) (by rw [hT]; exact transpG_len m Ts hTs), ev_slices m x y u v Ts hTs]

/-- **G1886:** P(x, y, z) = Σ_l Q_l(x, y)·z^l (1 − z)^(m−1−l). -/
theorem ev_tri (mm : Nat) (x y z : R) : ∀ rows3 : List (List (List Int)), lenOK3 (mm + 1) rows3 = true →
    pev3 K rows3 x y z = sumB K (blocks (mm + 1) rows3) x y z (K.add K.one (K.neg z))
  | [], _ => rfl
  | B :: Bs, h => by
    have h2 : (lenOK (mm + 1) B && lenOK3 (mm + 1) Bs) = true := h
    cases hb : lenOK (mm + 1) B with
    | false => rw [hb] at h2; exact Bool.noConfusion h2
    | true =>
      rw [hb] at h2
      show K.add (pev2 K B y z) (K.mul x (pev3 K Bs x y z))
        = K.add (evalFR K (colVals K (transp (bernRows (mm + 1) (padRows B))) y) z (K.add K.one (K.neg z)))
            (K.mul x (sumB K (blocks (mm + 1) Bs) x y z (K.add K.one (K.neg z))))
      rw [← ev_transp K (mm + 1) y z _ _ (allLen_bernRows mm (padRows B) (lenOK_pad mm B hb)), sumF_rows, pev2_padRows,
        ev_tri mm x y z Bs h2]

variable (O : ORing K)

theorem slices_nn (mm r : Nat) (x y : R) (hx : O.le K.zero x) (hx1 : O.le K.zero (K.add K.one (K.neg x)))
    (hy : O.le K.zero y) (hy1 : O.le K.zero (K.add K.one (K.neg y))) :
    ∀ Ss : List (List (List Int)), slicesOK mm r Ss = true → ∀ c, c ∈ sliceVals K Ss x y → O.le K.zero c
  | [], _, _, hc => nomatch hc
  | S :: Ss, h, c, hc => by
    have h2 : (biOK S mm r && slicesOK mm r Ss) = true := h
    cases hb : biOK S mm r with
    | false => rw [hb] at h2; exact Bool.noConfusion h2
    | true =>
      rw [hb] at h2
      cases hc with
      | head => exact biv_sound K O S mm r hb x y hx hx1 hy hy1
      | tail _ hc' => exact slices_nn mm r x y hx hx1 hy hy1 Ss h2 c hc'

/-- **G1887: tensor Bernstein soundness on [0, 1]³.** -/
theorem tri_sound (rows3 : List (List (List Int))) (m mm r : Nat) (h : triOK rows3 m mm r = true) (x y z : R)
    (hx : O.le K.zero x) (hx1 : O.le K.zero (K.add K.one (K.neg x)))
    (hy : O.le K.zero y) (hy1 : O.le K.zero (K.add K.one (K.neg y)))
    (hz : O.le K.zero z) (hz1 : O.le K.zero (K.add K.one (K.neg z))) : O.le K.zero (pev3 K rows3 x y z) := by
  have h2 : (lenOK3 (m + 1) rows3 && slicesOK mm r (transpG (blocks (m + 1) rows3))) = true := h
  cases hb : lenOK3 (m + 1) rows3 with
  | false => rw [hb] at h2; exact Bool.noConfusion h2
  | true =>
    rw [hb] at h2
    rw [ev_tri K m x y z rows3 hb, ev_slices K (m + 1) x y z _ _ (blocks_len m rows3 hb)]
    exact evalFR_nn K O z _ hz hz1 _ (slices_nn K O mm r x y hx hx1 hy hy1 _ h2)

end

/-- Example: (1 − x)(1 − y)(1 − z) + xyz = 1 − x − y − z + xy + yz + xz ≥ 0 on [0, 1]³. -/
example : triOK [[[1, -1], [-1, 1]], [[-1, 1], [1, 0]]] 1 1 0 = true := rfl

theorem demo {R : Type} (K : CRing R) (O : ORing K) (x y z : R)
    (hx : O.le K.zero x) (hx1 : O.le K.zero (K.add K.one (K.neg x)))
    (hy : O.le K.zero y) (hy1 : O.le K.zero (K.add K.one (K.neg y)))
    (hz : O.le K.zero z) (hz1 : O.le K.zero (K.add K.one (K.neg z))) :
    O.le K.zero (pev3 K [[[1, -1], [-1, 1]], [[-1, 1], [1, 0]]] x y z) :=
  tri_sound K O _ 1 1 0 rfl x y z hx hx1 hy hy1 hz hz1

end LibBernTri

#print axioms LibBernTri.len_zipConsG
#print axioms LibBernTri.transpG_len
#print axioms LibBernTri.lenOK_pad
#print axioms LibBernTri.blocks_len
#print axioms LibBernTri.len_sliceVals
#print axioms LibBernTri.pev2_padRows
#print axioms LibBernTri.ev_zipConsG
#print axioms LibBernTri.ev_slices
#print axioms LibBernTri.ev_tri
#print axioms LibBernTri.slices_nn
#print axioms LibBernTri.tri_sound
#print axioms LibBernTri.demo

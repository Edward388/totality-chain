/-
  lang/CompCH — Cayley–Hamilton for the multiplication matrices of a layer (LGL P2d-0, K7c, MG9d-3c-3h). In
  Q = ℤ[y]/(G), G = h ++ [1] monic of degree n = |h| = k + 1 (lang/PolQuotZ), every g ∈ Q is a root of the
  characteristic polynomial of its transposed integer multiplication matrix A = mulMatT h g
  (entry (r, j) = coord_j (g θ^r), lang/CompMul):
      charPoly (A) evaluated at g = 0 in Q                                                       (cayley_hamilton)
  Evaluating charPoly = detP (X I − A) at g is the column determinant of g I − A over Q (lang/DetPBridge.bridge;
  entries ev_xe), and the columns c_j of g I − A satisfy the row relation Σ_j θ^j c_j (r) = g θ^r − g θ^r = 0:
  the Kronecker part gives θ^r g (lang/CHSum.sumW_kron) and the matrix part is the expansion of g θ^r in powers
  of θ (lang/CHSum.sumW_horner, ssum_horner, lang/MulMat.expand). The relation has leading weight θ^0 = 1, so
  the determinant vanishes (lang/DetRel.det_rel_lst).
    beq_self, beq_ne, ev_xe, ssum_horner, row_rel, cayley_hamilton
  Lean 4 core plus lang/CHSum, lang/DetPBridge, lang/CompMul; proofs by hand (lib_ring), no axioms.
-/
import lang.CHSum
import lang.DetPBridge
import lang.CompMul
import lib.RingTac

namespace CompCH

open DetChain LibRing
open LibInt (intR)
open Found.Mot55 (RHom)
open GalRep (Mat entry charPoly detP xMinus)
open DetPTab (xe xMinus_tab tab)
open DetPEval (evR)
open DetPBridge (lstC bridge)
open DetRel (sumW det_rel_lst)
open CHSum (horner sumW_add sumW_neg sumW_congr sumW_kron sumW_horner)
open PolQuotZ (QT qRing)
open AdjRootZ (iota theta)
open MulMat (coord Ssum pwQ Tcol expand)
open LocDich (intZT)
open CompMul (mulMatT)

theorem beq_self : ∀ a : Nat, Nat.beq a a = true
  | 0 => rfl
  | a + 1 => beq_self a

theorem beq_ne : ∀ a b : Nat, b ≠ a → Nat.beq a b = false
  | 0, 0, h => absurd rfl h
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, _ => rfl
  | a + 1, b + 1, h => beq_ne a b (fun e => h (congrArg (· + 1) e))

section
variable {R : Type} (K : CRing R) (φ : RHom intR K) (x : R)

/-- the entry (i, j) of X I − A evaluated at x: x [i = j] − φ (A_ij). -/
theorem ev_xe (A : Mat) (i j : Nat) :
    evR K φ x (xe A i j) = K.add (K.neg (φ.f (entry A i j))) (cond (Nat.beq i j) x K.zero) := by
  have hn : φ.f (-(entry A i j)) = K.neg (φ.f (entry A i j)) := φ.neg (entry A i j)
  have h1 : φ.f 1 = K.one := φ.one
  cases hb : Nat.beq i j with
  | true =>
    have e : xe A i j = [-(entry A i j), 1] := by
      show (if Nat.beq i j = true then [-(entry A i j), 1] else [-(entry A i j)]) = _
      rw [hb]
      rfl
    rw [e]
    show K.add (φ.f (-(entry A i j))) (K.mul x (K.add (φ.f 1) (K.mul x K.zero)))
      = K.add (K.neg (φ.f (entry A i j))) x
    rw [hn, h1]
    lib_ring
  | false =>
    have e : xe A i j = [-(entry A i j)] := by
      show (if Nat.beq i j = true then [-(entry A i j), 1] else [-(entry A i j)]) = _
      rw [hb]
      rfl
    rw [e]
    show K.add (φ.f (-(entry A i j))) (K.mul x K.zero) = K.add (K.neg (φ.f (entry A i j))) K.zero
    rw [hn]
    lib_ring

end

section
variable (h : List Int)

/-- the Horner form of MulMat.Ssum. -/
theorem ssum_horner : ∀ (t : Nat) (f : Nat → Int),
    Ssum intR intZT h t f = horner (qRing intR intZT h) (theta intR intZT h) t (fun s => (iota intR intZT h).f (f s))
  | 0, _ => rfl
  | t + 1, f => by
    show (qRing intR intZT h).add ((iota intR intZT h).f (f 0))
        ((qRing intR intZT h).mul (theta intR intZT h) (Ssum intR intZT h t (fun s => f (s + 1))))
      = (qRing intR intZT h).add ((iota intR intZT h).f (f 0))
        ((qRing intR intZT h).mul (theta intR intZT h)
          (horner (qRing intR intZT h) (theta intR intZT h) t (fun s => (iota intR intZT h).f (f (s + 1)))))
    rw [ssum_horner t (fun s => f (s + 1))]

/-- **the row relation** Σ_j θ^j (g I − A)_(r j) = 0 for r < n. -/
theorem row_rel (k : Nat) (g : QT intR intZT h) (hl : h.length = k + 1) (r : Nat) (hr : r < k + 1) :
    sumW (qRing intR intZT h) (NormDvd.pw (qRing intR intZT h) (theta intR intZT h))
      (fun c i => evR (qRing intR intZT h) (iota intR intZT h) g (xe (mulMatT h g) i c)) (k + 1) r
      = (qRing intR intZT h).zero := by
  have hr' : r < h.length := by rw [hl]; exact hr
  have e1 := sumW_congr (qRing intR intZT h) r (k + 1) (NormDvd.pw (qRing intR intZT h) (theta intR intZT h))
    (fun c i => evR (qRing intR intZT h) (iota intR intZT h) g (xe (mulMatT h g) i c))
    (fun c i => (qRing intR intZT h).add
      ((qRing intR intZT h).neg ((iota intR intZT h).f (entry (mulMatT h g) i c)))
      (cond (Nat.beq i c) g (qRing intR intZT h).zero))
    (fun c _ => ev_xe (qRing intR intZT h) (iota intR intZT h) g (mulMatT h g) r c)
  rw [e1, sumW_add, sumW_neg]
  have e2 := sumW_congr (qRing intR intZT h) r (k + 1) (NormDvd.pw (qRing intR intZT h) (theta intR intZT h))
    (fun c i => (iota intR intZT h).f (entry (mulMatT h g) i c))
    (fun c _ => (iota intR intZT h).f (coord intR intZT h c ((qRing intR intZT h).mul g (pwQ intR intZT h r))))
    (fun c hc => by
      have hc' : c < h.length := by rw [hl]; exact hc
      have he : entry (mulMatT h g) r c = Tcol intR intZT h g c r :=
        CompCP.entry_mtx (fun i j => Tcol intR intZT h g j i) h.length h.length r c hr' hc'
      rw [he]
      rfl)
  have ex := expand intR intZT h ((qRing intR intZT h).mul g (pwQ intR intZT h r))
  rw [hl, ssum_horner] at ex
  rw [e2, sumW_horner, ex]
  have e3 := sumW_kron (qRing intR intZT h) r (k + 1) (NormDvd.pw (qRing intR intZT h) (theta intR intZT h))
    (fun c i => cond (Nat.beq i c) g (qRing intR intZT h).zero) r hr
    (fun c _ hne => by
      show cond (Nat.beq r c) g (qRing intR intZT h).zero = (qRing intR intZT h).zero
      rw [beq_ne r c hne]
      rfl)
  rw [e3]
  show (qRing intR intZT h).add ((qRing intR intZT h).neg ((qRing intR intZT h).mul g (pwQ intR intZT h r)))
      ((qRing intR intZT h).mul (pwQ intR intZT h r) (cond (Nat.beq r r) g (qRing intR intZT h).zero))
    = (qRing intR intZT h).zero
  rw [beq_self r]
  show (qRing intR intZT h).add ((qRing intR intZT h).neg ((qRing intR intZT h).mul g (pwQ intR intZT h r)))
      ((qRing intR intZT h).mul (pwQ intR intZT h r) g) = (qRing intR intZT h).zero
  lib_ring

/-- **Cayley–Hamilton in the layer**: g is a root of the characteristic polynomial of mulMatT h g. -/
theorem cayley_hamilton (k : Nat) (g : QT intR intZT h) (hl : h.length = k + 1) :
    evR (qRing intR intZT h) (iota intR intZT h) g (charPoly (k + 1) (mulMatT h g)) = (qRing intR intZT h).zero := by
  show evR (qRing intR intZT h) (iota intR intZT h) g (detP (k + 1) (xMinus (k + 1) (mulMatT h g))) = _
  have ht : xMinus (k + 1) (mulMatT h g) = tab (fun i j => xe (mulMatT h g) i j) (k + 1) :=
    xMinus_tab (k + 1) (mulMatT h g)
  rw [ht, bridge (qRing intR intZT h) (iota intR intZT h) g (k + 1) (fun i j => xe (mulMatT h g) i j)]
  exact det_rel_lst (qRing intR intZT h) k (NormDvd.pw (qRing intR intZT h) (theta intR intZT h))
    (fun c i => evR (qRing intR intZT h) (iota intR intZT h) g (xe (mulMatT h g) i c)) (fun r hr => by
      have e := row_rel h k g hl r hr
      have e0 : sumW (qRing intR intZT h) (NormDvd.pw (qRing intR intZT h) (theta intR intZT h))
          (fun c i => evR (qRing intR intZT h) (iota intR intZT h) g (xe (mulMatT h g) i c)) (k + 1) r
        = (qRing intR intZT h).add ((qRing intR intZT h).mul (qRing intR intZT h).one
            (evR (qRing intR intZT h) (iota intR intZT h) g (xe (mulMatT h g) r 0)))
          (sumW (qRing intR intZT h) (fun c => NormDvd.pw (qRing intR intZT h) (theta intR intZT h) (c + 1))
            (fun c i => evR (qRing intR intZT h) (iota intR intZT h) g (xe (mulMatT h g) i (c + 1))) k r) := rfl
      rw [e0, (qRing intR intZT h).one_mul] at e
      exact e)

end

end CompCH

#print axioms CompCH.beq_self
#print axioms CompCH.beq_ne
#print axioms CompCH.ev_xe
#print axioms CompCH.ssum_horner
#print axioms CompCH.row_rel
#print axioms CompCH.cayley_hamilton

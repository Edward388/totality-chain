/-
  lang/LayerDiv — the division function by ℓ in the layer ℤ[y]/(G) (LGL P2d-0, T4, Tr23f-3g, K7c, MG9c-8b). For
  G = g ++ [1] and L > 0, divide the reduced representative of z coefficientwise by L (lib/RatBase.divI, no choice):
      dvL z = class of (z_0 / L, …, z_(r-1) / L).
  If z = ι(L) a, every coefficient of z is L times a coefficient of a, so the division is exact and
      z = ι(L) a  ⇒  z = ι(L) · dvL z                                                             (hdv)
  which is the division-function hypothesis of lang/ConjRootSeq. With ℓ = l′ + 2 not a zero divisor
  (lang/ScalarQ.l_nzd) the k-fold division recovers the quotient by ℓ^k (dvk_layer).
    len_map, scal_div, dvL_val, coef_of_mul, hdv, dvk_layer
  Lean 4 core plus lang/ScalarQ, lang/ConjRootSeq and lib/RatBase; proofs by hand, no axioms.
-/
import lang.ScalarQ
import lang.ConjRootSeq
import lib.RatBase

namespace LayerDiv

open DetChain LibRing
open LibInt (intR i_mul_comm)
open LibRat (absN absM divI divI_mul)
open Found.Mot57 (coef Ext)
open Found.Mot58 (scal coef_scal)
open Found.Mot60 (ZTest PolT mk polRing mk_val mk_eq ext_mk)
open PolQuotZ (QT qRing qred red red_short)
open AdjRootZ (iota)
open LocDich (intZT)

theorem len_map (f : Int → Int) : ∀ l : List Int, (l.map f).length = l.length
  | [] => rfl
  | _ :: l => congrArg Nat.succ (len_map f l)

/-- **exact coefficientwise division**: if L divides every coefficient, L · (l / L) = l coefficientwise. -/
theorem scal_div (L : Nat) (hL : 0 < L) : ∀ l : List Int, (∀ i, L ∣ absN (coef intR l i)) →
    Ext intR (scal intR (Int.ofNat L) (l.map (fun x => divI x L))) l
  | [], _ => fun _ => rfl
  | x :: l, h => fun i => match i with
    | 0 => by
      show Int.mul (Int.ofNat L) (divI x L) = x
      exact (i_mul_comm (Int.ofNat L) (divI x L)).trans (divI_mul x L hL (h 0)).symm
    | j + 1 => scal_div L hL l (fun i => h (i + 1)) j

/-- the division function of the layer. -/
def dvL (g : List Int) (L : Nat) (z : QT intR intZT g) : QT intR intZT g :=
  qred intR intZT g (mk intR intZT (z.1.1.map (fun x => divI x L)))

theorem dvL_val (g : List Int) (L : Nat) (z : QT intR intZT g) :
    (dvL g L z).1 = mk intR intZT (z.1.1.map (fun x => divI x L)) :=
  red_short intR intZT g _ (Nat.le_trans (PolQuot.len_trim _ _)
    (Nat.le_trans (Nat.le_of_eq (len_map _ z.1.1)) (ScalarQ.len_red g z)))

/-- the coefficients of ι(c) a are c times those of a. -/
theorem coef_of_mul (g : List Int) (c : Int) (z a : QT intR intZT g)
    (h : z = (qRing intR intZT g).mul ((iota intR intZT g).f c) a) (i : Nat) :
    coef intR z.1.1 i = intR.mul c (coef intR a.1.1 i) := by
  have e : z.1 = mk intR intZT (scal intR c a.1.1) := by
    rw [h, ScalarQ.mul_iota]
    exact ScalarQ.red_scal g c a
  rw [e]
  exact (ext_mk intR intZT _ i).trans (coef_scal intR c a.1.1 i)

/-- **the division function of the layer divides exactly**: z = ι(L) a ⇒ z = ι(L) · dvL z. -/
theorem hdv (g : List Int) (L : Nat) (hL : 0 < L) (z a : QT intR intZT g)
    (h : z = (qRing intR intZT g).mul ((iota intR intZT g).f (Int.ofNat L)) a) :
    z = (qRing intR intZT g).mul ((iota intR intZT g).f (Int.ofNat L)) (dvL g L z) := by
  have hd : ∀ i, L ∣ absN (coef intR z.1.1 i) := fun i => by
    rw [coef_of_mul g (Int.ofNat L) z a h i]
    show L ∣ absN (Int.mul (Int.ofNat L) (coef intR a.1.1 i))
    have e3 : Int.mul (Int.ofNat L) (coef intR a.1.1 i) = coef intR a.1.1 i * Int.ofNat L :=
      i_mul_comm (Int.ofNat L) (coef intR a.1.1 i)
    rw [e3, absM]
    exact ⟨absN (coef intR a.1.1 i), Nat.mul_comm _ _⟩
  have e2 : mk intR intZT (scal intR (Int.ofNat L) (dvL g L z).1.1) = z.1 := by
    rw [dvL_val]
    refine (mk_eq intR intZT _ _ ?_).trans (mk_val intR intZT z.1)
    intro i
    rw [coef_scal, ext_mk intR intZT _ i, ← coef_scal]
    exact scal_div L hL z.1.1 hd i
  rw [ScalarQ.mul_iota, e2]
  exact (RootSeqLayer.qred_val g z).symm

/-- **dividing k times by ℓ in the layer recovers the quotient by ℓ^k.** -/
theorem dvk_layer (g : List Int) (l' k : Nat) (z w : QT intR intZT g)
    (h : z = (qRing intR intZT g).mul (pw (qRing intR intZT g) ((iota intR intZT g).f (Int.ofNat (l' + 2))) k) w) :
    ConjRootSeq.dvk (dvL g (l' + 2)) k z = w :=
  ConjRootSeq.dvk_spec (qRing intR intZT g) ((iota intR intZT g).f (Int.ofNat (l' + 2)))
    (fun x hx => ScalarQ.l_nzd g l' x hx) (dvL g (l' + 2))
    (fun z a hz => hdv g (l' + 2) (Nat.zero_lt_succ _) z a hz) k z w h

end LayerDiv

#print axioms LayerDiv.len_map
#print axioms LayerDiv.scal_div
#print axioms LayerDiv.dvL_val
#print axioms LayerDiv.coef_of_mul
#print axioms LayerDiv.hdv
#print axioms LayerDiv.dvk_layer

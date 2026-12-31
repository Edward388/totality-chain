/-
  T330 piece 3226. found/Pnp3226 -- H67 route (i), MagU piece MU3c-28b-6r16a: how much one round can grow the stored
  value. The round output with the point map ptL of the identity is the current value or (cntL a, y' :: y.2) for a
  candidate y' with answer list a, |a| = |xs| (den_roundT, amin_mem, mapC_inv, ptL_cons, as in out_bd, Pnp3210). Its code
  is therefore at most the old code plus 12|xs| + 36Y + 12 when every candidate has length at most Y (out_grow).
    * vcCT_len, grow_ar, out_grow.
  CIC dependence: none.
-/
import found.Pnp3210
import found.Pnp3221
namespace Found.Pnp3226
set_option autoImplicit false
open Found.Pnp4 (enc)
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Pnp2636 (amin amin_mem)
open Found.Pnp3028 (CT)
open Found.Pnp3030 (mapC)
open Found.Pnp3033 (den_roundT)
open Found.Pnp3049 (cons_len)
open Found.Pnp3073 (mapC_inv)
open Found.Pnp3082 (mem_map_inv)
open Found.Pnp3102 (usOf2)
open Found.Pnp3105 (outR2)
open Found.Pnp3108 (ptL)
open Found.Pnp3192 (TP)

theorem vcCT_len (c : Nat) (l : List (List Bool)) :
    (cV (vc (CT TP) ((c, l) : Ty.D (CT TP)))).length = (6 * c + 2) + (6 * c + 2) + 2 + (cV (vc TP l)).length := by
  show (cV (.cons (vcN c) (vc TP l))).length = _
  rw [cons_len, Found.Pnp2999.cvN_len]

theorem tl_le (y : Ty.D (CT TP)) : (cV (vc TP y.2)).length <= (cV (vc (CT TP) y)).length := by
  show _ <= (cV (.cons (vcN y.1) (vc TP y.2))).length
  rw [cons_len]; exact Nat.le_add_left _ _

theorem grow_ar (c X B Y D E : Nat) (hc : c <= X) (hB : B <= 18 * Y + 2) (hD : D <= E) :
    (6 * c + 2) + (6 * c + 2) + 2 + (B + B + 2 + D) <= E + (12 * X + 36 * Y + 12) := by
  have e : E + (12 * X + 36 * Y + 12) = (6 * X + 2) + (6 * X + 2) + 2 + ((18 * Y + 2) + (18 * Y + 2) + 2 + E) := by
    lib_nat
  rw [e]
  have h6 : 6 * c + 2 <= 6 * X + 2 := Nat.add_le_add_right (Nat.mul_le_mul_left 6 hc) 2
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add h6 h6) 2)
    (Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add hB hB) 2) hD)

/-- **one round grows the stored value's code by at most 12|xs| + 36Y + 12.** -/
theorem out_grow (qf : List Bool -> List Bool) (xs ys : List (List Bool)) (cR : List Bool) (Y : Nat)
    (hY : forall y', List.Mem y' ys -> y'.length <= Y) (y : Ty.D (CT TP)) :
    (cV (vc (CT TP) (outR2 qf (ptL (P := .list .bool) (fun z => z)) xs ys cR y))).length <=
      (cV (vc (CT TP) y)).length + (12 * xs.length + 36 * Y + 12) := by
  have e : outR2 qf (ptL (P := .list .bool) (fun z => z)) xs ys cR y =
      amin (fun p : Nat × Ty.D TP => p.1) y
        (mapC (usOf2 qf (ptL (P := .list .bool) (fun z => z)) (enc (cV (vc (CT TP) y)) cR) xs ys)) :=
    den_roundT _ _ _
  rw [e]
  generalize hu : usOf2 qf (ptL (P := .list .bool) (fun z => z)) (enc (cV (vc (CT TP) y)) cR) xs ys = u
  cases hm : mapC u with
  | nil => exact Nat.le_add_right _ _
  | cons c cs =>
    have hmem := amin_mem (fun p : Nat × Ty.D TP => p.1) y (c :: cs) (fun h => nomatch h)
    generalize amin (fun p : Nat × Ty.D TP => p.1) y (c :: cs) = o at hmem ⊢
    rw [← hm] at hmem
    have ⟨a, q, hq, eo⟩ := mapC_inv o u hmem
    subst eo
    rw [← hu] at hq
    have ⟨y', hy', ey⟩ := mem_map_inv _ (a, q) ys hq
    have eq : q = (y' :: y.2 : List (List Bool)) :=
      (congrArg Prod.snd ey).symm.trans (Found.Pnp3210.ptL_cons y cR y')
    have ea : a.length = xs.length :=
      (congrArg (fun p : List Bool × Ty.D TP => p.1.length) ey).symm.trans (Found.Pnp3082.ansOf_len _ _ xs y')
    rw [eq]
    have hl : (cV (vc TP (y' :: y.2 : List (List Bool)))).length =
        (cV (vc (.list .bool) y')).length + (cV (vc (.list .bool) y')).length + 2 + (cV (vc TP y.2)).length :=
      cons_len _ _
    refine Nat.le_trans (Nat.le_of_eq (vcCT_len _ _)) ?_
    rw [hl]
    exact grow_ar _ _ _ _ _ _ (ea ▸ Found.Pnp3039.cntL_le a)
      (Nat.le_trans (Found.Pnp3221.bl_le y') (Nat.add_le_add_right (Nat.mul_le_mul_left 18 (hY y' hy')) 2)) (tl_le y)

end Found.Pnp3226

#print axioms Found.Pnp3226.vcCT_len
#print axioms Found.Pnp3226.tl_le
#print axioms Found.Pnp3226.grow_ar
#print axioms Found.Pnp3226.out_grow

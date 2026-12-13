/-
  T330 piece 1074. found/Pnp1074 -- the value of the second-level check (route (a)-3: on
  t = enc (enc x Y) q the check WK of Pnp1071 reads x, Y, q back; with y1 = fET Y, d = sET Y and
  w = enc x y1 it is "|y1| <= pe b1 |x|, and if |q| = pe b2 |w| + 1 then Vu holds at the end of
  the walk gr (cD d) (S3 + 1) from enc w q").

  s1_eq: the walk length S1 is S3 + 1. wk_val: the value of WK.
    * s1_eq, wk_val.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1071

namespace Found.Pnp1074

open Found.Pnp3 (PE pe)
open Found.Pnp23 (tr)
open Found.Pnp4 (enc)
open Found.Pnp261 (fET fET_enc)
open Found.Pnp965 (sET sET_enc)
open Found.Pnp1035 (gr)
open Found.Pnp1049 (cD)
open Found.Pnp1065 (S3)
open Found.Pnp1068 (Vu)
open Found.Pnp1071 (WK S1 wIn wF xF YF qF y1F dF walkP_gen)

theorem s1_eq (b2 b3 : PE) (w : List Bool) :
    pe b3 (enc w (tr (pe b2 w.length))).length + 1 = S3 b2 b3 w + 1 := by
  rw [Found.Owf140.enc_len, Found.Owf147.tr_len]
  rfl

theorem wk_val (V3 : List Bool -> Bool) (b1 b2 b3 : PE) (x Y q : List Bool) :
    WK V3 b1 b2 b3 (enc (enc x Y) q) =
      (Nat.ble (fET Y).length (pe b1 x.length) &&
        (!(Nat.beq q.length (pe b2 (enc x (fET Y)).length + 1)) ||
          Vu V3 b2 b3 (gr (cD (sET Y)) (S3 b2 b3 (enc x (fET Y)) + 1) (enc (enc x (fET Y)) q)))) := by
  have hx : xF (enc (enc x Y) q) = x := by
    show fET (fET (enc (enc x Y) q)) = x
    rw [fET_enc, fET_enc]
  have hY : YF (enc (enc x Y) q) = Y := by
    show sET (fET (enc (enc x Y) q)) = Y
    rw [fET_enc, sET_enc]
  have hq : qF (enc (enc x Y) q) = q := sET_enc _ _
  have hw : wF (enc (enc x Y) q) = enc x (fET Y) := by
    show enc (xF (enc (enc x Y) q)) (fET (YF (enc (enc x Y) q))) = _
    rw [hx, hY]
  have hd : dF (enc (enc x Y) q) = sET Y := by
    show sET (YF (enc (enc x Y) q)) = _
    rw [hY]
  have hS : S1 b2 b3 (enc (enc x Y) q) = S3 b2 b3 (enc x (fET Y)) + 1 := by
    show pe b3 (enc (wF (enc (enc x Y) q)) (tr (pe b2 (wF (enc (enc x Y) q)).length))).length + 1 = _
    rw [hw, s1_eq]
  have hin : wIn b2 b3 (enc (enc x Y) q) =
      enc (sET Y) (enc (tr (S3 b2 b3 (enc x (fET Y)) + 1)) (enc (enc x (fET Y)) q)) := by
    show enc (dF (enc (enc x Y) q)) (enc (tr (S1 b2 b3 (enc (enc x Y) q))) (enc (wF (enc (enc x Y) q))
      (qF (enc (enc x Y) q)))) = _
    rw [hd, hS, hw, hq]
  show (Nat.ble (y1F (enc (enc x Y) q)).length (pe b1 (xF (enc (enc x Y) q)).length) &&
    (!(Nat.beq (qF (enc (enc x Y) q)).length (pe b2 (wF (enc (enc x Y) q)).length + 1)) ||
      Vu V3 b2 b3 (Found.Pnp1057.walkP (wIn b2 b3 (enc (enc x Y) q))))) = _
  rw [hin, walkP_gen, hx, hq, hw]
  show (Nat.ble (fET (YF (enc (enc x Y) q))).length _ && _) = _
  rw [hY]

end Found.Pnp1074

#print axioms Found.Pnp1074.s1_eq
#print axioms Found.Pnp1074.wk_val

/-
  T330 piece 1071. found/Pnp1071 -- the second-level check of the Karp--Lipton collapse (route
  (a)-3: the collapsed language guesses y1 and a circuit description d, and for every q2 runs the
  greedy walk of Pnp1057 with the circuit d from the prefix enc w q2 (w = enc x y1) and applies the
  one-string check Vu of Pnp1068 to the end of the walk; the walk with any string d in place of a
  circuit is still a walk, gr (cD d) R v, and this check is in P_RM).

  walkP_gen: walkP (enc d (enc (tr R) v)) = gr (cD d) R v for every d. xF .. WK: the pieces read from
  t = enc (enc x Y) q2 and the check. cf_* , bf_wk, inP_wk: WK is in P_RM.
    * walkP_gen, xF, YF, qF, y1F, dF, wF, S1, wIn, WK, cf_xF, cf_YF, cf_y1F, cf_dF, cf_wF, cf_S1,
      cf_wIn, bf_wk, inP_wk.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1068

namespace Found.Pnp1071

open Found.Pnp3 (PE pe)
open Found.Pnp20 (Ins)
open Found.Pnp23 (tr)
open Found.Pnp4 (enc)
open Found.Owf215 (iterL)
open Found.Owf219 (CompF cf_comp cf_ext)
open Found.Owf4 (DecRM InPrm)
open Found.Pnp261 (fET fET_enc cf_fET)
open Found.Pnp965 (sET sET_enc cf_sET)
open Found.Pnp1010 (BF bf_and bf_ble bf_beq bf_not bf_or)
open Found.Pnp1035 (gr)
open Found.Pnp1049 (SS stG iter_stG cD)
open Found.Pnp1057 (x0P walkP cf_walkP cf_len)
open Found.Pnp1068 (Vu bf_vu)
open Found.Pnp267 (T)

theorem walkP_gen (d : List Bool) (R : Nat) (v : List Bool) :
    walkP (enc d (enc (tr R) v)) = gr (cD d) R v := by
  have e1 : sET (enc d (enc (tr R) v)) = enc (tr R) v := sET_enc _ _
  have e0 : x0P (enc d (enc (tr R) v)) = SS d R v := by
    show SS (fET (enc d (enc (tr R) v))) (fET (sET (enc d (enc (tr R) v)))).length
      (sET (sET (enc d (enc (tr R) v)))) = _
    rw [fET_enc, e1, fET_enc, sET_enc, Found.Owf147.tr_len]
  show sET (sET (iterL stG (fET (sET (enc d (enc (tr R) v)))).length (x0P (enc d (enc (tr R) v))))) = _
  rw [e0, e1, fET_enc, Found.Owf147.tr_len, iter_stG]
  show sET (sET (enc _ (enc (tr 0) _))) = _
  rw [sET_enc, sET_enc]

def xF (t : List Bool) : List Bool := fET (fET t)
def YF (t : List Bool) : List Bool := sET (fET t)
def qF (t : List Bool) : List Bool := sET t
def y1F (t : List Bool) : List Bool := fET (YF t)
def dF (t : List Bool) : List Bool := sET (YF t)
def wF (t : List Bool) : List Bool := enc (xF t) (y1F t)
def S1 (b2 b3 : PE) (t : List Bool) : Nat := pe b3 (enc (wF t) (tr (pe b2 (wF t).length))).length + 1
def wIn (b2 b3 : PE) (t : List Bool) : List Bool := enc (dF t) (enc (tr (S1 b2 b3 t)) (enc (wF t) (qF t)))

def WK (V3 : List Bool -> Bool) (b1 b2 b3 : PE) (t : List Bool) : Bool :=
  Nat.ble (y1F t).length (pe b1 (xF t).length) &&
    (!(Nat.beq (qF t).length (pe b2 (wF t).length + 1)) || Vu V3 b2 b3 (walkP (wIn b2 b3 t)))

theorem cf_xF : CompF T xF := Found.Pnp1013.cf_fs fET fET cf_fET cf_fET
theorem cf_YF : CompF T YF := Found.Pnp1013.cf_fs fET sET cf_fET cf_sET
theorem cf_y1F : CompF T y1F := cf_comp T T YF fET cf_YF cf_fET (fun _ _ => True.intro)
theorem cf_dF : CompF T dF := cf_comp T T YF sET cf_YF cf_sET (fun _ _ => True.intro)
theorem cf_wF : CompF T wF := Found.Owf274.cf_cons2 T _ _ cf_xF cf_y1F

theorem cf_S1 (b2 b3 : PE) : CompF T (fun t => tr (S1 b2 b3 t)) :=
  Found.Pnp267.cf_add T (fun t => pe b3 (enc (wF t) (tr (pe b2 (wF t).length))).length) (fun _ => 1)
    (Found.Pnp267.cf_lenpe b3 _ (Found.Owf274.cf_cons2 T _ _ cf_wF (Found.Pnp267.cf_lenpe b2 wF cf_wF)))
    (Found.Owf274.cf_one T)

theorem cf_wIn (b2 b3 : PE) : CompF T (wIn b2 b3) :=
  Found.Owf274.cf_cons2 T _ _ cf_dF
    (Found.Owf274.cf_cons2 T _ _ (cf_S1 b2 b3) (Found.Owf274.cf_cons2 T _ _ cf_wF cf_sET))

theorem bf_wk (V3 : List Bool -> Bool) (D3 : List Ins) (e3 : PE) (hD : DecRM D3 e3 V3) (b1 b2 b3 : PE) :
    BF T (WK V3 b1 b2 b3) :=
  bf_and T (fun t => Nat.ble (y1F t).length (pe b1 (xF t).length))
    (fun t => !(Nat.beq (qF t).length (pe b2 (wF t).length + 1)) || Vu V3 b2 b3 (walkP (wIn b2 b3 t)))
    (bf_ble T (fun t => (y1F t).length) (fun t => pe b1 (xF t).length) (cf_len _ cf_y1F)
      (Found.Pnp267.cf_lenpe b1 xF cf_xF))
    (bf_or T _ _
      (bf_not T _ (bf_beq T (fun t => (qF t).length) (fun t => pe b2 (wF t).length + 1) (cf_len _ cf_sET)
        (Found.Pnp267.cf_add T (fun t => pe b2 (wF t).length) (fun _ => 1) (Found.Pnp267.cf_lenpe b2 wF cf_wF)
          (Found.Owf274.cf_one T))))
      (cf_comp T T (fun t => walkP (wIn b2 b3 t)) (fun u => [Vu V3 b2 b3 u])
        (cf_comp T T (wIn b2 b3) walkP (cf_wIn b2 b3) cf_walkP (fun _ _ => True.intro))
        (bf_vu V3 D3 e3 hD b2 b3) (fun _ _ => True.intro)))

theorem inP_wk (V3 : List Bool -> Bool) (hV : InPrm V3) (b1 b2 b3 : PE) : InPrm (WK V3 b1 b2 b3) :=
  match hV with
  | ⟨D3, e3, hD⟩ => Found.Pnp1062.inP_bf _ (bf_wk V3 D3 e3 hD b1 b2 b3)

end Found.Pnp1071

#print axioms Found.Pnp1071.walkP_gen
#print axioms Found.Pnp1071.cf_xF
#print axioms Found.Pnp1071.cf_YF
#print axioms Found.Pnp1071.cf_y1F
#print axioms Found.Pnp1071.cf_dF
#print axioms Found.Pnp1071.cf_wF
#print axioms Found.Pnp1071.cf_S1
#print axioms Found.Pnp1071.cf_wIn
#print axioms Found.Pnp1071.bf_wk
#print axioms Found.Pnp1071.inP_wk

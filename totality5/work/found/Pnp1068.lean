/-
  T330 piece 1068. found/Pnp1068 -- the inner check read from one string (route (a)-3, toward the
  Karp--Lipton collapse: the swap of Pnp1053 runs on one string u = v ++ z with a prefix v of fixed
  length; here v = enc w q2 with |q2| = pe b2 |w| + 1, so w = fET u, and q2, z are the first
  pe b2 |w| + 1 bits of sET u and the rest; Vu reads them and applies the inner check Vin of
  Pnp1065; it is a Boolean computed function and so in P_RM when V3 is).

  n2, q2f, zf, Vu: the reading and the check. tk_dp_app: take and drop of q2 ++ z at |q2|.
  vu_val: Vu (enc w q2 ++ z) = Vin V3 b3 w q2 z. cf_pU0 .. bf_vu, inP_vu: Vu is in P_RM.
    * n2, q2f, zf, Vu, tk_dp_app, vu_val, cf_pU0, cf_pUf, cf_n2, cf_q2, cf_z, cf_ew, bf_vu, inP_vu.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1065
import found.Pnp1062
import found.Pnp1057

namespace Found.Pnp1068

open Found.Pnp3 (PE pe)
open Found.Pnp20 (Ins)
open Found.Pnp23 (tr)
open Found.Pnp4 (enc)
open Found.Owf37 (tk dp tk_dp len_tk app_cancel)
open Found.Owf219 (CompF cf_comp cf_ext cf_id)
open Found.Owf4 (DecRM InPrm)
open Found.Pnp261 (fET fET_enc cf_fET)
open Found.Pnp965 (sET sET_enc cf_sET)
open Found.Pnp1010 (BF bf_and bf_ble bf_not)
open Found.Pnp1047 (pU rU)
open Found.Pnp1065 (Vin)
open Found.Pnp267 (T)

def n2 (b2 : PE) (u : List Bool) : Nat := pe b2 (fET u).length + 1
def q2f (b2 : PE) (u : List Bool) : List Bool := tk (n2 b2 u) (sET u)
def zf (b2 : PE) (u : List Bool) : List Bool := dp (n2 b2 u) (sET u)

def Vu (V3 : List Bool -> Bool) (b2 b3 : PE) (u : List Bool) : Bool := Vin V3 b3 (fET u) (q2f b2 u) (zf b2 u)

theorem tk_dp_app (q z : List Bool) : tk q.length (q ++ z) = q /\ dp q.length (q ++ z) = z := by
  have hl : (q ++ z).length = q.length + z.length := Found.Owf37.len_app q z
  exact app_cancel _ _ _ _ (len_tk q.length z.length (q ++ z) hl) (tk_dp q.length (q ++ z))

theorem vu_val (V3 : List Bool -> Bool) (b2 b3 : PE) (w q2 z : List Bool) (hq : q2.length = pe b2 w.length + 1) :
    Vu V3 b2 b3 (enc w q2 ++ z) = Vin V3 b3 w q2 z := by
  have e : enc w q2 ++ z = enc w (q2 ++ z) := Found.Owf140.app_assoc' _ _ _
  have hf : fET (enc w q2 ++ z) = w := by rw [e, fET_enc]
  have hs : sET (enc w q2 ++ z) = q2 ++ z := by rw [e, sET_enc]
  have hn : n2 b2 (enc w q2 ++ z) = q2.length := by
    show pe b2 (fET (enc w q2 ++ z)).length + 1 = _
    rw [hf, hq]
  show Vin V3 b3 (fET (enc w q2 ++ z)) (tk (n2 b2 (enc w q2 ++ z)) (sET (enc w q2 ++ z)))
    (dp (n2 b2 (enc w q2 ++ z)) (sET (enc w q2 ++ z))) = _
  rw [hf, hs, hn, (tk_dp_app q2 z).1, (tk_dp_app q2 z).2]

theorem cf_pU0 : CompF T pU :=
  Found.Owf275.cf_dp2 T (fun q => tr (rU q + 1)) (fun q => q)
    (Found.Pnp267.cf_add T (fun q => rU q) (fun _ => 1)
      (cf_comp T (fun _ => True) (fun q => Found.Pnp272.cmpl q) (fun y => tr (Found.Owf308.lead y))
        (Found.Pnp272.cf_cmpl T (fun q => q) (cf_id T)) (Found.Owf308.cf_lead _) (fun _ _ => True.intro))
      (Found.Owf274.cf_one T))
    (cf_id T) (fun q => rU q + 1) (fun _ _ => rfl)

theorem cf_pUf (f : List Bool -> List Bool) (c : CompF T f) : CompF T (fun u => pU (f u)) :=
  cf_comp T T f pU c cf_pU0 (fun _ _ => True.intro)

theorem cf_n2 (b2 : PE) : CompF T (fun u => tr (n2 b2 u)) :=
  Found.Pnp267.cf_add T (fun u => pe b2 (fET u).length) (fun _ => 1) (Found.Pnp267.cf_lenpe b2 fET cf_fET)
    (Found.Owf274.cf_one T)

theorem cf_q2 (b2 : PE) : CompF T (q2f b2) :=
  Found.Owf275.cf_tk2 T (fun u => tr (n2 b2 u)) sET (cf_n2 b2) cf_sET (n2 b2) (fun _ _ => rfl)

theorem cf_z (b2 : PE) : CompF T (zf b2) :=
  Found.Owf275.cf_dp2 T (fun u => tr (n2 b2 u)) sET (cf_n2 b2) cf_sET (n2 b2) (fun _ _ => rfl)

theorem cf_ew (b2 : PE) : CompF T (fun u => enc (fET u) (pU (q2f b2 u))) :=
  Found.Owf274.cf_cons2 T _ _ cf_fET (cf_pUf _ (cf_q2 b2))

theorem bf_vu (V3 : List Bool -> Bool) (D3 : List Ins) (e3 : PE) (hD : DecRM D3 e3 V3) (b2 b3 : PE) :
    BF T (Vu V3 b2 b3) :=
  bf_and T (fun u => Nat.ble (pU (zf b2 u)).length (pe b3 (enc (fET u) (pU (q2f b2 u))).length))
    (fun u => !(V3 (enc (enc (fET u) (pU (q2f b2 u))) (pU (zf b2 u)))))
    (bf_ble T (fun u => (pU (zf b2 u)).length) (fun u => pe b3 (enc (fET u) (pU (q2f b2 u))).length)
      (Found.Pnp1057.cf_len _ (cf_pUf _ (cf_z b2))) (Found.Pnp267.cf_lenpe b3 _ (cf_ew b2)))
    (bf_not T _ (Found.Pnp1062.bf_dec V3 D3 e3 hD (fun u => enc (enc (fET u) (pU (q2f b2 u))) (pU (zf b2 u)))
      (Found.Owf274.cf_cons2 T _ _ (cf_ew b2) (cf_pUf _ (cf_z b2)))))

theorem inP_vu (V3 : List Bool -> Bool) (hV : InPrm V3) (b2 b3 : PE) : InPrm (Vu V3 b2 b3) :=
  match hV with
  | ⟨D3, e3, hD⟩ => Found.Pnp1062.inP_bf _ (bf_vu V3 D3 e3 hD b2 b3)

end Found.Pnp1068

#print axioms Found.Pnp1068.tk_dp_app
#print axioms Found.Pnp1068.vu_val
#print axioms Found.Pnp1068.cf_pU0
#print axioms Found.Pnp1068.cf_pUf
#print axioms Found.Pnp1068.cf_n2
#print axioms Found.Pnp1068.cf_q2
#print axioms Found.Pnp1068.cf_z
#print axioms Found.Pnp1068.cf_ew
#print axioms Found.Pnp1068.bf_vu
#print axioms Found.Pnp1068.inP_vu

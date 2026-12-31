/-
  T330 piece 2112. found/Pnp2112 -- the tests read only string k (route (a)-2, concrete checker H10 step
  (v), part (E6)): every read of y in the content tests goes through rdL xs k, so two input lists whose
  string k agrees bit for bit give the same test results (chk_congr), and the J list length field too
  (fN_c). The concrete front branch runs on the checker's input list, whose string k is the universal
  string z; this lemma moves its test results to the y copy when z is the y string.

  rb_c, rdL_c, allR_congr, lckB_congr, anyB_congr, upB_congr, prC_congr, prP_congr, cof_c, jAny_c,
  hdr_c, lckZ_c, fN_c, chk_congr.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2111

namespace Found.Pnp2112

set_option autoImplicit false

open Found.Pnp774 (binV strAt)
open Found.Pnp2108 (ZT chkT)

section
variable (xs xs' : List (List Bool)) (k : Nat) (hS : forall p, strAt xs k p = strAt xs' k p)
include hS

theorem rb_c (pos : Nat) : Found.Pnp1289.rb xs k pos = Found.Pnp1289.rb xs' k pos := by
  show (match strAt xs k pos with | none => false | some false => false | some true => true) =
    (match strAt xs' k pos with | none => false | some false => false | some true => true)
  rw [hS pos]

theorem rdL_c : forall (w pos : Nat) (acc : List Bool), Found.Pnp1289.rdL xs k pos w acc = Found.Pnp1289.rdL xs' k pos w acc
  | 0, _, _ => rfl
  | w + 1, pos, acc => by
    show Found.Pnp1289.rdL xs k (pos + 1) w (Found.Pnp1289.rb xs k pos :: acc) =
      Found.Pnp1289.rdL xs' k (pos + 1) w (Found.Pnp1289.rb xs' k pos :: acc)
    rw [rb_c xs xs' k hS pos]
    exact rdL_c w (pos + 1) _

theorem cof_c (W Wc : Nat) (ps : Nat -> List Bool) (j r e : Nat) :
    Found.Pnp1471.Cof xs k W Wc ps j r e = Found.Pnp1471.Cof xs' k W Wc ps j r e := by
  show Found.Pnp1466.decC (Found.Pnp1289.rdL xs k _ Wc []) = Found.Pnp1466.decC (Found.Pnp1289.rdL xs' k _ Wc [])
  rw [rdL_c xs xs' k hS]

theorem jAny_c (P W : Nat) : forall (n u : Nat), Found.Pnp1466.jAny xs k P W n u = Found.Pnp1466.jAny xs' k P W n u
  | 0, _ => rfl
  | n + 1, u => by
    show (Found.Pnp1466.jAny xs k P W n u || Nat.beq (binV (Found.Pnp1289.rdL xs k (P + n * W) W [])) u) =
      (Found.Pnp1466.jAny xs' k P W n u || Nat.beq (binV (Found.Pnp1289.rdL xs' k (P + n * W) W [])) u)
    rw [jAny_c P W n u, rdL_c xs xs' k hS]

theorem fN_c (P W j : Nat) : Found.Pnp1430.fN xs k P W j = Found.Pnp1430.fN xs' k P W j :=
  rdL_c xs xs' k hS W _ []

end

theorem allR_congr (f g : Nat -> Bool) (h : forall r, f r = g r) : forall K, Found.Pnp2104.allR K f = Found.Pnp2104.allR K g
  | 0 => rfl
  | K + 1 => by
    show (Found.Pnp2104.allR K f && f K) = (Found.Pnp2104.allR K g && g K)
    rw [allR_congr f g h K, h K]

theorem lckB_congr (p p' : Nat -> Bool) (h : forall m, p m = p' m) (n : Nat) (fl : Bool) (u w' : Nat) :
    Found.Pnp2098.LCkB p n fl u w' = Found.Pnp2098.LCkB p' n fl u w' := by
  cases fl with
  | true =>
    show (Found.Pnp2098.ltB u n && (p u && (!(Found.Pnp2098.ltB u w' && Found.Pnp2098.ltB w' n) || !(p w')))) =
      (Found.Pnp2098.ltB u n && (p' u && (!(Found.Pnp2098.ltB u w' && Found.Pnp2098.ltB w' n) || !(p' w'))))
    rw [h u, h w']
  | false =>
    show (!(Found.Pnp2098.ltB w' n) || !(p w')) = (!(Found.Pnp2098.ltB w' n) || !(p' w'))
    rw [h w']

theorem anyB_congr (p p' : Nat -> Bool) (h : forall v, p v = p' v) : forall l : List Nat,
    Found.Pnp2107.anyB p l = Found.Pnp2107.anyB p' l
  | [] => rfl
  | v :: l => by
    show (p v || Found.Pnp2107.anyB p l) = (p' v || Found.Pnp2107.anyB p' l)
    rw [h v, anyB_congr p p' h l]

theorem upB_congr (pr pr' : Nat -> List Nat) (J J' : Nat -> Bool) (hp : forall v, pr v = pr' v) (hJ : forall v, J v = J' v)
    (j : Nat) : forall l : List Nat, Found.Pnp2107.upB pr J j l = Found.Pnp2107.upB pr' J' j l
  | [] => rfl
  | x :: l => by
    show (Found.Pnp2107.upB pr J j l && (Nat.beq x j || (!(J x) && Found.Pnp2107.anyB (fun v => !(J v) && Found.Pnp2107.memB x (pr v)) l))) =
      (Found.Pnp2107.upB pr' J' j l && (Nat.beq x j || (!(J' x) && Found.Pnp2107.anyB (fun v => !(J' v) && Found.Pnp2107.memB x (pr' v)) l)))
    rw [upB_congr pr pr' J J' hp hJ j l, hJ x,
      anyB_congr (fun v => !(J v) && Found.Pnp2107.memB x (pr v)) (fun v => !(J' v) && Found.Pnp2107.memB x (pr' v))
        (fun v => by rw [hJ v, hp v]) l]

theorem prC_congr (C C' : Nat -> Nat -> Prod Bool Nat) (h : forall r e, C r e = C' r e) (j : Nat) :
    forall K, Found.Pnp1287.prC C j K = Found.Pnp1287.prC C' j K
  | 0 => rfl
  | K + 1 => by
    show Found.Pnp1287.prC C j K ++ [Found.Pnp741.dflt (Found.Pnp1286.clm (C K 0).1 (C K 0).2) j,
        Found.Pnp741.dflt (Found.Pnp1286.clm (C K 1).1 (C K 1).2) j] =
      Found.Pnp1287.prC C' j K ++ [Found.Pnp741.dflt (Found.Pnp1286.clm (C' K 0).1 (C' K 0).2) j,
        Found.Pnp741.dflt (Found.Pnp1286.clm (C' K 1).1 (C' K 1).2) j]
    rw [prC_congr C C' h j K, h K 0, h K 1]

theorem prP_congr (K : Nat) (C C' : Nat -> Nat -> Nat -> Prod Bool Nat) (h : forall j r e, C j r e = C' j r e) :
    forall j, Found.Pnp1287.prP K C j = Found.Pnp1287.prP K C' j
  | 0 => rfl
  | j + 1 => by
    show j :: Found.Pnp1287.prC (C (j + 1)) j K = j :: Found.Pnp1287.prC (C' (j + 1)) j K
    rw [prC_congr (C (j + 1)) (C' (j + 1)) (h (j + 1)) j K]

section
variable (xs xs' : List (List Bool)) (k : Nat) (hS : forall p, strAt xs k p = strAt xs' k p)
include hS

theorem zrow_c (psK : Nat -> List Bool) (s W v r : Nat) :
    Found.Pnp2104.zrow xs k psK s W v r = Found.Pnp2104.zrow xs' k psK s W v r := by
  show (Found.Pnp1354.allF (Found.Pnp1289.rdL xs k _ s []) && (Found.Pnp1354.allF (Found.Pnp1289.rdL xs k _ W []) &&
    Found.Pnp1354.allF (Found.Pnp1289.rdL xs k _ W []))) = (Found.Pnp1354.allF (Found.Pnp1289.rdL xs' k _ s []) &&
    (Found.Pnp1354.allF (Found.Pnp1289.rdL xs' k _ W []) && Found.Pnp1354.allF (Found.Pnp1289.rdL xs' k _ W [])))
  rw [rdL_c xs xs' k hS s, rdL_c xs xs' k hS W, rdL_c xs xs' k hS W]

theorem hdr_c (psK Ps : Nat -> List Bool) (ps : List Bool) (s W K : Nat) :
    Found.Pnp2104.hdrB xs k psK Ps ps s W K = Found.Pnp2104.hdrB xs' k psK Ps ps s W K := by
  show (Found.Pnp2104.allR K (fun r => Found.Pnp2104.zrow xs k psK s W 0 r && (Found.Pnp2104.zrow xs k psK s W 1 r &&
      (Found.Pnp1354.allF (Found.Pnp1350.ownO xs k W (Ps r) (Found.Pnp1385.bitsW W 0)) &&
        Found.Pnp1354.allF (Found.Pnp1289.rdL xs k (binV (Found.Pnp1294.rA (Ps r) [])) W [])))) &&
      (Found.Pnp1354.allF (Found.Pnp1289.rdL xs k (binV (Found.Pnp1294.rA ps (Found.Pnp1385.bitsW W 0))) W []) &&
        Found.Pnp1354.allF (Found.Pnp1289.rdL xs k (binV (Found.Pnp1294.rA ps [])) W []))) =
    (Found.Pnp2104.allR K (fun r => Found.Pnp2104.zrow xs' k psK s W 0 r && (Found.Pnp2104.zrow xs' k psK s W 1 r &&
      (Found.Pnp1354.allF (Found.Pnp1350.ownO xs' k W (Ps r) (Found.Pnp1385.bitsW W 0)) &&
        Found.Pnp1354.allF (Found.Pnp1289.rdL xs' k (binV (Found.Pnp1294.rA (Ps r) [])) W [])))) &&
      (Found.Pnp1354.allF (Found.Pnp1289.rdL xs' k (binV (Found.Pnp1294.rA ps (Found.Pnp1385.bitsW W 0))) W []) &&
        Found.Pnp1354.allF (Found.Pnp1289.rdL xs' k (binV (Found.Pnp1294.rA ps [])) W [])))
  rw [rdL_c xs xs' k hS W, rdL_c xs xs' k hS W]
  rw [allR_congr (fun r => Found.Pnp2104.zrow xs k psK s W 0 r && (Found.Pnp2104.zrow xs k psK s W 1 r &&
      (Found.Pnp1354.allF (Found.Pnp1350.ownO xs k W (Ps r) (Found.Pnp1385.bitsW W 0)) &&
        Found.Pnp1354.allF (Found.Pnp1289.rdL xs k (binV (Found.Pnp1294.rA (Ps r) [])) W [])))) (fun r => Found.Pnp2104.zrow xs' k psK s W 0 r && (Found.Pnp2104.zrow xs' k psK s W 1 r &&
      (Found.Pnp1354.allF (Found.Pnp1350.ownO xs' k W (Ps r) (Found.Pnp1385.bitsW W 0)) &&
        Found.Pnp1354.allF (Found.Pnp1289.rdL xs' k (binV (Found.Pnp1294.rA (Ps r) [])) W [])))) (fun r => by
    show (Found.Pnp2104.zrow xs k psK s W 0 r && (Found.Pnp2104.zrow xs k psK s W 1 r &&
      (Found.Pnp1354.allF (Found.Pnp1289.rdL xs k (binV (Found.Pnp1294.rA (Ps r) (Found.Pnp1385.bitsW W 0))) W []) &&
        Found.Pnp1354.allF (Found.Pnp1289.rdL xs k (binV (Found.Pnp1294.rA (Ps r) [])) W [])))) =
      (Found.Pnp2104.zrow xs' k psK s W 0 r && (Found.Pnp2104.zrow xs' k psK s W 1 r &&
      (Found.Pnp1354.allF (Found.Pnp1289.rdL xs' k (binV (Found.Pnp1294.rA (Ps r) (Found.Pnp1385.bitsW W 0))) W []) &&
        Found.Pnp1354.allF (Found.Pnp1289.rdL xs' k (binV (Found.Pnp1294.rA (Ps r) [])) W []))))
    rw [zrow_c xs xs' k hS, zrow_c xs xs' k hS, rdL_c xs xs' k hS W, rdL_c xs xs' k hS W]) K]

theorem lckZ_c (psK Wps : Nat -> List Bool) (s W r e j w' : Nat) :
    Found.Pnp2101.lckZ xs k psK Wps s W r e j w' = Found.Pnp2101.lckZ xs' k psK Wps s W r e j w' := by
  show Found.Pnp2098.LCkB (fun m => Nat.ble (Found.Pnp2100.hiR xs k psK s W r m) (Found.Pnp2100.hiR xs k psK s W r (j + 1) + e))
      (j + 1) (Found.Pnp1471.Cof xs k W W Wps (j + 1) r e).1 (Found.Pnp1471.Cof xs k W W Wps (j + 1) r e).2 w' =
    Found.Pnp2098.LCkB (fun m => Nat.ble (Found.Pnp2100.hiR xs' k psK s W r m) (Found.Pnp2100.hiR xs' k psK s W r (j + 1) + e))
      (j + 1) (Found.Pnp1471.Cof xs' k W W Wps (j + 1) r e).1 (Found.Pnp1471.Cof xs' k W W Wps (j + 1) r e).2 w'
  rw [cof_c xs xs' k hS]
  exact lckB_congr _ _ (fun m => by
    show Nat.ble (binV (Found.Pnp1289.rdL xs k _ W [])) (binV (Found.Pnp1289.rdL xs k _ W []) + e) =
      Nat.ble (binV (Found.Pnp1289.rdL xs' k _ W [])) (binV (Found.Pnp1289.rdL xs' k _ W []) + e)
    rw [rdL_c xs xs' k hS W, rdL_c xs xs' k hS W]) _ _ _ _

theorem chk_congr (psK Ps Wps : Nat -> List Bool) (ps pj : List Bool) (s W K N nJ : Nat) :
    forall t : ZT, chkT xs k psK Ps Wps ps pj s W K N nJ t = chkT xs' k psK Ps Wps ps pj s W K N nJ t
  | ZT.hdr => by
    show (Found.Pnp2104.hdrB xs k psK Ps ps s W K && (Found.Pnp2098.ltB 0 nJ &&
      Found.Pnp1354.allF (Found.Pnp1289.rdL xs k _ W []))) = (Found.Pnp2104.hdrB xs' k psK Ps ps s W K &&
      (Found.Pnp2098.ltB 0 nJ && Found.Pnp1354.allF (Found.Pnp1289.rdL xs' k _ W [])))
    rw [hdr_c xs xs' k hS, rdL_c xs xs' k hS W]
  | ZT.lck j r e w' => by
    show (!(Found.Pnp2098.ltB r K && Found.Pnp2098.ltB e 2) || Found.Pnp2101.lckZ xs k psK Wps s W r e j w') =
      (!(Found.Pnp2098.ltB r K && Found.Pnp2098.ltB e 2) || Found.Pnp2101.lckZ xs' k psK Wps s W r e j w')
    rw [lckZ_c xs xs' k hS]
  | ZT.cone j l => by
    show (!(Found.Pnp2098.ltB j (N + 1) && Nat.beq l.length (N + 3)) ||
      !(Found.Pnp2107.upB (Found.Pnp1287.prP K (Found.Pnp1471.Cof xs k W W Wps)) (Found.Pnp1777.jOff (Found.Pnp1466.jAny xs k (binV pj) W nJ)) j l &&
        Found.Pnp2107.incB l)) =
      (!(Found.Pnp2098.ltB j (N + 1) && Nat.beq l.length (N + 3)) ||
      !(Found.Pnp2107.upB (Found.Pnp1287.prP K (Found.Pnp1471.Cof xs' k W W Wps)) (Found.Pnp1777.jOff (Found.Pnp1466.jAny xs' k (binV pj) W nJ)) j l &&
        Found.Pnp2107.incB l))
    rw [upB_congr (Found.Pnp1287.prP K (Found.Pnp1471.Cof xs k W W Wps)) (Found.Pnp1287.prP K (Found.Pnp1471.Cof xs' k W W Wps))
      (Found.Pnp1777.jOff (Found.Pnp1466.jAny xs k (binV pj) W nJ)) (Found.Pnp1777.jOff (Found.Pnp1466.jAny xs' k (binV pj) W nJ)) (prP_congr K _ _ (fun j' r e => cof_c xs xs' k hS W W Wps j' r e))
      (fun v => by
        cases v with
        | zero => rfl
        | succ u =>
          show Found.Pnp1466.jAny xs k (binV pj) W nJ (u + 1) = Found.Pnp1466.jAny xs' k (binV pj) W nJ (u + 1)
          exact jAny_c xs xs' k hS (binV pj) W nJ (u + 1)) j l]

end

end Found.Pnp2112

#print axioms Found.Pnp2112.rdL_c
#print axioms Found.Pnp2112.allR_congr
#print axioms Found.Pnp2112.upB_congr
#print axioms Found.Pnp2112.prP_congr
#print axioms Found.Pnp2112.hdr_c
#print axioms Found.Pnp2112.lckZ_c
#print axioms Found.Pnp2112.fN_c
#print axioms Found.Pnp2112.chk_congr
#print axioms Found.Pnp2112.rb_c
#print axioms Found.Pnp2112.cof_c
#print axioms Found.Pnp2112.jAny_c
#print axioms Found.Pnp2112.lckB_congr
#print axioms Found.Pnp2112.anyB_congr
#print axioms Found.Pnp2112.prC_congr
#print axioms Found.Pnp2112.zrow_c

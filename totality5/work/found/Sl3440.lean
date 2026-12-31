/-
  T330 generated piece Sl3440 (gen_seedless.py from found/Pnp3440, seedless count of Pnp3613/Pnp3614). found/Sl3440 -- H67 route (i), near-linear decider, step (c4g-14c-5): the update between two rounds.
  After a round the scan state is stT bc by y C it (enc bb []) with the best point by and its table bit bb. The update
  h2 reads it and builds the start state of the next round: the count |it| + 1, the empty best point, the first point
  zs |y| of the points of length |y|, the context of the pair list with (by, bb) appended (addP of Pnp3381), the same
  items, and the empty bit field (h2_val, h2_cSP). It is one program on all inputs (cf_h2). The start count |it| + 1 is
  above every count, since the item list of M items codes in at least M bits (it_len); any start count above M gives the
  same scan (start6), and zs k is the first point of allBits k (nth0_zs).
    * len_zs, valF_zs, nth0_zs, it_len, first6G, start6, h2, cf_h2, h2_val, h2_cSP.
  CIC dependence: none.
-/
import found.Sl3438
import found.Pnp3381
import found.Pnp625
import found.Pnp628
import found.Pnp3614
namespace Found.Sl3440
set_option autoImplicit false
open Found.Pnp4 (enc)
open Found.Pnp23 (tr tr_len)
open Found.Pnp614 (cList)
open Found.Owf219 (CompF)
open Found.Owf274 (cf_cons2)
open Found.Owf140 (enc_len)
open Found.Pnp8 (allBits)
open Found.Pnp2269 (nthL nth_val)
open Found.Pnp2260 (valF)
open Found.Pnp2646 (cntB cntB_le)
open Found.Pnp3112 (seedL)
open Found.Pnp3379 (cSP)
open Found.Pnp3614 (itemM)
open Found.Pnp3368 (scanP pickA)
open Found.Pnp3384 (nxR)
open Found.Sl3385 (fS cf_fS)
open Found.Sl3436 (stT fS_stT fS5)
open Found.Sl3437 (cand6 pick6_eq)
open Found.Pnp625 (zs zsF cf_zsF zsF_val)

theorem len_zs : forall k : Nat, (zs k).length = k
  | 0 => rfl
  | k + 1 => congrArg Nat.succ (len_zs k)

theorem valF_zs : forall k : Nat, valF (zs k) = 0
  | 0 => rfl
  | k + 1 => (Nat.zero_add (valF (zs k))).trans (valF_zs k)

/-- **zs k is the first point of allBits k.** -/
theorem nth0_zs (k : Nat) : nthL (allBits k) 0 = zs k := by
  have h := nth_val (zs k)
  rw [len_zs k, valF_zs k] at h
  exact h

/-- **the item list of M items codes in at least M bits.** -/
theorem it_len (xm : Nat -> List Bool) : forall M : Nat, M <= (cList (fun x => x) (seedL xm M)).length
  | 0 => Nat.le_refl 0
  | M + 1 => by
    show M + 1 <= (cList (fun x => x) (seedL xm M ++ [xm M])).length
    rw [Found.Pnp628.cList_app, Found.Pnp2467.len_app]
    show M + 1 <= (cList (fun x => x) (seedL xm M)).length + (enc (xm M) []).length
    rw [enc_len]
    exact Nat.add_le_add (it_len xm M) (Nat.le_trans (Nat.le_add_left 1 1) (Nat.le_add_left 2 _))

section
variable (n L l M hh : Nat) (g : Nat -> List (List Bool)) (P : List (Prod (List Bool) Bool))

/-- the first candidate wins against any start count above M. -/
theorem first6G (c0 : Nat) (hc : M + 1 <= c0) (by0 bb0 y : List Bool) (b : Bool) :
    pickA (fun p : Prod (Prod Nat (List Bool)) (List Bool) => p.1.1) ((c0, by0), bb0) (cand6 n L l M hh g P y b) = cand6 n L l M hh g P y b := by
  rw [pick6_eq n L l M hh g P c0 by0 bb0 y b,
    Found.Pnp992.ble_false c0 (cntB (Found.Pnp3614.ansP n L l M hh g (P ++ [(y, b)])) M) (Nat.le_trans (Nat.succ_le_succ (cntB_le _ M)) hc)]
  rfl

/-- **any start count above M gives the same scan.** -/
theorem start6 (c0 : Nat) (hc : M + 1 <= c0) (by0 bb0 y : List Bool) (bs : List Bool) (hb : bs ≠ []) :
    scanP (pickA (fun p : Prod (Prod Nat (List Bool)) (List Bool) => p.1.1)) (cand6 n L l M hh g P) nxR (((c0, by0), bb0), y) bs =
      scanP (pickA (fun p : Prod (Prod Nat (List Bool)) (List Bool) => p.1.1)) (cand6 n L l M hh g P) nxR (((M + 1, []), []), y) bs := by
  cases bs with
  | nil => exact absurd rfl hb
  | cons b bs =>
    show scanP (pickA (fun p : Prod (Prod Nat (List Bool)) (List Bool) => p.1.1)) (cand6 n L l M hh g P) nxR
        (pickA (fun p : Prod (Prod Nat (List Bool)) (List Bool) => p.1.1) ((c0, by0), bb0) (cand6 n L l M hh g P y b), nxR y) bs =
      scanP (pickA (fun p : Prod (Prod Nat (List Bool)) (List Bool) => p.1.1)) (cand6 n L l M hh g P) nxR
        (pickA (fun p : Prod (Prod Nat (List Bool)) (List Bool) => p.1.1) ((M + 1, []), []) (cand6 n L l M hh g P y b), nxR y) bs
    rw [first6G n L l M hh g P c0 hc by0 bb0 y b, first6G n L l M hh g P (M + 1) (Nat.le_refl _) [] [] y b]
end

/-- **the update between two rounds.** -/
def h2 (z : List Bool) : List Bool :=
  enc (true :: tr (fS 4 z).length) (enc [] (enc (zsF (fS 2 z))
    (enc (Found.Pnp3381.addP (enc (fS 3 z) (enc (enc (fS 1 z) (fS 5 z)) []))) (enc (fS 4 z) (enc [] [])))))

theorem cf_h2 : CompF (fun _ => True) h2 := by
  have cN := Found.Owf222.cf_nil (fun _ : List Bool => True)
  have c0 : CompF (fun _ => True) (fun z => true :: tr (fS 4 z).length) :=
    Found.Pnp2946.cf_cons1 _ (Found.Pnp2439.cf_lenOf _ (fS 4) (cf_fS 4))
  have c2 : CompF (fun _ => True) (fun z => zsF (fS 2 z)) := Found.Pnp3127.cf_c (fS 2) zsF (cf_fS 2) cf_zsF
  have c3 : CompF (fun _ => True) (fun z => Found.Pnp3381.addP (enc (fS 3 z) (enc (enc (fS 1 z) (fS 5 z)) []))) :=
    Found.Pnp3127.cf_c (fun z => enc (fS 3 z) (enc (enc (fS 1 z) (fS 5 z)) [])) Found.Pnp3381.addP
      (cf_cons2 _ _ _ (cf_fS 3) (cf_cons2 _ _ _ (cf_cons2 _ _ _ (cf_fS 1) (cf_fS 5)) cN)) Found.Pnp3381.cf_addP
  exact cf_cons2 _ _ _ c0 (cf_cons2 _ _ _ cN (cf_cons2 _ _ _ c2 (cf_cons2 _ _ _ c3
    (cf_cons2 _ _ _ (cf_fS 4) (cf_cons2 _ _ _ cN cN)))))

/-- **the value of the update.** -/
theorem h2_val (bc : Nat) (by_ y C it bb : List Bool) :
    h2 (false :: stT bc by_ y C it (enc bb [])) =
      stT (it.length + 1) [] (zs y.length) (Found.Pnp3381.addP (enc C (enc (enc by_ bb) []))) it (enc [] []) := by
  have h := fS_stT false bc by_ y C it (enc bb [])
  have h5 := fS5 false bc by_ y C it bb
  unfold h2
  rw [h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2, h5, zsF_val]
  rfl

/-- **with the context of P and a one-bit field, the update adds the pair.** -/
theorem h2_cSP (n L l hh : Nat) (P : List (Prod (List Bool) Bool)) (bc : Nat) (by_ y it : List Bool) (b : Bool) :
    h2 (false :: stT bc by_ y (cSP n L l hh P) it (enc [b] [])) =
      stT (it.length + 1) [] (zs y.length) (cSP n L l hh (P ++ [(by_, b)])) it (enc [] []) := by
  rw [h2_val, Found.Pnp3381.addP_val]

end Found.Sl3440

#print axioms Found.Sl3440.len_zs
#print axioms Found.Sl3440.valF_zs
#print axioms Found.Sl3440.nth0_zs
#print axioms Found.Sl3440.it_len
#print axioms Found.Sl3440.first6G
#print axioms Found.Sl3440.start6
#print axioms Found.Sl3440.cf_h2
#print axioms Found.Sl3440.h2_val
#print axioms Found.Sl3440.h2_cSP

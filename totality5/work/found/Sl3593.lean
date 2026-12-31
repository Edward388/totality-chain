/-
  T330 generated piece Sl3593 (gen_seedless.py from found/Pnp3593, seedless count of Pnp3613/Pnp3614). found/Sl3593 -- H67 route (i), step 8f-6o: the scan states of the decider have points of the input
  point length.
  The scan of the final phase starts at the all-zero point of length k and moves by nxR, which keeps the length
  (foldY_len). So every state the scan step and the final query are called on lies in ScanIn k (Pnp3591): the states
  of the fold (fold_in), and in particular the end state of the decider's final phase on the table srcF |d| f (end_in).
  This is what lets the uniform scan step and final query (Pnp3591, Pnp3592) replace the ones with a fixed default
  point.
    * foldY_len, scan_in_eq, fold_in, end_in.
  CIC dependence: none.
-/
import found.Sl3591
import found.Sn3566
import found.Pnp3614
namespace Found.Sl3593
set_option autoImplicit false
open Found.Pnp23 (tr)
open Found.Owf305 (bitv)
open Found.Pnp3384 (nxR)
open Found.Sl3385 (fS)
open Found.Sl3556 (foldY scY)
open Found.Sl3557 (hFs)
open Found.Sl3558 (encSt)
open Found.Sl3591 (ScanIn)
open Found.Pnp3366 (foldS)
open Found.Sn3455 (srcF v0F)
open Found.Sl3436 (stepH6)
open Found.Sl3440 (h2)
open Found.Sn3415 (itG)
open Found.Pnp2673 (pairsOf)
open Found.Sl3562 (hPf)

theorem foldY_len (V : Prod (List Found.Pnp2512.NG) Nat) (dd : List Bool) :
    forall (bs : List Bool) (t : Prod (Prod Bool (Prod (List Bool) (Prod Bool Bool))) (List Bool)),
      (foldY V dd nxR t bs).2.length = t.2.length
  | [], _ => rfl
  | b :: bs, t => (foldY_len V dd bs (scY V dd nxR t b)).trans (Found.Sl3389.len_nxR t.2)

theorem scan_in_eq (u Q : List Bool) (t : Prod (Prod Bool (Prod (List Bool) (Prod Bool Bool))) (List Bool)) (k : Nat)
    (h : t.2.length = k) : ScanIn k (false :: encSt u Q t) :=
  (congrArg List.length (Found.Sl3557.fS_stF false u t.2 (tr (bitv t.1.1)) t.1.2.1 [t.1.2.2.1] [t.1.2.2.2] Q).2.1).trans h

theorem fold_in (dd : List Bool) (L : Nat) (u Q : List Bool) (hu : u.length = L) (bs : List Bool)
    (t : Prod (Prod Bool (Prod (List Bool) (Prod Bool Bool))) (List Bool)) (k : Nat) (h : t.2.length = k) :
    ScanIn k (false :: foldS (hFs dd) (encSt u Q t) bs) := by
  rw [Found.Sl3558.foldS_hFs dd L u Q hu bs t]
  exact scan_in_eq u Q _ k ((foldY_len _ dd bs t).trans h)

/-- **the end state of the decider's scan lies in ScanIn |d|.** -/
theorem end_in (n L l M c hh : Nat) (g : Nat -> List (List Bool)) (f : List Bool -> Bool) (d : List Bool)
    (hg : forall m, m < M -> forall z, List.Mem z (g m) -> m * (l * L + 1) <= z.length) (N : Nat) :
    ScanIn d.length (false :: foldS (hFs d) (hPf (false :: itG stepH6 h2 (srcF d.length f) N
      (v0F n L l M hh g d.length (pairsOf f [])))) (srcF d.length f)) :=
  match Found.Sn3566.round_end n L l M c hh g f d.length d hg [] N with
  | ⟨c', er⟩ => by
    rw [er, Found.Sl3562.hPf_gap]
    exact fold_in d L _ _ (by show (Found.Pnp2759.srch _ L []).length = L; rw [Found.Pnp2759.srch_len]; exact Nat.zero_add L)
      _ _ d.length (Found.Sl3440.len_zs d.length)

end Found.Sl3593

#print axioms Found.Sl3593.foldY_len
#print axioms Found.Sl3593.scan_in_eq
#print axioms Found.Sl3593.fold_in
#print axioms Found.Sl3593.end_in

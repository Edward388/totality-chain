/-
  T330 generated piece Nc3569 (gen_noclock.py from found/Pnp3569, blocks with no clock of Pnp3585). found/Nc3569 -- H67 route (i), step 8f-5c-6: the length conditions of the final phase.
  The scan keeps the invariants of Pnp3564, so its end state has at most bS u Q k bits (fold_len). The output map
  gives one bit (hOq_len). So in dec_runF of Pnp3568 the length conditions hLa and hLb hold with La = bS uN QN k and
  Lb = 1, and hmO holds once pe eO (bS uN QN k + 1) <= mF2 (dec_runL).
    * fold_len, hOq_len, end_len, dec_runL.
  CIC dependence: none.
-/
import found.Nc3568
import found.Pnp3585
import found.Nc3554
import found.Nc3566
namespace Found.Nc3569
set_option autoImplicit false
open Found.Pnp3 (PE pe)
open Found.Pnp20 (Ins revApp)
open Found.Pnp21 (Runs)
open Found.Pnp3352 (CompRMD)
open Found.Nc3455 (srcF v0F LmF)
open Found.Pnp3436 (StIn6 stepH6)
open Found.Pnp3440 (h2)
open Found.Nc3415 (itG)
open Found.Pnp3366 (foldS)
open Found.Pnp2290 (lgF)
open Found.Pnp59 (inpR)
open Found.Nc3497 (hB lB)
open Found.Nc3553 (zH decProgH)
open Found.Nc3552 (hBG)
open Found.Pnp2673 (pairsOf)
open Found.Pnp3558 (encSt)
open Found.Pnp3562 (hPf InR)
open Found.Nc3565 (hOq)
open Found.Pnp3564 (bS lenE scS_p)
open Found.Nc3568 (uN QN)

/-- **the end state of the scan is short.** -/
theorem fold_len (dd u Q : List Bool) (L k : Nat) (hu : u.length = L) :
    forall (bs : List Bool) (t : Prod (Prod Bool (Prod (List Bool) (Prod Bool Bool))) (List Bool)),
      t.2.length = k -> t.1.2.1.length <= k -> (foldS (Found.Pnp3557.hFs dd) (encSt u Q t) bs).length <= bS u Q k
  | [], t, hy, hp => lenE u Q k t hy hp
  | b :: bs, t, hy, hp => by
    have eq : Found.Pnp3557.hFs dd (b :: encSt u Q t) = encSt u Q (Found.Pnp3556.scY (Found.Pnp2665.toV L u) dd Found.Pnp3384.nxR t b) :=
      Found.Pnp3557.hFs_val dd L b u t.2 t.1.2.1 t.1.1 t.1.2.2.1 t.1.2.2.2 Q hu
    have hy' : (Found.Pnp3556.scY (Found.Pnp2665.toV L u) dd Found.Pnp3384.nxR t b).2.length = k := by
      show (Found.Pnp3384.nxR t.2).length = k
      rw [Found.Pnp3389.len_nxR]; exact hy
    have hp' : (Found.Pnp3556.scY (Found.Pnp2665.toV L u) dd Found.Pnp3384.nxR t b).1.2.1.length <= k :=
      scS_p (Found.Pnp2665.toV L u) dd k t.1 t.2 b hp hy
    show (foldS (Found.Pnp3557.hFs dd) (Found.Pnp3557.hFs dd (b :: encSt u Q t)) bs).length <= bS u Q k
    rw [eq]
    exact fold_len dd u Q L k hu bs _ hy' hp'

theorem hOq_len (dd z : List Bool) : (hOq dd z).length = 1 := rfl

/-- **the scan's end state after N rounds.** -/
theorem end_len (n L l M c hh : Nat) (g : Nat -> List (List Bool)) (f : List Bool -> Bool) (d : List Bool)
    (hg : forall m, m < M -> forall z, List.Mem z (g m) -> m * (l * L + 1) <= z.length) (N : Nat) :
    (foldS (Found.Pnp3557.hFs d) (hPf (false :: itG stepH6 h2 (srcF d.length f) N (v0F n L l M hh g d.length (pairsOf f []))))
      (srcF d.length f)).length <= bS (uN n L l M c hh g f d N) (QN n L l M c hh g f d N) d.length :=
  match Found.Nc3566.round_end n L l M c hh g f d.length d hg [] N with
  | ⟨_, er⟩ => by
    rw [er, Found.Pnp3562.hPf_gap]
    exact fold_len d (uN n L l M c hh g f d N) (QN n L l M c hh g f d N) L d.length
      (by show (Found.Pnp2759.srch _ L []).length = L; rw [Found.Pnp2759.srch_len]; exact Nat.zero_add L)
      _ _ (Found.Pnp3440.len_zs d.length) (Nat.zero_le _)

/-- **the decider program with the length conditions of the final phase discharged.** -/
theorem dec_runL (n L l M c hh : Nat) (g : Nat -> List (List Bool)) (f : List Bool -> Bool) (d : List Bool)
    (hg : forall m, m < M -> forall z, List.Mem z (g m) -> m * (l * L + 1) <= z.length)
    (F : List Ins) (e : PE) (hF : CompRMD StIn6 F e stepH6)
    (F2 : List Ins) (e2 : PE) (hF2 : CompRMD (fun _ => True) F2 e2 h2)
    (PK : List Bool -> Prop) (FK : List Ins) (eK : PE) (hK : List Bool -> List Bool) (cK : CompRMD PK FK eK hK)
    (PV : List Bool -> Prop) (FV : List Ins) (eV : PE) (hV : List Bool -> List Bool) (cV : CompRMD PV FV eV hV)
    (FP : List Ins) (eP : PE) (cP : CompRMD InR FP eP hPf)
    (FF : List Ins) (eF : PE) (cF : CompRMD (Found.Pnp3591.ScanIn d.length) FF eF (Found.Pnp3557.hFs d))
    (FO : List Ins) (eO : PE) (cO : CompRMD (Found.Pnp3591.ScanIn d.length) FO eO (hOq d))
    (mK mV m m2 mP mF mF2 N LF : Nat)
    (hPK : PK (false :: List.replicate (lgF (srcF d.length f).length (srcF d.length f).length) true))
    (hPV : PV (false :: List.replicate (lgF (srcF d.length f).length (srcF d.length f).length) true))
    (hmK : pe eK (false :: List.replicate (lgF (srcF d.length f).length (srcF d.length f).length) true).length <= mK)
    (hmV : pe eV (false :: List.replicate (lgF (srcF d.length f).length (srcF d.length f).length) true).length <= mV)
    (eK0 : hK (false :: List.replicate (lgF (srcF d.length f).length (srcF d.length f).length) true) = List.replicate N false)
    (eV0 : hV (false :: List.replicate (lgF (srcF d.length f).length (srcF d.length f).length) true) = v0F n L l M hh g d.length (pairsOf f []))
    (hm : pe e (LmF n L l M hh g d.length (pairsOf f []).length N + 1) <= m)
    (hm2 : pe e2 (LmF n L l M hh g d.length (pairsOf f []).length N + 1) <= m2)
    (hmP : pe eP (false :: itG stepH6 h2 (srcF d.length f) N (v0F n L l M hh g d.length (pairsOf f []))).length <= mP)
    (hLF : bS (uN n L l M c hh g f d N) (QN n L l M c hh g f d N) d.length <= LF)
    (hmF : pe eF (bS (uN n L l M c hh g f d N) (QN n L l M c hh g f d N) d.length + 1) <= mF)
    (hmO : pe eO (bS (uN n L l M c hh g f d N) (QN n L l M c hh g f d N) d.length + 1) <= mF2) :
    Exists fun NN => Exists fun y : Nat -> List Bool =>
      NN <= hB (srcF d.length f) N (v0F n L l M hh g d.length (pairsOf f [])) mK mV FK FV +
        lB (srcF d.length f).length (LmF n L l M hh g d.length (pairsOf f []).length N) N m m2 F F2 +
        Found.Nc3554.cPB (itG stepH6 h2 (srcF d.length f) N (v0F n L l M hh g d.length (pairsOf f [])))
          (hPf (false :: itG stepH6 h2 (srcF d.length f) N (v0F n L l M hh g d.length (pairsOf f [])))) mP FP +
        hBG (srcF d.length f) (bS (uN n L l M c hh g f d N) (QN n L l M c hh g f d N) d.length) 1 FF FO mF LF mF2
          (hOq d (false :: foldS (Found.Pnp3557.hFs d) (hPf (false :: itG stepH6 h2 (srcF d.length f) N (v0F n L l M hh g d.length (pairsOf f [])))) (srcF d.length f))) /\
      Runs (decProgH mK mV m m2 mP mF mF2 FK FV F F2 FP FF FO) NN 0 (inpR (srcF d.length f))
        (zH mK mV m m2 mP mF mF2 FK FV F F2 FP FF FO + 5) y /\
      y 16 = revApp (hOq d (false :: foldS (Found.Pnp3557.hFs d) (hPf (false :: itG stepH6 h2 (srcF d.length f) N (v0F n L l M hh g d.length (pairsOf f [])))) (srcF d.length f))) [] :=
  have hE := end_len n L l M c hh g f d hg N
  Found.Nc3568.dec_runF n L l M c hh g f d hg F e hF F2 e2 hF2 PK FK eK hK cK PV FV eV hV cV FP eP cP FF eF cF FO eO cO
    mK mV m m2 mP mF mF2 N LF _ 1 hPK hPV hmK hmV eK0 eV0 hm hm2 hmP hLF hmF
    (Nat.le_trans (Found.Pnp3.pe_mono _ _ (Nat.succ_le_succ hE) eO) hmO) hE (Nat.le_refl 1)

end Found.Nc3569

#print axioms Found.Nc3569.fold_len
#print axioms Found.Nc3569.hOq_len
#print axioms Found.Nc3569.end_len
#print axioms Found.Nc3569.dec_runL

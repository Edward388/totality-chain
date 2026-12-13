/-
  T330 piece 1332. found/Pnp1332 -- the readout check of one register (route (a)-2, step (viii),
  PNP_MAP note 91 progress 45, part (c7): ChkAt q o c s1 s2 r t Y Nn is the cell comparison of
  Pnp1329 at o followed by the register comparison of Pnp1330 at o + 10. chk_run: it ends at Y or Nn
  within 5 n + 7 |u| + 4 steps, and at Y exactly when okC n l1 Lc u holds (both checks pass). chk_ok:
  when it accepts and the source list l1 is dropC k L0, the claimed list Lc is the node value
  fL f lo' (n + |u|) (soundness, Pnp1331). chk_comp: conversely when Lc is that node value, okC holds
  (completeness), so an honest claim is always accepted).

  okC, ChkAt; chk_run, chk_ok, ceq_refl, beqB_refl, cmpC_comp, eqS_map, drop_fL, fL_map, len_fL', chk_comp.
    * okC, ChkAt; chk_run, chk_ok, chk_comp.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1331

namespace Found.Pnp1332

open Found.Pnp774 (IIns)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp779 (onesL)
open Found.Pnp1289 (hcd')
open Found.Pnp731 (nthC)
open Found.Pnp672 (revL nthO cellB)
open Found.Pnp749 (fL)
open Found.Pnp1294 (rA)
open Found.Pnp1317 (encC)
open Found.Pnp1318 (dropC)
open Found.Pnp1329 (cmpC ceq hdC tlC CmpCAt cmpC_run)
open Found.Pnp1330 (mapS beqB eqS CmpRAt cr_run)
open Found.Pnp1331 (rA_rev chk_fL nthC_mapS tl_nth hd_nth len_revL)
open Found.Pnp70 (bsel)

/-- Both checks pass. -/
def okC (n : Nat) (l1 Lc : List (Option Bool)) (u : List Bool) : Bool :=
  cmpC n l1 Lc && eqS (rA u []) (dropC n Lc)

structure ChkAt (q : List IIns) (o c s1 s2 r t Y Nn : Nat) : Prop where
  cc : CmpCAt q o c s1 s2 (o + 10) Nn
  cr : CmpRAt q (o + 10) r t s2 Y Nn

/-- The readout check of one register. -/
theorem chk_run (xs : List (List Bool)) (q : List IIns) (o c s1 s2 r t Y Nn : Nat) (he : ChkAt q o c s1 s2 r t Y Nn)
    (h12 : Nat.beq s1 s2 = false) (hc1 : Nat.beq c s1 = false) (hc2 : Nat.beq c s2 = false)
    (hrt : Nat.beq r t = false) (hts : Nat.beq t s2 = false) (hrs : Nat.beq r s2 = false)
    (hcr : Nat.beq c r = false) (hct : Nat.beq c t = false) (h1r : Nat.beq s1 r = false) (h1t : Nat.beq s1 t = false)
    (n : Nat) (l1 Lc : List (Option Bool)) (u : List Bool) (x : Nat -> List Bool)
    (hc : x c = onesL n) (hs1 : x s1 = encC l1) (hs2 : x s2 = encC Lc) (hr : x r = u) (ht : x t = []) :
    Exists fun N => Exists fun y => N <= 5 * n + 7 * u.length + 4 /\ IRuns xs q N o x (bsel (okC n l1 Lc u) Y Nn) y := by
  obtain ⟨N1, y1, b1, R1, ok1, k1⟩ := cmpC_run xs q o c s1 s2 (o + 10) Nn he.cc h12 hc1 hc2 n l1 Lc x hc hs1 hs2
  cases hq : cmpC n l1 Lc with
  | false =>
    rw [hq] at R1
    refine ⟨N1, y1, Nat.le_trans b1 ?_, ?_⟩
    · have e : 5 * n + 7 * u.length + 4 = 5 * n + 1 + (7 * u.length + 3) := by lib_nat
      rw [e]; exact Nat.le_add_right _ _
    · show IRuns xs q N1 o x (bsel (cmpC n l1 Lc && eqS (rA u []) (dropC n Lc)) Y Nn) y1
      rw [hq]; exact R1
  | true =>
    rw [hq] at R1
    have y1s2 : y1 s2 = encC (dropC n Lc) := (ok1 hq).2.1
    have y1r : y1 r = u := by rw [k1 r (hcd' r c hcr) (hcd' r s1 h1r) hrs]; exact hr
    have y1t : y1 t = [] := by rw [k1 t (hcd' t c hct) (hcd' t s1 h1t) hts]; exact ht
    obtain ⟨N2, y2, b2, R2, _, _⟩ := cr_run xs q (o + 10) r t s2 Y Nn he.cr hrt hts hrs u (dropC n Lc) y1 y1r y1t y1s2
    refine ⟨N1 + N2, y2, ?_, ?_⟩
    · have e : 5 * n + 7 * u.length + 4 = 5 * n + 1 + (7 * u.length + 3) := by lib_nat
      rw [e]; exact Nat.add_le_add b1 b2
    · show IRuns xs q _ o x (bsel (cmpC n l1 Lc && eqS (rA u []) (dropC n Lc)) Y Nn) y2
      rw [hq]; exact iruns_seq xs q N1 N2 _ _ _ _ _ _ R1 R2

/-- Soundness: an accepted claim is the node value. -/
theorem chk_ok (f : Nat -> Option Bool) (lo' n k : Nat) (L0 Lc : List (Option Bool)) (u : List Bool)
    (h1 : forall e, e < n -> f (lo' + e) = nthC L0 (k + e))
    (h2 : forall e, e < u.length -> f (lo' + n + e) = cellB u e)
    (hok : okC n (dropC k L0) Lc u = true) : Lc = fL f lo' (n + u.length) := by
  cases hq : cmpC n (dropC k L0) Lc with
  | false =>
    have t : (cmpC n (dropC k L0) Lc && eqS (rA u []) (dropC n Lc)) = true := hok
    rw [hq] at t; exact nomatch t
  | true =>
    have t : (cmpC n (dropC k L0) Lc && eqS (rA u []) (dropC n Lc)) = true := hok
    rw [hq] at t
    exact chk_fL f lo' n k L0 Lc u h1 h2 hq t

theorem ceq_refl : forall a : Option Bool, ceq a a = true
  | none => rfl
  | some false => rfl
  | some true => rfl

theorem beqB_refl : forall b : Bool, beqB b b = true
  | false => rfl
  | true => rfl

/-- Completeness of the cell comparison. -/
theorem cmpC_comp : forall (n : Nat) (l1 l2 : List (Option Bool)), n <= l2.length ->
    (forall e, e < n -> nthC l2 e = nthC l1 e) -> cmpC n l1 l2 = true
  | 0, _, _, _, _ => rfl
  | _ + 1, _, [], h, _ => absurd h (Nat.not_succ_le_zero _)
  | n + 1, l1, c2 :: l2, hl, hc => by
    have h0 : c2 = hdC l1 := by rw [hd_nth]; exact hc 0 (Nat.zero_lt_succ _)
    show (ceq (hdC l1) c2 && cmpC n (tlC l1) l2) = true
    rw [h0, ceq_refl, cmpC_comp n (tlC l1) l2 (Nat.le_of_succ_le_succ hl)
      (fun e he => by rw [tl_nth]; exact hc (e + 1) (Nat.succ_lt_succ he))]
    rfl

theorem eqS_map : forall bs : List Bool, eqS bs (mapS bs) = true
  | [] => rfl
  | b :: bs => by
    show (beqB b b && eqS bs (mapS bs)) = true
    rw [beqB_refl, eqS_map bs]; rfl

theorem drop_fL (f : Nat -> Option Bool) : forall (n lo m : Nat), dropC n (fL f lo (n + m)) = fL f (lo + n) m
  | 0, lo, m => by rw [Nat.zero_add]; rfl
  | n + 1, lo, m => by
    rw [Nat.add_right_comm n 1 m]
    show dropC n (fL f (lo + 1) (n + m)) = _
    rw [drop_fL f n (lo + 1) m, Nat.add_assoc, Nat.add_comm 1 n]

/-- The cells of u bottom-up as a cell list. -/
theorem fL_map (f : Nat -> Option Bool) : forall (bs : List Bool) (lo : Nat),
    (forall e, e < bs.length -> f (lo + e) = nthO bs e) -> fL f lo bs.length = mapS bs
  | [], _, _ => rfl
  | b :: bs, lo, h => by
    show f lo :: fL f (lo + 1) bs.length = some b :: mapS bs
    rw [show f lo = some b from h 0 (Nat.zero_lt_succ _),
      fL_map f bs (lo + 1) (fun e he => by
        rw [Nat.add_assoc, Nat.add_comm 1 e]; exact h (e + 1) (Nat.succ_lt_succ he))]

theorem len_fL' (f : Nat -> Option Bool) (lo m : Nat) : (fL f lo m).length = m := Found.Pnp1331.len_fL f lo m

/-- Completeness: the node value is accepted. -/
theorem chk_comp (f : Nat -> Option Bool) (lo' n k : Nat) (L0 : List (Option Bool)) (u : List Bool)
    (h1 : forall e, e < n -> f (lo' + e) = nthC L0 (k + e))
    (h2 : forall e, e < u.length -> f (lo' + n + e) = cellB u e) :
    okC n (dropC k L0) (fL f lo' (n + u.length)) u = true := by
  have c1 : cmpC n (dropC k L0) (fL f lo' (n + u.length)) = true := by
    apply cmpC_comp
    · rw [len_fL']; exact Nat.le_add_right n _
    · intro e he
      rw [Found.Pnp1331.nthC_fL f lo' _ e (Nat.lt_of_lt_of_le he (Nat.le_add_right n _)), h1 e he,
        Found.Pnp1331.nth_lt]
  have c2 : dropC n (fL f lo' (n + u.length)) = mapS (rA u []) := by
    rw [drop_fL, rA_rev, <- len_revL u]
    apply fL_map
    intro e he
    rw [len_revL] at he
    exact h2 e he
  show (cmpC n (dropC k L0) (fL f lo' (n + u.length)) && eqS (rA u []) (dropC n (fL f lo' (n + u.length)))) = true
  rw [c1, c2, eqS_map]; rfl

end Found.Pnp1332

#print axioms Found.Pnp1332.chk_run
#print axioms Found.Pnp1332.chk_ok
#print axioms Found.Pnp1332.ceq_refl
#print axioms Found.Pnp1332.beqB_refl
#print axioms Found.Pnp1332.cmpC_comp
#print axioms Found.Pnp1332.eqS_map
#print axioms Found.Pnp1332.drop_fL
#print axioms Found.Pnp1332.fL_map
#print axioms Found.Pnp1332.len_fL'
#print axioms Found.Pnp1332.chk_comp

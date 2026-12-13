/-
  T330 piece 1347. found/Pnp1347 -- what the padded readout check means (route (a)-2, step (viii),
  PNP_MAP note 91 progress 48, part (iv)): chkP_ok: when okCP accepts the claimed slot Lc against the
  source list dropC k L0 and the final register u, the slot is the node value fL f lo' (n + |u|)
  followed by none cells (soundness, through ext with the cell lemmas nth_appL, nth_appR, nth_nN).
  chkP_comp: conversely the node value followed by any number of none cells is accepted
  (completeness, through dropC_appO), so an honest padded slot is always accepted).

  len_appO, nth_appL, nth_appR, nth_nN, len_nN, dropC_appO, chkP_ok, chkP_comp.
    * chkP_ok, chkP_comp.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1346

namespace Found.Pnp1347

open Found.Pnp731 (nthC)
open Found.Pnp672 (revL nthO cellB)
open Found.Pnp749 (fL)
open Found.Pnp1294 (rA)
open Found.Pnp1318 (dropC)
open Found.Pnp1329 (cmpC)
open Found.Pnp1330 (mapS)
open Found.Pnp1331 (rA_rev nthC_mapS len_revL len_mapS cmpC_spec len_drop nth_lt nthC_fL len_fL ext)
open Found.Pnp1332 (cmpC_comp drop_fL fL_map len_fL')
open Found.Pnp1346 (eqSP nN appO okCP eqSP_sound eqSP_comp)

theorem len_appO : forall (a b : List (Option Bool)), (appO a b).length = a.length + b.length
  | [], b => (Nat.zero_add _).symm
  | _ :: a, b => by
    show (appO a b).length + 1 = a.length + 1 + b.length
    rw [len_appO a b, Nat.add_right_comm]

theorem nth_appL : forall (a b : List (Option Bool)) (e : Nat), e < a.length -> nthC (appO a b) e = nthC a e
  | [], _, _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, _, 0, _ => rfl
  | _ :: a, b, e + 1, h => nth_appL a b e (Nat.lt_of_succ_lt_succ h)

theorem nth_appR : forall (a b : List (Option Bool)) (d : Nat), nthC (appO a b) (a.length + d) = nthC b d
  | [], b, d => by show nthC b (0 + d) = nthC b d; rw [Nat.zero_add]
  | c :: a, b, d => by
    have e : (c :: a).length + d = (a.length + d) + 1 := by show a.length + 1 + d = _; exact Nat.add_right_comm _ _ _
    rw [e]; exact nth_appR a b d

theorem nth_nN : forall (k d : Nat), nthC (nN k) d = none
  | 0, _ => rfl
  | _ + 1, 0 => rfl
  | k + 1, d + 1 => nth_nN k d

theorem len_nN : forall k : Nat, (nN k).length = k
  | 0 => rfl
  | k + 1 => congrArg Nat.succ (len_nN k)

theorem dropC_appO : forall (n : Nat) (a b : List (Option Bool)), n <= a.length -> dropC n (appO a b) = appO (dropC n a) b
  | 0, _, _, _ => rfl
  | _ + 1, [], _, h => absurd h (Nat.not_succ_le_zero _)
  | n + 1, _ :: a, b, h => dropC_appO n a b (Nat.le_of_succ_le_succ h)

/-- Soundness: an accepted padded slot is the node value followed by none cells. -/
theorem chkP_ok (f : Nat -> Option Bool) (lo' n k : Nat) (L0 Lc : List (Option Bool)) (R : List Bool)
    (h1 : forall e, e < n -> f (lo' + e) = nthC L0 (k + e))
    (h2 : forall e, e < R.length -> f (lo' + n + e) = cellB R e)
    (hok : okCP n (dropC k L0) Lc R = true) : Exists fun k' => Lc = appO (fL f lo' (n + R.length)) (nN k') := by
  have hok' : (cmpC n (dropC k L0) Lc && eqSP (rA R []) (dropC n Lc)) = true := hok
  cases hq : cmpC n (dropC k L0) Lc with
  | false => rw [hq] at hok'; exact nomatch hok'
  | true =>
    rw [hq] at hok'
    obtain ⟨hn, hcc⟩ := cmpC_spec n (dropC k L0) Lc hq
    obtain ⟨k', hk⟩ := eqSP_sound _ _ hok'
    have hR : (mapS (rA R [])).length = R.length := by rw [len_mapS, rA_rev, len_revL]
    have hl := len_drop n Lc hn
    rw [hk, len_appO, hR, len_nN] at hl
    refine ⟨k', ext _ _ ?_ ?_⟩
    · rw [len_appO, len_fL, len_nN, <- hl]; lib_nat
    · intro e he
      cases Nat.lt_or_ge e n with
      | inl hlt =>
        rw [hcc e hlt, nth_lt, nth_appL _ _ e (by rw [len_fL]; exact Nat.lt_of_lt_of_le hlt (Nat.le_add_right n _)),
          nthC_fL f lo' _ e (Nat.lt_of_lt_of_le hlt (Nat.le_add_right n _)), h1 e hlt]
      | inr hge =>
        obtain ⟨d, hdd⟩ := Found.Pnp732.le_ex2 n e hge
        rw [hdd, <- nth_lt, hk]
        cases Nat.lt_or_ge d R.length with
        | inl hdl =>
          rw [nth_appL _ _ d (by rw [hR]; exact hdl),
            nth_appL _ _ (n + d) (by rw [len_fL]; exact Nat.add_lt_add_left hdl n),
            nthC_fL f lo' _ (n + d) (Nat.add_lt_add_left hdl n), <- Nat.add_assoc, h2 d hdl, nthC_mapS, rA_rev]
          rfl
        | inr hdg =>
          obtain ⟨d', hd'⟩ := Found.Pnp732.le_ex2 R.length d hdg
          have e1 : n + d = (fL f lo' (n + R.length)).length + d' := by rw [len_fL, hd', Nat.add_assoc]
          rw [e1, nth_appR, nth_nN, hd', <- hR, nth_appR, nth_nN]

/-- Completeness: the node value followed by none cells is accepted. -/
theorem chkP_comp (f : Nat -> Option Bool) (lo' n k k' : Nat) (L0 : List (Option Bool)) (u : List Bool)
    (h1 : forall e, e < n -> f (lo' + e) = nthC L0 (k + e))
    (h2 : forall e, e < u.length -> f (lo' + n + e) = cellB u e) :
    okCP n (dropC k L0) (appO (fL f lo' (n + u.length)) (nN k')) u = true := by
  have hl : n <= (fL f lo' (n + u.length)).length := by rw [len_fL']; exact Nat.le_add_right n _
  have c1 : cmpC n (dropC k L0) (appO (fL f lo' (n + u.length)) (nN k')) = true := by
    apply cmpC_comp
    · rw [len_appO]; exact Nat.le_trans hl (Nat.le_add_right _ _)
    · intro e he
      rw [nth_appL _ _ e (Nat.lt_of_lt_of_le he hl),
        Found.Pnp1331.nthC_fL f lo' _ e (Nat.lt_of_lt_of_le he (Nat.le_add_right n _)), h1 e he, nth_lt]
  have c2 : dropC n (fL f lo' (n + u.length)) = mapS (rA u []) := by
    rw [drop_fL, rA_rev, <- len_revL u]
    apply fL_map
    intro e he
    rw [len_revL] at he
    exact h2 e he
  show (cmpC n (dropC k L0) (appO (fL f lo' (n + u.length)) (nN k')) &&
    eqSP (rA u []) (dropC n (appO (fL f lo' (n + u.length)) (nN k')))) = true
  rw [c1, dropC_appO n _ _ hl, c2, eqSP_comp]; rfl

end Found.Pnp1347

#print axioms Found.Pnp1347.len_appO
#print axioms Found.Pnp1347.nth_appL
#print axioms Found.Pnp1347.nth_appR
#print axioms Found.Pnp1347.nth_nN
#print axioms Found.Pnp1347.len_nN
#print axioms Found.Pnp1347.dropC_appO
#print axioms Found.Pnp1347.chkP_ok
#print axioms Found.Pnp1347.chkP_comp

/-
  T330 piece 1331. found/Pnp1331 -- the two checks give the node value (route (a)-2, step (viii),
  PNP_MAP note 91 progress 45, part (c7): a claimed node value Lc of block w for register r should be
  fL f lo' cnt (outL, Pnp1259): cells lo', lo' + 1, ... with the cells below the window bottom read
  from a source list and the cells above it read from the final register R bottom-up (cellB). When the
  first n cells of Lc agree with the source list after a skip of k (cmpC, Pnp1329) and the rest of Lc is
  some b for the bits of R bottom-up (eqS, Pnp1330), then Lc = fL f lo' (n + |R|) (chk_fL), provided
  f matches those cells. So the checker's two comparison gadgets decide the claimed value exactly).

  rA_rev, nthC_mapS, len_mapS, len_revL, nthC_fL, len_fL, ext, tl_nth, hd_nth, ceq_eq, cmpC_spec, len_drop, nth_lt, chk_fL.
    * chk_fL.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1330
import found.Pnp749

namespace Found.Pnp1331

open Found.Pnp731 (nthC)
open Found.Pnp672 (revL nthO cellB)
open Found.Pnp749 (fL)
open Found.Pnp1294 (rA)
open Found.Pnp1318 (dropC)
open Found.Pnp1329 (cmpC ceq hdC tlC dropC_nil)
open Found.Pnp1330 (mapS eqS eqS_sound)

theorem rA_rev : forall u : List Bool, rA u [] = revL u
  | [] => rfl
  | x :: u => by
    show rA u [x] = revL u ++ [x]
    rw [Found.Pnp1319.rA_nil u [x], rA_rev u]

theorem nthC_mapS : forall (bs : List Bool) (e : Nat), nthC (mapS bs) e = nthO bs e
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: bs, e + 1 => nthC_mapS bs e

theorem len_mapS : forall bs : List Bool, (mapS bs).length = bs.length
  | [] => rfl
  | _ :: bs => congrArg Nat.succ (len_mapS bs)

theorem len_revL : forall u : List Bool, (revL u).length = u.length
  | [] => rfl
  | x :: u => by
    show (revL u ++ [x]).length = u.length + 1
    rw [Found.Pnp668.len_app, len_revL u]; rfl

theorem nthC_fL (f : Nat -> Option Bool) : forall (lo cnt e : Nat), e < cnt -> nthC (fL f lo cnt) e = f (lo + e)
  | _, 0, _, h => absurd h (Nat.not_lt_zero _)
  | lo, _ + 1, 0, _ => by rw [Nat.add_zero]; rfl
  | lo, cnt + 1, e + 1, h => by
    show nthC (fL f (lo + 1) cnt) e = _
    rw [nthC_fL f (lo + 1) cnt e (Nat.lt_of_succ_lt_succ h), Nat.add_right_comm lo 1 e]
    rfl

theorem len_fL (f : Nat -> Option Bool) : forall (lo cnt : Nat), (fL f lo cnt).length = cnt
  | _, 0 => rfl
  | lo, cnt + 1 => congrArg Nat.succ (len_fL f (lo + 1) cnt)

/-- Two cell lists of the same length with the same cells are equal. -/
theorem ext : forall (a b : List (Option Bool)), a.length = b.length ->
    (forall e, e < a.length -> nthC a e = nthC b e) -> a = b
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => nomatch h
  | _ :: _, [], h, _ => nomatch h
  | x :: a, y :: b, hl, hc => by
    have h0 : x = y := hc 0 (Nat.zero_lt_succ _)
    rw [h0, ext a b (Nat.succ.inj hl) (fun e he => hc (e + 1) (Nat.succ_lt_succ he))]

theorem tl_nth : forall (l : List (Option Bool)) (e : Nat), nthC (tlC l) e = nthC l (e + 1)
  | [], _ => rfl
  | _ :: _, _ => rfl

theorem hd_nth : forall l : List (Option Bool), hdC l = nthC l 0
  | [] => rfl
  | _ :: _ => rfl

theorem ceq_eq : forall (a b : Option Bool), ceq a b = true -> a = b
  | none, none, _ => rfl
  | some false, some false, _ => rfl
  | some true, some true, _ => rfl
  | none, some _, h => nomatch h
  | some _, none, h => nomatch h
  | some false, some true, h => nomatch h
  | some true, some false, h => nomatch h

/-- What cmpC checks. -/
theorem cmpC_spec : forall (n : Nat) (l1 l2 : List (Option Bool)), cmpC n l1 l2 = true ->
    n <= l2.length /\ forall e, e < n -> nthC l2 e = nthC l1 e
  | 0, _, _, _ => ⟨Nat.zero_le _, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | _ + 1, _, [], h => nomatch h
  | n + 1, l1, c2 :: l2, h => by
    have h' : (ceq (hdC l1) c2 && cmpC n (tlC l1) l2) = true := h
    cases hq : ceq (hdC l1) c2 with
    | false => rw [hq] at h'; exact nomatch h'
    | true =>
      rw [hq] at h'
      obtain ⟨hl, hc⟩ := cmpC_spec n (tlC l1) l2 h'
      refine ⟨Nat.succ_le_succ hl, fun e he => ?_⟩
      cases e with
      | zero => show c2 = nthC l1 0; rw [<- hd_nth]; exact (ceq_eq _ _ hq).symm
      | succ e => show nthC l2 e = _; rw [hc e (Nat.lt_of_succ_lt_succ he), tl_nth]

theorem len_drop : forall (n : Nat) (l : List (Option Bool)), n <= l.length -> (dropC n l).length + n = l.length
  | 0, _, _ => rfl
  | _ + 1, [], h => absurd h (Nat.not_succ_le_zero _)
  | n + 1, _ :: l, h => congrArg Nat.succ (len_drop n l (Nat.le_of_succ_le_succ h))

theorem nth_lt (l : List (Option Bool)) : forall (n e : Nat), nthC (dropC n l) e = nthC l (n + e) :=
  fun n e => Found.Pnp1319.nthC_drop n l e

/-- The two checks give the node value. -/
theorem chk_fL (f : Nat -> Option Bool) (lo' n k : Nat) (L0 Lc : List (Option Bool)) (R : List Bool)
    (h1 : forall e, e < n -> f (lo' + e) = nthC L0 (k + e))
    (h2 : forall e, e < R.length -> f (lo' + n + e) = cellB R e)
    (hc : cmpC n (dropC k L0) Lc = true) (hs : eqS (rA R []) (dropC n Lc) = true) :
    Lc = fL f lo' (n + R.length) := by
  obtain ⟨hn, hcc⟩ := cmpC_spec n (dropC k L0) Lc hc
  have hd := eqS_sound _ _ hs
  have hl := len_drop n Lc hn
  rw [hd, len_mapS, rA_rev, len_revL] at hl
  apply ext
  · rw [len_fL, <- hl, Nat.add_comm]
  · intro e he
    have he' : e < n + R.length := by rw [Nat.add_comm, hl]; exact he
    rw [nthC_fL f lo' _ e he']
    cases Nat.lt_or_ge e n with
    | inl hlt =>
      rw [hcc e hlt, nth_lt, h1 e hlt]
    | inr hge =>
      obtain ⟨d, hdd⟩ := Found.Pnp732.le_ex2 n e hge
      have hdl : d < R.length := by
        rw [hdd] at he'
        exact Nat.lt_of_add_lt_add_left he'
      rw [hdd, <- Nat.add_assoc, h2 d hdl, <- nth_lt, hd, nthC_mapS, rA_rev]
      rfl

end Found.Pnp1331

#print axioms Found.Pnp1331.rA_rev
#print axioms Found.Pnp1331.nthC_mapS
#print axioms Found.Pnp1331.len_mapS
#print axioms Found.Pnp1331.len_revL
#print axioms Found.Pnp1331.nthC_fL
#print axioms Found.Pnp1331.len_fL
#print axioms Found.Pnp1331.ext
#print axioms Found.Pnp1331.tl_nth
#print axioms Found.Pnp1331.hd_nth
#print axioms Found.Pnp1331.ceq_eq
#print axioms Found.Pnp1331.cmpC_spec
#print axioms Found.Pnp1331.len_drop
#print axioms Found.Pnp1331.nth_lt
#print axioms Found.Pnp1331.chk_fL

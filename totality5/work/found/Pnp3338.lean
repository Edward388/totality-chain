/-
  T330 piece 3338. found/Pnp3338 -- chain 3, step C3-7 s4 (18t-11h-15): window 4's slot list toSlots from the bit code
  of a formula, by TL terms.
  The certificate table of the MOD moduli m <= M is a constant term (litL (facL fac 0 (M + 1)), whose entry m is fac m,
  facL_nth). Running the fold of the algebra crOps (Pnp3336) over the tokens of the bit code gives the relative slots
  and output wire of compRF (crT, den_crT). Placing every relative wire at the offset n (instWT, instST) and putting
  the n variable slots in front (varSlotsT) gives toSlots n R ps fac f (toSlotsT, den_toSlotsT), by compF_inst
  (Pnp3332).
    * litP, den_litP, litL, den_litL, facL, facL_nth, crT, den_crT, instWT, den_instWT, instST, den_instST,
      inst_list, varSlotsT, den_varSlotsT, toSlotsT, den_toSlotsT.
  CIC dependence: none.
-/
import found.Pnp3336
import found.Pnp3050
namespace Found.Pnp3338
set_option autoImplicit false
open Found.Pnp2968
open Found.Pnp2987 (ren den_ren wk1 agree_wk1 den_wk1)
open Found.Pnp2986 (addT den_add)
open Found.Pnp2989 (appT den_app hdT den_hd)
open Found.Pnp3046 (numT den_numT mods_mono)
open Found.Pnp3150 (mapGT den_mapGT)
open Found.Pnp3310 (nthG nth_tail)
open Found.Pnp3304 (slTy encSl encGK)
open Found.Pnp3025 (Ops alOf runT den_runT)
open Found.Pnp3023 (semA run_tkA)
open Found.Pnp3031 (toksT den_toks)
open Found.Pnp815 (AF dpA)
open Found.Pnp821 (encA)
open Found.Pnp3332 (WR SR instW instS compRF compF_inst)
open Found.Pnp3334 (wrTy srTy encSR mapL_lm)
open Found.Pnp3336 (crTy encC crOps sem_crA)
open LibAccFqRounds (mapL)
open LibAccLayerC (GK)
open LibAccToLC (compF varSlots toSlots)
open LibAccTimedSlots (Slot)
open LibAccPrimeList (ModsOK)

variable {G : List Ty}

/-- a constant list of pairs. -/
def litP : List (Nat × Nat) -> Tm G (.list (.prod .nat .nat))
  | [] => .nil
  | (a, b) :: l => .cons (.pair (numT a) (numT b)) (litP l)

theorem den_litP (r : Env G) : forall l : List (Nat × Nat), den (litP l) r = l
  | [] => rfl
  | (a, b) :: l => by
    show (den (numT (H := G) a) r, den (numT (H := G) b) r) :: den (litP l) r = (a, b) :: l
    rw [den_numT, den_numT, den_litP r l]
    rfl

/-- a constant list of lists of pairs. -/
def litL : List (List (Nat × Nat)) -> Tm G (.list (.list (.prod .nat .nat)))
  | [] => .nil
  | l :: L => .cons (litP l) (litL L)

theorem den_litL (r : Env G) : forall L : List (List (Nat × Nat)), den (litL L) r = L
  | [] => rfl
  | l :: L => congr (congrArg List.cons (den_litP r l)) (den_litL r L)

/-- the certificates fac s, ..., fac (s + k - 1). -/
def facL (fac : Nat -> List (Nat × Nat)) : Nat -> Nat -> List (List (Nat × Nat))
  | _, 0 => []
  | s, k + 1 => fac s :: facL fac (s + 1) k

theorem facL_nth (fac : Nat -> List (Nat × Nat)) : forall (k s i : Nat), i + 1 <= k -> nthG [] (facL fac s k) i = fac (s + i)
  | 0, _, _, h => absurd h (Nat.not_succ_le_zero _)
  | _ + 1, _, 0, _ => rfl
  | k + 1, s, i + 1, h =>
    (nth_tail [] (fac s) (facL fac (s + 1) k) i).trans
      ((facL_nth fac k (s + 1) i (Nat.le_of_succ_le_succ h)).trans (congrArg fac (Nat.succ_add s i)))

/-- the fold of crOps over the bit code, with the constant certificate table. -/
def crT (R : Tm G .nat) (psL : Tm G (.list .nat)) (fac : Nat -> List (Nat × Nat)) (M : Nat) (bits : Tm G (.list .bool)) :
    Tm G crTy :=
  hdT (.pair .nil (.pair .nil .zero)) (runT (crOps R psL (litL (facL fac 0 (M + 1)))) (toksT bits) .nil)

/-- **the relative slots and output wire of compRF from the bit code.** -/
theorem den_crT (R : Tm G .nat) (psL : Tm G (.list .nat)) (fac : Nat -> List (Nat × Nat)) (M : Nat)
    (bits : Tm G (.list .bool)) (r : Env G) (f : AF) (hb : den bits r = encA f []) (hm : ModsOK (fun m => m <= M) f) :
    den (crT R psL fac M bits) r =
      encC (compRF (den R r) (den psL r) fac f).1 [(compRF (den R r) (den psL r) fac f).2] (dpA f) := by
  rw [crT, den_hd, den_runT, den_toks bits r f hb]
  refine (congrArg (fun L : List (Ty.D crTy) => lcase (den (Tm.pair (G := G) .nil (.pair .nil .zero)) r) (fun x _ => x) L)
    (run_tkA (alOf (crOps R psL (litL (facL fac 0 (M + 1)))) r) f [] [])).trans ?_
  have ht : forall m, m <= M -> nthG [] (den (litL (G := G) (facL fac 0 (M + 1))) r) m = fac m := fun m h =>
    (congrArg (fun L => nthG [] L m) (den_litL r _)).trans
      ((facL_nth fac (M + 1) 0 m (Nat.succ_le_succ h)).trans (congrArg fac (Nat.zero_add m)))
  exact sem_crA R psL (litL (facL fac 0 (M + 1))) r fac f (mods_mono _ _ ht f hm)

/-- placing one relative wire at the offset off. -/
def instWT (off : Tm G .nat) : Tm (wrTy :: G) (.prod .nat .bool) :=
  .ite (.snd (.var .z)) (.pair (addT (ren off (wk1 wrTy)) (.fst (.fst (.var .z)))) (.snd (.fst (.var .z)))) (.fst (.var .z))

theorem den_instWT (off : Tm G .nat) (r : Env G) (w : WR) : den (instWT off) (Env.cons w r) = instW (den off r) w := by
  have e : den (addT (ren off (wk1 wrTy)) (.fst (.fst (.var .z)))) (Env.cons w r) = Nat.add (den off r) w.1.1 := by
    rw [den_add]
    show Nat.add (den (ren off (wk1 wrTy)) (Env.cons w r)) w.1.1 = Nat.add (den off r) w.1.1
    exact congrArg (fun a : Nat => Nat.add a w.1.1) (den_wk1 wrTy off r w)
  show bite (den (Tm.pair (addT (ren off (wk1 wrTy)) (.fst (.fst (.var .z)))) (.snd (.fst (.var .z)))) (Env.cons w r))
    w.1 w.2 = bif w.2 then (Nat.add (den off r) w.1.1, w.1.2) else w.1
  cases w with
  | mk a b =>
    cases b with
    | true =>
      show (den (addT (ren off (wk1 wrTy)) (.fst (.fst (.var .z)))) (Env.cons ((a, true) : WR) r), a.2) = (Nat.add (den off r) a.1, a.2)
      rw [e]
      rfl
    | false => rfl

/-- placing one relative slot at the offset off. -/
def instST (off : Tm G .nat) : Tm (srTy :: G) slTy :=
  .pair (.fst (.var .z)) (.pair (.fst (.snd (.var .z))) (mapGT (instWT (ren off (wk1 srTy))) (.snd (.snd (.var .z)))))

theorem inst_list (off : Tm G .nat) (r : Env G) (x : Ty.D srTy) : forall l : List WR,
    mapL (fun w => den (instWT (ren off (wk1 srTy))) (Env.cons w (Env.cons x r))) l = l.map (instW (den off r))
  | [] => rfl
  | w :: l => by
    show den (instWT (ren off (wk1 srTy))) (Env.cons w (Env.cons x r)) ::
        mapL (fun w => den (instWT (ren off (wk1 srTy))) (Env.cons w (Env.cons x r))) l = instW (den off r) w :: l.map (instW (den off r))
    exact congr (congrArg List.cons ((den_instWT (ren off (wk1 srTy)) (Env.cons x r) w).trans
      (congrArg (fun o => instW o w) (den_wk1 srTy off r x)))) (inst_list off r x l)

theorem den_instST (off : Tm G .nat) (r : Env G) (s : SR) :
    den (instST off) (Env.cons (encSR s) r) = encSl (instS (den off r) s) :=
  congrArg (fun l => ((s.1, (encGK s.2.1, l)) : Ty.D slTy))
    ((den_mapGT _ _ _).trans (inst_list off r (encSR s) s.2.2))

/-- the n variable slots. -/
def varSlotsT (n : Tm G .nat) : Tm G (.list slTy) :=
  .natrec n .nil (appT (.var .z) (.cons (.pair .zero (.pair (.pair (numT 2) (.pair .zero .zero)) .nil)) .nil))

theorem vs_aux (r : Env G) : forall k : Nat,
    nrec ([] : Ty.D (.list slTy)) (fun i acc => den (appT (G := .list slTy :: .nat :: G) (.var .z)
      (.cons (.pair .zero (.pair (.pair (numT 2) (.pair .zero .zero)) .nil)) .nil)) (Env.cons acc (Env.cons i r))) k =
      mapL encSl (varSlots k)
  | 0 => rfl
  | k + 1 => by
    have e2 : den (G := .list slTy :: .nat :: G) (.cons (.pair .zero (.pair (.pair (numT 2) (.pair .zero .zero)) .nil)) .nil)
        (Env.cons (nrec ([] : Ty.D (.list slTy)) (fun i acc => den (appT (G := .list slTy :: .nat :: G) (.var .z)
          (.cons (.pair .zero (.pair (.pair (numT 2) (.pair .zero .zero)) .nil)) .nil)) (Env.cons acc (Env.cons i r))) k) (Env.cons k r)) =
        mapL encSl [((0 : Nat), (GK.passK, ([] : List (Nat × Bool))))] := by
      show [((0 : Nat), ((den (numT (H := .list slTy :: .nat :: G) 2) _, ((0 : Nat), (0 : Nat))), ([] : List (Nat × Bool))))] = _
      rw [den_numT]
      rfl
    show den (appT (G := .list slTy :: .nat :: G) (.var .z)
      (.cons (.pair .zero (.pair (.pair (numT 2) (.pair .zero .zero)) .nil)) .nil))
      (Env.cons (nrec ([] : Ty.D (.list slTy)) (fun i acc => den (appT (G := .list slTy :: .nat :: G) (.var .z)
      (.cons (.pair .zero (.pair (.pair (numT 2) (.pair .zero .zero)) .nil)) .nil)) (Env.cons acc (Env.cons i r))) k) (Env.cons k r)) = _
    exact (den_app _ _ _).trans ((congr (congrArg List.append (vs_aux r k)) e2).trans
      (Found.Pnp3146.map_app encSl (varSlots k) [((0 : Nat), (GK.passK, ([] : List (Nat × Bool))))]).symm)

theorem den_varSlotsT (n : Tm G .nat) (r : Env G) : den (varSlotsT n) r = mapL encSl (varSlots (den n r)) :=
  vs_aux r (den n r)

/-- **window 4's slot list toSlots n R ps fac f, by TL terms from the bit code of f.** -/
def toSlotsT (n R : Tm G .nat) (psL : Tm G (.list .nat)) (fac : Nat -> List (Nat × Nat)) (M : Nat)
    (bits : Tm G (.list .bool)) : Tm G (.list slTy) :=
  appT (varSlotsT n) (mapGT (instST n) (.fst (crT R psL fac M bits)))

theorem inst_map (n : Tm G .nat) (r : Env G) : forall S : List SR,
    mapL (fun x => den (instST n) (Env.cons x r)) (mapL encSR S) = mapL encSl (S.map (instS (den n r)))
  | [] => rfl
  | s :: S => congr (congrArg List.cons (den_instST n r s)) (inst_map n r S)

theorem den_toSlotsT (n R : Tm G .nat) (psL : Tm G (.list .nat)) (fac : Nat -> List (Nat × Nat)) (M : Nat)
    (bits : Tm G (.list .bool)) (r : Env G) (f : AF) (hb : den bits r = encA f []) (hm : ModsOK (fun m => m <= M) f) :
    den (toSlotsT n R psL fac M bits) r = mapL encSl (toSlots (den n r) (den R r) (den psL r) fac f) := by
  have e1 : den (mapGT (instST n) (.fst (crT R psL fac M bits))) r =
      mapL encSl ((compF (den R r) (den psL r) fac f (den n r)).1) :=
    (den_mapGT _ _ _).trans ((congrArg (fun v : Ty.D crTy => mapL (fun x => den (instST n) (Env.cons x r)) v.1)
      (den_crT R psL fac M bits r f hb hm)).trans ((inst_map n r _).trans
        (congrArg (fun p : List Slot × (Nat × Bool) => mapL encSl p.1)
          (compF_inst (den R r) (den psL r) fac f (den n r)).symm)))
  refine (den_app _ _ _).trans ?_
  rw [den_varSlotsT, e1]
  exact (Found.Pnp3146.map_app encSl _ _).symm

end Found.Pnp3338

#print axioms Found.Pnp3338.den_litP
#print axioms Found.Pnp3338.den_litL
#print axioms Found.Pnp3338.facL_nth
#print axioms Found.Pnp3338.den_crT
#print axioms Found.Pnp3338.den_instWT
#print axioms Found.Pnp3338.inst_list
#print axioms Found.Pnp3338.den_instST
#print axioms Found.Pnp3338.vs_aux
#print axioms Found.Pnp3338.den_varSlotsT
#print axioms Found.Pnp3338.inst_map
#print axioms Found.Pnp3338.den_toSlotsT

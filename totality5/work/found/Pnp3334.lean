/-
  T330 piece 3334. found/Pnp3334 -- chain 3, step C3-7 s4 (18t-11h-13): the parts of the relative slot compiler
  compRF (Pnp3332) as TL terms.
  A relative wire WR = ((index, negated), relative) is the TL type wrTy and a relative slot SR the type srTy, with the
  gate kind coded by encGK (Pnp3304) (encSR). The index of a prime in a list (idxT, den_idxT = idxOf), moving a
  relative wire or slot by k (shWT, shST), negating a wire (negWT), the wire list pwiresR s c (pwiresRT, built by
  appending at the end: pw_snoc) and the piece slots piecesR R ps h W ks of one MOD gate (piecesRT) are TL terms whose
  meaning is the definition of Pnp3332.
    * wrTy, srTy, encSR, mapL_lm, idxT, den_idxT, shWT, den_shWT, shST, den_shST, negWT, den_negWT, pw_snoc,
      pwiresRT, den_pwiresRT, piecesRT, den_piecesRT.
  CIC dependence: none.
-/
import found.Pnp3332
import found.Pnp3310
namespace Found.Pnp3334
set_option autoImplicit false
open Found.Pnp2968
open Found.Pnp2987 (ren den_ren wk1 agree_wk1 den_wk1)
open Found.Pnp2986 (addT den_add subT den_sub beqT den_beq notT den_not)
open Found.Pnp2989 (appT den_app)
open Found.Pnp3048 (mulT den_mulT)
open Found.Pnp3046 (numT den_numT)
open Found.Pnp3150 (mapGT den_mapGT)
open Found.Pnp3304 (gkTy encGK wk3 agree_wk3)
open Found.Pnp3306 (wk2 agree_wk2)
open Found.Pnp3332 (WR SR shW shS piecesR pwiresR)
open LibAccFqRounds (mapL)
open LibAccPrimeList (idxOf)
open LibAccToLC (tPiece)

abbrev wrTy : Ty := .prod (.prod .nat .bool) .bool
abbrev srTy : Ty := .prod .nat (.prod gkTy (.list wrTy))

def encSR (s : SR) : Ty.D srTy := (s.1, (encGK s.2.1, s.2.2))

/-- LibAccFqRounds.mapL is List.map. -/
theorem mapL_lm {A B : Type} (f : A -> B) : forall l : List A, mapL f l = l.map f
  | [] => rfl
  | a :: l => congrArg (List.cons (f a)) (mapL_lm f l)

variable {G : List Ty}

/-- the index of k in the list ps (its length if absent). -/
def idxT (k : Tm G .nat) (ps : Tm G (.list .nat)) : Tm G .nat :=
  .listrec ps .zero (.ite (beqT (ren k (wk3 (a := .nat) (b := .nat) (c := .list .nat))) (.var (.s .z))) .zero (.succ (.var .z)))

theorem den_idxT (k : Tm G .nat) (ps : Tm G (.list .nat)) (r : Env G) : den (idxT k ps) r = idxOf (den k r) (den ps r) := by
  show lrec (0 : Nat) (fun a tl acc => den (G := .nat :: .nat :: .list .nat :: G)
    (.ite (beqT (ren k (wk3 (a := .nat) (b := .nat) (c := .list .nat))) (.var (.s .z))) .zero (.succ (.var .z)))
      (Env.cons acc (Env.cons a (Env.cons tl r)))) (den ps r) = _
  generalize den ps r = l
  induction l with
  | nil => rfl
  | cons b l ih =>
    show bite (0 : Nat) (Nat.succ (lrec (0 : Nat) _ l)) (den (beqT (ren k (wk3 (a := .nat) (b := .nat) (c := .list .nat))) (.var (.s .z)))
      (Env.cons (lrec (0 : Nat) _ l) (Env.cons b (Env.cons l r)))) = _
    rw [den_beq, den_ren k _ r _ (agree_wk3 (a := .nat) (b := .nat) (c := .list .nat) r _ b l), ih]
    show _ = (match Nat.beq (den k r) b with | true => 0 | false => idxOf (den k r) l + 1)
    show bite (0 : Nat) (Nat.succ (idxOf (den k r) l)) (Nat.beq (den k r) b) = _
    cases Nat.beq (den k r) b <;> rfl

/-- move a relative wire by k. -/
def shWT (k : Tm G .nat) (w : Tm G wrTy) : Tm G wrTy :=
  .ite (.snd w) (.pair (.pair (addT k (.fst (.fst w))) (.snd (.fst w))) .tt) w

theorem den_shWT (k : Tm G .nat) (w : Tm G wrTy) (r : Env G) : den (shWT k w) r = shW (den k r) (den w r) := by
  show bite ((den (addT k (.fst (.fst w))) r, (den w r).1.2), true) (den w r) (den w r).2 = _
  rw [den_add]
  show bite ((Nat.add (den k r) (den w r).1.1, (den w r).1.2), true) (den w r) (den w r).2 = _
  generalize den w r = v
  obtain ⟨⟨i, b⟩, t⟩ := v
  cases t <;> rfl

/-- move a relative slot by k. -/
def shST (k : Tm G .nat) (s : Tm G srTy) : Tm G srTy :=
  .pair (.fst s) (.pair (.fst (.snd s)) (mapGT (shWT (ren k (wk1 wrTy)) (.var .z)) (.snd (.snd s))))

theorem den_shST (k : Tm G .nat) (s : Tm G srTy) (r : Env G) (s0 : SR) (h : den s r = encSR s0) :
    den (shST k s) r = encSR (shS (den k r) s0) := by
  show ((den s r).1, ((den s r).2.1, den (mapGT (shWT (ren k (wk1 wrTy)) (.var .z)) (.snd (.snd s))) r)) = _
  rw [den_mapGT]
  show ((den s r).1, ((den s r).2.1, mapL (fun x => den (shWT (ren k (wk1 wrTy)) (.var .z)) (Env.cons x r)) (den s r).2.2)) = _
  rw [h]
  show (s0.1, (encGK s0.2.1, mapL _ s0.2.2)) = (s0.1, (encGK s0.2.1, s0.2.2.map (shW (den k r))))
  exact congrArg (fun ws => (s0.1, (encGK s0.2.1, ws))) ((mapL_lm _ _).trans
    (Found.Pnp563.map_congr' _ _ (fun x => (den_shWT _ _ _).trans (congrArg (fun a => shW a x) (den_wk1 wrTy k r x))) s0.2.2))

/-- negate a wire. -/
def negWT (w : Tm G wrTy) : Tm G wrTy := .pair (.pair (.fst (.fst w)) (notT (.snd (.fst w)))) (.snd w)

theorem den_negWT (w : Tm G wrTy) (r : Env G) :
    den (negWT w) r = (((den w r).1.1, !(den w r).1.2), (den w r).2) := by
  show ((((den w r).1.1, den (notT (.snd (.fst w))) r), (den w r).2) : Ty.D wrTy) = _
  rw [den_not]
  rfl

theorem pw_snoc : forall (c s : Nat), pwiresR s (c + 1) = pwiresR s c ++ [((s + c, false), true)]
  | 0, _ => rfl
  | c + 1, s => congrArg (List.cons ((s, false), true))
      ((pw_snoc c (s + 1)).trans (congrArg (fun t => pwiresR (s + 1) c ++ [((t, false), true)]) (Nat.succ_add s c)))

/-- the wires to the slots s, s + 1, ..., s + c - 1 (relative). -/
def pwiresRT (s c : Tm G .nat) : Tm G (.list wrTy) :=
  .natrec c .nil (appT (.var .z) (.cons (.pair (.pair (addT (ren s (wk2 (a := .list wrTy) (b := .nat))) (.var (.s .z))) .ff) .tt) .nil))

theorem den_pwiresRT (s c : Tm G .nat) (r : Env G) : den (pwiresRT s c) r = pwiresR (den s r) (den c r) := by
  show nrec [] (fun i acc => den (G := .list wrTy :: .nat :: G)
    (appT (.var .z) (.cons (.pair (.pair (addT (ren s (wk2 (a := .list wrTy) (b := .nat))) (.var (.s .z))) .ff) .tt) .nil))
      (Env.cons acc (Env.cons i r))) (den c r) = _
  generalize den c r = n
  induction n with
  | zero => rfl
  | succ n ih =>
    refine (den_app _ _ _).trans ?_
    refine (congr (congrArg List.append ih) (congrArg (fun a : Nat => ([((a, false), true)] : List WR))
      ((den_add _ _ _).trans (congrArg (fun a => Nat.add a n)
        (den_ren s _ r _ (agree_wk2 (a := .list wrTy) (b := .nat) r _ n)))))).trans ?_
    exact (pw_snoc n (den s r)).symm

/-- one piece slot. -/
def pieceT (R h : Tm G .nat) (psL : Tm G (.list .nat)) (W : Tm G (.list wrTy)) : Tm (.prod .nat .nat :: G) srTy :=
  .pair (addT (mulT (.succ (ren R (wk1 _))) (subT (ren h (wk1 _)) (numT 1))) (.succ (idxT (.fst (.var .z)) (ren psL (wk1 _)))))
    (.pair (.pair (numT 3) (.pair (.succ (.fst (.var .z))) (.snd (.var .z)))) (ren W (wk1 _)))

/-- the piece slots of one MOD gate. -/
def piecesRT (R h : Tm G .nat) (psL : Tm G (.list .nat)) (W : Tm G (.list wrTy)) (ks : Tm G (.list (.prod .nat .nat))) :
    Tm G (.list srTy) :=
  mapGT (pieceT R h psL W) ks

theorem den_piecesRT (R h : Tm G .nat) (psL : Tm G (.list .nat)) (W : Tm G (.list wrTy)) (ks : Tm G (.list (.prod .nat .nat)))
    (r : Env G) : den (piecesRT R h psL W ks) r =
      mapL encSR (piecesR (den R r) (den psL r) (den h r) (den W r) (den ks r)) := by
  refine (den_mapGT _ ks r).trans ?_
  generalize den ks r = l
  induction l with
  | nil => rfl
  | cons ke l ih =>
    refine congr (congrArg List.cons ?_) ih
    show (den (addT (mulT (.succ (ren R (wk1 _))) (subT (ren h (wk1 _)) (numT 1))) (.succ (idxT (.fst (.var .z)) (ren psL (wk1 _)))))
      (Env.cons ke r), ((den (numT 3) (Env.cons ke r), (Nat.succ ke.1, ke.2)), den (ren W (wk1 _)) (Env.cons ke r))) = _
    have e1 : den (ren R (wk1 (.prod .nat .nat))) (Env.cons ke r) = den R r := den_wk1 _ R r ke
    have e2 : den (ren h (wk1 (.prod .nat .nat))) (Env.cons ke r) = den h r := den_wk1 _ h r ke
    have e3 : den (ren psL (wk1 (.prod .nat .nat))) (Env.cons ke r) = den psL r := den_wk1 _ psL r ke
    have e4 : den (ren W (wk1 (.prod .nat .nat))) (Env.cons ke r) = den W r := den_wk1 _ W r ke
    have e5 : den (idxT (.fst (.var .z)) (ren psL (wk1 (.prod .nat .nat)))) (Env.cons ke r) = idxOf ke.1 (den psL r) :=
      (den_idxT _ _ _).trans (congrArg (idxOf ke.1) e3)
    rw [den_add, den_mulT, den_sub, den_numT, den_numT]
    show _ = ((Nat.add (Nat.mul (Nat.succ (den R r)) (Nat.sub (den h r) 1)) (Nat.succ (idxOf ke.1 (den psL r))),
      ((((3 : Nat), (Nat.succ ke.1, ke.2)) : Ty.D gkTy), den W r)) : Ty.D srTy)
    exact congr (congrArg Prod.mk (congr (congrArg Nat.add (congr (congrArg Nat.mul (congrArg Nat.succ e1))
      (congrArg (fun a => Nat.sub a 1) e2))) (congrArg Nat.succ e5)))
      (congrArg (fun w => ((((3 : Nat), (Nat.succ ke.1, ke.2)) : Ty.D gkTy), w)) e4)

end Found.Pnp3334

#print axioms Found.Pnp3334.mapL_lm
#print axioms Found.Pnp3334.den_idxT
#print axioms Found.Pnp3334.den_shWT
#print axioms Found.Pnp3334.den_shST
#print axioms Found.Pnp3334.den_negWT
#print axioms Found.Pnp3334.pw_snoc
#print axioms Found.Pnp3334.den_pwiresRT
#print axioms Found.Pnp3334.den_piecesRT

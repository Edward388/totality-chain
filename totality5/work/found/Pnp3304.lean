/-
  T330 piece 3304. found/Pnp3304 -- chain 3, step C3-7 s4 (18t-11b): window 4's layer of timed slots layerOf S l
  (AccTimedSlots) as a TL term on codes. A gate kind is coded as a triple (tag, p, e) (encGK), a gate as its kind code
  with its input wires (encLG) and a slot as its time with its gate code (encSl). gateAtT keeps the slot's gate when its
  time is l and otherwise puts a pass gate reading wire k (den_gateAtT). layerT runs over the slots from the right and
  gives the slot with a tail of length t the wire N - (t + 1), N the number of slots; that is the left-to-right index
  used by layerAux (lay_aux, with sub_ss and sub_succ_add; sub_self' of Pnp1704, map_len of Pnp3088), so the meaning of layerT is the coded layerOf (den_layerT).
    * gkTy, lgTy, slTy, encGK, encLG, encSl, sub_ss, sub_succ_add, gateAtT, den_gateAtT, stepF, lay_aux,
      wk3, agree_wk3, den_layerT.
  CIC dependence: none.
-/
import found.Pnp2987
import found.Pnp2989
import found.Pnp2986
import lib.acc.AccTimedSlots
import found.Pnp1704
import found.Pnp3088
namespace Found.Pnp3304
set_option autoImplicit false
open Found.Pnp2968
open Found.Pnp2986 (beqT den_beq subT den_sub)
open Found.Pnp2987 (Rn ren den_ren Agree lrec_congr)
open Found.Pnp2989 (lenT den_len)
open LibAccLayerC (GK LG)
open LibAccTimedSlots (Slot gateAt layerAux layerOf)
open Found.Pnp1704 (sub_self')
open Found.Pnp3088 (map_len)

def gkTy : Ty := .prod .nat (.prod .nat .nat)
def lgTy : Ty := .prod gkTy (.list (.prod .nat .bool))
def slTy : Ty := .prod .nat lgTy

def encGK : GK -> Ty.D gkTy
  | .andK => ((0 : Nat), ((0 : Nat), (0 : Nat)))
  | .orK => ((1 : Nat), ((0 : Nat), (0 : Nat)))
  | .passK => ((2 : Nat), ((0 : Nat), (0 : Nat)))
  | .modK p e => ((3 : Nat), (p, e))

def encLG (g : LG) : Ty.D lgTy := (encGK g.1, g.2)
def encSl (s : Slot) : Ty.D slTy := (s.1, encLG s.2)

theorem sub_ss : forall a b : Nat, (a + 1) - (b + 1) = a - b
  | _, 0 => rfl
  | a, b + 1 => by
    show Nat.pred ((a + 1) - (b + 1)) = Nat.pred (a - b)
    rw [sub_ss a b]

theorem sub_succ_add : forall (N t : Nat), t + 1 <= N -> N - (t + 1) + 1 = N - t
  | 0, t, h => absurd h (Nat.not_succ_le_zero t)
  | _ + 1, 0, _ => rfl
  | N + 1, t + 1, h => by
    rw [sub_ss N (t + 1), sub_ss N t]
    exact sub_succ_add N t (Nat.le_of_succ_le_succ h)

variable {G : List Ty}

def passT : Tm G gkTy := .pair (.succ (.succ .zero)) (.pair .zero .zero)

/-- the gate of a slot at layer l, a pass gate reading wire k otherwise. -/
def gateAtT (l k : Tm G .nat) (s : Tm G slTy) : Tm G lgTy :=
  .ite (beqT (.fst s) l) (.snd s) (.pair passT (.cons (.pair k .ff) .nil))

theorem den_gateAtT (l k : Tm G .nat) (s : Tm G slTy) (r : Env G) (s0 : Slot) (hs : den s r = encSl s0) :
    den (gateAtT l k s) r = encLG (gateAt (den l r) (den k r) s0) := by
  show bite (den s r).2 (encLG (GK.passK, [(den k r, false)])) (den (beqT (.fst s) l) r) = _
  rw [den_beq]
  show bite (den s r).2 (encLG (GK.passK, [(den k r, false)])) (Nat.beq (den s r).1 (den l r)) = _
  rw [hs]
  show bite (encLG s0.2) (encLG (GK.passK, [(den k r, false)])) (Nat.beq s0.1 (den l r)) =
    encLG (match Nat.beq s0.1 (den l r) with | true => s0.2 | false => (GK.passK, [(den k r, false)]))
  cases Nat.beq s0.1 (den l r) <;> rfl

/-- the step of the right-to-left run over the slot codes. -/
def stepF (l N : Nat) (a : Ty.D slTy) (tl : List (Ty.D slTy)) (acc : List (Ty.D lgTy)) : List (Ty.D lgTy) :=
  bite a.2 (encLG (GK.passK, [(N - (tl.length + 1), false)])) (Nat.beq a.1 l) :: acc

theorem lay_aux (l N : Nat) : forall S0 : List Slot, S0.length <= N ->
    lrec [] (stepF l N) (S0.map encSl) = (layerAux l (N - S0.length) S0).map encLG
  | [], _ => rfl
  | s :: S0, h => by
    show stepF l N (encSl s) (S0.map encSl) (lrec [] (stepF l N) (S0.map encSl)) =
      encLG (gateAt l (N - (S0.length + 1)) s) :: (layerAux l (N - (S0.length + 1) + 1) S0).map encLG
    rw [lay_aux l N S0 (Nat.le_of_succ_le h), sub_succ_add N S0.length h]
    show bite (encLG s.2) (encLG (GK.passK, [(N - ((S0.map encSl).length + 1), false)])) (Nat.beq s.1 l) :: _ = _
    rw [map_len encSl S0]
    show _ = encLG (match Nat.beq s.1 l with | true => s.2 | false => (GK.passK, [(N - (S0.length + 1), false)])) :: _
    cases Nat.beq s.1 l <;> rfl

def wk3 {a b c : Ty} : Rn G (a :: b :: c :: G) := fun v => .s (.s (.s v))

theorem agree_wk3 {a b c : Ty} (r : Env G) (x : Ty.D a) (y : Ty.D b) (z : Ty.D c) :
    Agree (wk3 (a := a) (b := b) (c := c)) r (Env.cons x (Env.cons y (Env.cons z r))) := fun _ _ => rfl

/-- **window 4's layer of timed slots as a TL term.** -/
def layerT (S : Tm G (.list slTy)) (l : Tm G .nat) : Tm G (.list lgTy) :=
  .listrec S .nil
    (.cons (gateAtT (ren l wk3) (subT (lenT (ren S wk3)) (.succ (lenT (.var (.s (.s .z)))))) (.var (.s .z))) (.var .z))

theorem den_layerT (S : Tm G (.list slTy)) (l : Tm G .nat) (r : Env G) (S0 : List Slot) (hS : den S r = S0.map encSl) :
    den (layerT S l) r = (layerOf S0 (den l r)).map encLG := by
  have hstep : forall (a : Ty.D slTy) (tl : Ty.D (.list slTy)) (acc : Ty.D (.list lgTy)),
      den (.cons (gateAtT (ren l wk3) (subT (lenT (ren S wk3)) (.succ (lenT (.var (.s (.s .z)))))) (.var (.s .z))) (.var .z))
        (Env.cons acc (Env.cons a (Env.cons tl r))) = stepF (den l r) (S0.length) a tl acc := by
    intro a tl acc
    have eS : den (ren S wk3) (Env.cons acc (Env.cons a (Env.cons tl r))) = den S r :=
      den_ren S wk3 r _ (agree_wk3 r acc a tl)
    have eL : den (ren l wk3) (Env.cons acc (Env.cons a (Env.cons tl r))) = den l r :=
      den_ren l wk3 r _ (agree_wk3 r acc a tl)
    have hk : den (subT (lenT (ren S wk3)) (.succ (lenT (.var (.s (.s .z)))))) (Env.cons acc (Env.cons a (Env.cons tl r))) =
        Nat.sub S0.length (Nat.succ (List.length tl)) :=
      (den_sub _ _ _).trans (congr (congrArg Nat.sub ((den_len _ _).trans ((congrArg List.length (eS.trans hS)).trans (map_len encSl S0))))
        (congrArg Nat.succ (den_len _ _)))
    have hb : den (beqT (.fst (.var (.s .z))) (ren l wk3)) (Env.cons acc (Env.cons a (Env.cons tl r))) =
        Nat.beq a.1 (den l r) := (den_beq _ _ _).trans (congrArg (Nat.beq _) eL)
    exact congr (congrArg (fun (k : Nat) (b : Bool) => bite a.2 (encLG (GK.passK, [(k, false)])) b :: acc) hk) hb
  show lrec [] _ (den S r) = _
  refine (lrec_congr [] _ (stepF (den l r) S0.length) hstep (den S r)).trans ?_
  rw [hS, lay_aux (den l r) S0.length S0 (Nat.le_refl _), sub_self']
  rfl

end Found.Pnp3304

#print axioms Found.Pnp3304.sub_ss
#print axioms Found.Pnp3304.sub_succ_add
#print axioms Found.Pnp3304.den_gateAtT
#print axioms Found.Pnp3304.lay_aux
#print axioms Found.Pnp3304.agree_wk3
#print axioms Found.Pnp3304.den_layerT

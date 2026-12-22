/-
  T330 piece 2488. found/Pnp2488 -- W37 tool (z), step 7: restricted bottom gates as exact atoms.
  Walls avoided: W46 (exact), bottom layer of W43.
  jrep V f is the Shannon-expansion list of Pnp2484 written as data: for f depending only on V (all below n), it
  represents emb o f with at most 4^|V| characters (jrep_len, jrep_ok). gateAF k L is the bottom AND (k = true) or OR
  (k = false) of the literals L; sg rs substitutes for each variable its value under the pair restriction rs (a constant
  or a new variable). The restricted atom list atomR rs k L is the junta list over the new variables Vl of the alive
  read pairs when the gate is alive, and one constant character when it is dead; it represents the restricted gate
  exactly over the dbl (alive rs) new variables (atomR_ok), and its length is at most 4^(q+q) when the gate is killed or
  reads fewer than q alive pairs (atomR_len).
    * jrep, jrep_len, jrep_ok, litAF, gateL, gateAF, ev_lit, ev_gateL, gv, ev_gateAF, sg, ev_sg, ev_res, Ak, Vl_lt,
      atomR, atomR_ok, pow_mono4, atomR_len.
  CIC dependence: none.
-/
import found.Pnp2487
import lib.acc.AccCompose
import lib.Semi
namespace Found.Pnp2488
set_option autoImplicit false
open Found.Pnp815 (AF AFL evA allA anyA)
open Found.Pnp2466
open Found.Pnp2466.Z3
open Found.Pnp2468 (chiF emb pm ind chiF_ind)
open Found.Pnp2469 (E sumF scale sumF_app sumF_scale sumF_mulP len_scale chiE)
open Found.Pnp2467 (mulP len_mulP len_app)
open Found.Pnp2475 (dbl)
open Found.Pnp2478 (tv)
open Found.Pnp2482 (tau alive)
open Found.Pnp2483 (RR)
open Found.Pnp2485 (shT nd atN)
open Found.Pnp2484 (updv upd_self upd_same emb_cond emb_c z_one)
open Found.Pnp2487 (Lt vr lv andL orL Tl Aand Aor atR alB Vl len_Vl dep_and dep_or dead_and dead_or)
open LibAccMcsp (Mem mapB)

/-- The Shannon-expansion list, as data. -/
def jrep : List Nat -> ((Nat -> Bool) -> Bool) -> List (Prod Z3 (Nat -> Bool))
  | [], f => [(emb (f (fun _ => false)), E)]
  | v :: V, f => scale a2 (jrep V (fun y => f (updv y v true))) ++
      (mulP (a1, ind v) (jrep V (fun y => f (updv y v true))) ++
      (scale a2 (jrep V (fun y => f (updv y v false))) ++ mulP (a2, ind v) (jrep V (fun y => f (updv y v false)))))

theorem jrep_len : forall (V : List Nat) (f : (Nat -> Bool) -> Bool), (jrep V f).length <= 4 ^ V.length
  | [], _ => Nat.le_refl 1
  | v :: V, f => by
    show (scale a2 (jrep V _) ++ (mulP (a1, ind v) (jrep V _) ++ (scale a2 (jrep V _) ++ mulP (a2, ind v) (jrep V _)))).length
      <= 4 ^ V.length * 4
    rw [len_app, len_app, len_app, len_scale, len_mulP, len_scale, len_mulP]
    have l1 := jrep_len V (fun y => f (updv y v true))
    have l0 := jrep_len V (fun y => f (updv y v false))
    have e4 : 4 ^ V.length * 4 = 4 ^ V.length + (4 ^ V.length + (4 ^ V.length + 4 ^ V.length)) := by
      generalize 4 ^ V.length = a; lib_nat
    rw [e4]
    exact Nat.add_le_add l1 (Nat.add_le_add l1 (Nat.add_le_add l0 l0))

theorem jrep_ok (n : Nat) : forall (V : List Nat) (f : (Nat -> Bool) -> Bool), (forall v, Mem v V -> v < n) ->
    (forall y y' : Nat -> Bool, (forall v, Mem v V -> y v = y' v) -> f y = f y') ->
    forall y, emb (f y) = sumF n (jrep V f) y
  | [], f, _, hf, y => by
    show emb (f y) = zadd (zmul (emb (f (fun _ => false))) (chiF n E y)) a0
    rw [chiE, z_one, Found.Pnp2469.z_add0, hf y (fun _ => false) (fun v hv => nomatch hv)]
  | v :: V, f, hn, hf, y => by
    have hv : v < n := hn v (Or.inl rfl)
    have hV : forall u, Mem u V -> u < n := fun u hu => hn u (Or.inr hu)
    have d1 : forall y y' : Nat -> Bool, (forall u, Mem u V -> y u = y' u) -> f (updv y v true) = f (updv y' v true) :=
      fun y y' h => hf _ _ (fun u hu => match hu with
        | Or.inl e => by rw [e, upd_self, upd_self]
        | Or.inr hu' => by
          show cond (Nat.beq u v) true (y u) = cond (Nat.beq u v) true (y' u)
          rw [h u hu'])
    have d0 : forall y y' : Nat -> Bool, (forall u, Mem u V -> y u = y' u) -> f (updv y v false) = f (updv y' v false) :=
      fun y y' h => hf _ _ (fun u hu => match hu with
        | Or.inl e => by rw [e, upd_self, upd_self]
        | Or.inr hu' => by
          show cond (Nat.beq u v) false (y u) = cond (Nat.beq u v) false (y' u)
          rw [h u hu'])
    have h1 := jrep_ok n V (fun y => f (updv y v true)) hV d1 y
    have h0 := jrep_ok n V (fun y => f (updv y v false)) hV d0 y
    have hy : f y = cond (y v) (f (updv y v true)) (f (updv y v false)) := by
      have q : f y = f (updv y v (y v)) := hf _ _ (fun u _ => (upd_same y v u).symm)
      rw [q]; cases y v <;> rfl
    show emb (f y) = sumF n (scale a2 (jrep V _) ++ (mulP (a1, ind v) (jrep V _) ++
      (scale a2 (jrep V _) ++ mulP (a2, ind v) (jrep V _)))) y
    rw [hy, sumF_app, sumF_app, sumF_app, sumF_scale, sumF_mulP, sumF_scale, sumF_mulP, ← h1, ← h0,
      chiF_ind n v y hv, emb_c]
    generalize emb (f (updv y v true)) = u
    generalize emb (f (updv y v false)) = w
    cases y v <;> cases u <;> cases w <;> rfl

def litAF (l : Lt) : AF := cond l.1 (.var (vr l.2.1 l.2.2)) (.neg (.var (vr l.2.1 l.2.2)))

def gateL : List Lt -> AFL
  | [] => .nil
  | l :: L => .cons (litAF l) (gateL L)

def gateAF (k : Bool) (L : List Lt) : AF := cond k (.andG (gateL L)) (.orG (gateL L))

theorem ev_lit (x : Nat -> Bool) (l : Lt) : evA x (litAF l) = lv x l := by
  show evA x (cond l.1 _ _) = cond l.1 _ _
  cases l.1 <;> rfl

theorem ev_gateL (x : Nat -> Bool) : forall L : List Lt, allA x (gateL L) = andL x L /\ anyA x (gateL L) = orL x L
  | [] => ⟨rfl, rfl⟩
  | l :: L => by
    have ih := ev_gateL x L
    refine ⟨?_, ?_⟩
    · show (evA x (litAF l) && allA x (gateL L)) = (lv x l && andL x L); rw [ev_lit, ih.1]
    · show (evA x (litAF l) || anyA x (gateL L)) = (lv x l || orL x L); rw [ev_lit, ih.2]

def gv (k : Bool) (L : List Lt) (x : Nat -> Bool) : Bool := cond k (andL x L) (orL x L)

theorem ev_gateAF (x : Nat -> Bool) (k : Bool) (L : List Lt) : evA x (gateAF k L) = gv k L x := by
  cases k
  · exact (ev_gateL x L).2
  · exact (ev_gateL x L).1

/-- The substitution of a pair restriction. -/
def sg (rs : RR) (i : Nat) : AF :=
  match tau rs i with
  | Sum.inl b => cond b (.andG .nil) (.orG .nil)
  | Sum.inr k => .var k

theorem ev_sg (rs : RR) (y : Nat -> Bool) (i : Nat) : evA y (sg rs i) = tv y (tau rs i) := by
  show evA y (match tau rs i with | Sum.inl b => cond b (.andG .nil) (.orG .nil) | Sum.inr k => .var k) = _
  cases tau rs i with
  | inl b => cases b <;> rfl
  | inr k => rfl

theorem ev_res (rs : RR) (y : Nat -> Bool) (a : AF) :
    evA y (LibAccCompose.substA (sg rs) a) = evA (fun i => tv y (tau rs i)) a := by
  rw [LibAccCompose.ev_sub]
  exact LibAccCompose.ev_congr _ _ (fun i => ev_sg rs y i) a

def Ak (k : Bool) (L : List Lt) : Nat -> Prod Bool Bool -> Bool := cond k (Aand L) (Aor L)

theorem Vl_lt : forall (rs : RR) (T : Nat -> Bool) (k : Nat), Mem k (Vl T rs) -> k < dbl (alive rs)
  | [], _, _, h => nomatch h
  | none :: rs, T, k, h => by
    show k < dbl (alive rs) + 2
    match Found.Pnp2483.mem_app k _ _ h with
    | Or.inl h1 =>
      revert h1
      cases T 0
      · intro h1; exact nomatch h1
      · intro h1
        match h1 with
        | Or.inl e => rw [e]; exact Nat.lt_of_lt_of_le (Nat.succ_pos 1) (Nat.le_add_left 2 _)
        | Or.inr (Or.inl e) => rw [e]; exact Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) (Nat.le_add_left 2 _)
        | Or.inr (Or.inr h2) => exact nomatch h2
    | Or.inr h2 =>
      match Found.Pnp2483.mem_map_inv _ k _ h2 with
      | ⟨k0, hk0, e⟩ => rw [e]; exact Nat.add_lt_add_right (Vl_lt rs (shT T) k0 hk0) 2
  | some _ :: rs, T, k, h => Vl_lt rs (shT T) k h

/-- The restricted atom list. -/
def atomR (rs : RR) (k : Bool) (L : List Lt) : List (Prod Z3 (Nat -> Bool)) :=
  cond (nd (Ak k L) rs) (jrep (Vl (Tl L) rs) (fun y => gv k L (fun i => tv y (tau rs i)))) [(emb (!k), E)]

/-- **The restricted atom list represents the restricted gate.** -/
theorem atomR_ok (rs : RR) (k : Bool) (L : List Lt) (y : Nat -> Bool) :
    emb (evA y (LibAccCompose.substA (sg rs) (gateAF k L))) = sumF (dbl (alive rs)) (atomR rs k L) y := by
  rw [ev_res, ev_gateAF]
  unfold atomR
  cases e : nd (Ak k L) rs with
  | true =>
    show emb (gv k L (fun i => tv y (tau rs i))) =
      sumF (dbl (alive rs)) (cond true (jrep (Vl (Tl L) rs) (fun y => gv k L (fun i => tv y (tau rs i)))) _) y
    apply jrep_ok (dbl (alive rs)) (Vl (Tl L) rs) (fun y => gv k L (fun i => tv y (tau rs i)))
      (fun v hv => Vl_lt rs (Tl L) v hv)
    intro y1 y2 h
    cases k
    · exact dep_or rs L y1 y2 h L (fun _ hl => hl)
    · exact dep_and rs L y1 y2 h L (fun _ hl => hl)
  | false =>
    show emb (gv k L (fun i => tv y (tau rs i))) = zadd (zmul (emb (!k)) (chiF (dbl (alive rs)) E y)) a0
    rw [chiE, z_one, Found.Pnp2469.z_add0]
    cases k
    · show emb (orL _ L) = emb true; rw [dead_or rs L e y]
    · show emb (andL _ L) = emb false; rw [dead_and rs L e y]

theorem pow_mono4 (a b : Nat) (h : a <= b) : 4 ^ a <= 4 ^ b := Nat.pow_le_pow_right (Nat.succ_pos 3) h

/-- **The restricted atom is short when the gate is killed or narrow.** -/
theorem atomR_len (rs : RR) (k : Bool) (L : List Lt) (q : Nat)
    (hb : (nd (Ak k L) rs && Nat.ble q (atN (Tl L) rs)) = false) : (atomR rs k L).length <= 4 ^ (q + q) := by
  unfold atomR
  cases e : nd (Ak k L) rs with
  | false =>
    show ([(emb (!k), E)] : List (Prod Z3 (Nat -> Bool))).length <= _
    exact pow_mono4 0 (q + q) (Nat.zero_le _)
  | true =>
    rw [e] at hb
    have hq : atN (Tl L) rs < q := by
      cases Nat.lt_or_ge (atN (Tl L) rs) q with
      | inl h => exact h
      | inr h => rw [Nat.ble_eq_true_of_le h] at hb; exact Bool.noConfusion hb
    show (cond true (jrep (Vl (Tl L) rs) _) _).length <= _
    apply Nat.le_trans (jrep_len _ _)
    rw [len_Vl]
    exact pow_mono4 _ _ (Nat.add_le_add (Nat.le_of_lt hq) (Nat.le_of_lt hq))

end Found.Pnp2488

#print axioms Found.Pnp2488.jrep_len
#print axioms Found.Pnp2488.jrep_ok
#print axioms Found.Pnp2488.ev_lit
#print axioms Found.Pnp2488.ev_gateL
#print axioms Found.Pnp2488.ev_gateAF
#print axioms Found.Pnp2488.ev_sg
#print axioms Found.Pnp2488.ev_res
#print axioms Found.Pnp2488.Vl_lt
#print axioms Found.Pnp2488.atomR_ok
#print axioms Found.Pnp2488.pow_mono4
#print axioms Found.Pnp2488.atomR_len

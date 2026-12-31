/-
  T330 piece 3495. found/Pnp3495 -- S5 w5_np, step 2: W5-STCONN is in P_RM and in NP_RM.
  The automaton of Pnp3494 is written on bits: a state is 20 bits (row and column one-hot, R, N; enS), and with the
  input bit appended it is 21 bits that decS reads back (dec_enS). One step is a constant table (Pnp271.cf_look) of
  20 output bits on 21-bit neighbourhoods (dT), collected by rowO and cut to the context length (hS). The fold of
  Pnp2185 runs hS over the input (cf_foldC) with a context of 20 false bits; the run equals enS of the automaton run
  (fold_run, run_inv), and a last one-bit table reads acceptance. So [W5L z] is one program (bf_w5) and W5L is in
  P_RM (w5_p) and in NP_RM (w5_np).
    * enS, dec5, sub5, decS, VS, vs_stA, vs_inv, dec_oh, dec_enS, rowO, gb_mid, rowO_gb, rowO_congr, len_rowO,
      fz, dT, pF, hS, len_pF, hS_le, hS_val, runL, fold_run, asg_app, run_inv, dA, acc_fin, fin_val, fin_len
      (len_app1, tk_app, tk_le, app_nil, e2 from Pnp785, Owf41, Pnp264, Pnp672, Pnp3490).
  CIC dependence: none.
-/
import found.Pnp3494
import found.Pnp2185
import found.Pnp271
import found.Pnp1062
import found.Pnp262
import found.Pnp1023
import found.Pnp785
import found.Owf41
import found.Pnp264
import found.Pnp672
namespace Found.Pnp3495
set_option autoImplicit false
open Found.Pnp3 (PE pe)
open Found.Pnp23 (tr)
open Found.Pnp4 (enc)
open Found.Owf37 (tk dp)
open Found.Owf219 (CompF cf_comp cf_ext)
open Found.Pnp2181 (fldT sEkT cf_fldT cf_sEkT fldT_enc0 fldT_encS sEkT_encS)
open Found.Pnp3493 (W5L)
open Found.Pnp3494 (St stA inv mk5 gb gb5 mk5_congr accS acc_inv)

/-- the 20-bit code of a state: row and column one-hot, then R and N. -/
def enS (s : St) : List Bool := match s with
  | (c, d, R, N) => mk5 (Nat.beq c) ++ (mk5 (Nat.beq d) ++ (R ++ N))

def dec5 (l : List Bool) (o : Nat) : Nat :=
  match gb l o with
  | true => 0
  | false => match gb l (o + 1) with
    | true => 1
    | false => match gb l (o + 2) with
      | true => 2
      | false => match gb l (o + 3) with
        | true => 3
        | false => 4

def sub5 (l : List Bool) (o : Nat) : List Bool := mk5 (fun e => gb l (o + e))

def decS (p : List Bool) : St := (dec5 p 0, dec5 p 5, sub5 p 10, sub5 p 15)

/-- valid states: row and column below 5, R and N five bits. -/
def VS (s : St) : Prop := match s with
  | (c, d, R, N) => c < 5 /\ d < 5 /\ (Exists fun f : Nat -> Bool => R = mk5 f) /\ (Exists fun g : Nat -> Bool => N = mk5 g)

theorem lt_of_beq4 (c : Nat) (hc : c < 5) (h : Nat.beq c 4 = false) : c + 1 < 5 := by
  have hne : c ≠ 4 := fun e => by rw [e] at h; exact Bool.noConfusion h
  exact Nat.succ_lt_succ (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hc) hne)

theorem vs_stA (s : St) (b : Bool) (h : VS s) : VS (stA s b) := by
  match s, h with
  | (c, d, R, N), ⟨hc, hd, hR, _⟩ =>
    show VS (match Nat.beq d 4 with
      | false => (c, d + 1, R, mk5 (fun e => gb N e || (Nat.beq e d && gb R c && b)))
      | true => match Nat.beq c 4 with
        | false => (c + 1, 0, R, mk5 (fun e => gb N e || (Nat.beq e d && gb R c && b)))
        | true => (0, 0, mk5 (fun e => gb N e || (Nat.beq e d && gb R c && b)), mk5 (fun _ => false)))
    cases hb : Nat.beq d 4 with
    | false => exact ⟨hc, lt_of_beq4 d hd hb, hR, ⟨_, rfl⟩⟩
    | true =>
      cases hb2 : Nat.beq c 4 with
      | false => exact ⟨lt_of_beq4 c hc hb2, Nat.zero_lt_succ 4, hR, ⟨_, rfl⟩⟩
      | true => exact ⟨Nat.zero_lt_succ 4, Nat.zero_lt_succ 4, ⟨_, rfl⟩, ⟨_, rfl⟩⟩

theorem vs_inv (x : Nat -> Bool) : forall k : Nat, VS (inv x k)
  | 0 => ⟨Nat.zero_lt_succ 4, Nat.zero_lt_succ 4, ⟨_, rfl⟩, ⟨_, rfl⟩⟩
  | k + 1 => vs_stA (inv x k) (x k) (vs_inv x k)

theorem dec_oh : forall c : Nat, c < 5 -> forall (u : List Bool),
    dec5 (mk5 (Nat.beq c) ++ u) 0 = c
  | 0, _, _ => rfl
  | 1, _, _ => rfl
  | 2, _, _ => rfl
  | 3, _, _ => rfl
  | 4, _, _ => rfl
  | c + 5, h, _ => absurd h (Nat.not_lt_of_ge (Nat.le_add_left 5 c))

/-- **the 21 bits of a valid state and an input bit are read back.** -/
theorem dec_enS (c d : Nat) (f g : Nat -> Bool) (b : Bool) (hc : c < 5) (hd : d < 5) :
    decS (enS (c, d, mk5 f, mk5 g) ++ [b]) = (c, d, mk5 f, mk5 g) /\ gb (enS (c, d, mk5 f, mk5 g) ++ [b]) 20 = b := by
  refine And.intro ?_ rfl
  have h1 : dec5 (enS (c, d, mk5 f, mk5 g) ++ [b]) 0 = c := dec_oh c hc _
  have h2 : dec5 (enS (c, d, mk5 f, mk5 g) ++ [b]) 5 = d := dec_oh d hd ((mk5 f ++ mk5 g) ++ [b])
  have h3 : sub5 (enS (c, d, mk5 f, mk5 g) ++ [b]) 10 = mk5 f := mk5_congr _ _ (fun e he => by
    match e, he with
    | 0, _ => rfl
    | 1, _ => rfl
    | 2, _ => rfl
    | 3, _ => rfl
    | 4, _ => rfl
    | e + 5, h => exact absurd h (Nat.not_lt_of_ge (Nat.le_add_left 5 e)))
  have h4 : sub5 (enS (c, d, mk5 f, mk5 g) ++ [b]) 15 = mk5 g := mk5_congr _ _ (fun e he => by
    match e, he with
    | 0, _ => rfl
    | 1, _ => rfl
    | 2, _ => rfl
    | 3, _ => rfl
    | 4, _ => rfl
    | e + 5, h => exact absurd h (Nat.not_lt_of_ge (Nat.le_add_left 5 e)))
  show (dec5 _ 0, dec5 _ 5, sub5 _ 10, sub5 _ 15) = _
  rw [h1, h2, h3, h4]

/-- the list f i, f (i + 1), ..., f (i + m - 1). -/
def rowO (f : Nat -> Bool) : Nat -> Nat -> List Bool
  | _, 0 => []
  | i, m + 1 => f i :: rowO f (i + 1) m

theorem gb_mid : forall (u L : List Bool) (b : Bool), gb (u ++ b :: L) u.length = b
  | [], _, _ => rfl
  | _ :: u, L, b => gb_mid u L b

theorem rowO_gb : forall (L u : List Bool), rowO (gb (u ++ L)) u.length L.length = L
  | [], _ => rfl
  | b :: L, u => by
    show gb (u ++ b :: L) u.length :: rowO (gb (u ++ b :: L)) (u.length + 1) L.length = b :: L
    rw [gb_mid u L b]
    have e : u ++ b :: L = (u ++ [b]) ++ L := (Found.Owf140.app_assoc' u [b] L).symm
    rw [e, <- Found.Pnp785.len_app1 u b, rowO_gb L (u ++ [b])]

theorem rowO_congr (f g : Nat -> Bool) (h : forall j, f j = g j) : forall i m, rowO f i m = rowO g i m
  | _, 0 => rfl
  | i, m + 1 => by
    show f i :: rowO f (i + 1) m = g i :: rowO g (i + 1) m
    rw [h i, rowO_congr f g h (i + 1) m]

theorem len_rowO (f : Nat -> Bool) : forall i m, (rowO f i m).length = m
  | _, 0 => rfl
  | i, m + 1 => congrArg Nat.succ (len_rowO f (i + 1) m)

def fz : Nat -> List Bool
  | 0 => []
  | n + 1 => false :: fz n

theorem len_fz : forall n, (fz n).length = n
  | 0 => rfl
  | n + 1 => congrArg Nat.succ (len_fz n)

/-- the step table: bit j of the next state code from 21 bits. -/
def dT (p : List Bool) (j : Nat) : Bool := gb (enS (stA (decS p) (gb p 20))) j

/-- the 21-bit neighbourhood of a fold state enc c (enc a w): a, then w, padded and cut to 21 bits. -/
def pF (s : List Bool) : List Bool := tk 21 (fldT 1 s ++ (sEkT 2 s ++ fz 21))

/-- one fold step: the 20 table bits, cut to the context length. -/
def hS (s : List Bool) : List Bool :=
  tk (fldT 0 s).length (rowO (fun j => dT (pF s) j) 0 20)

theorem len_pF (s : List Bool) : (pF s).length = 21 := by
  apply Found.Owf37.len_tk 21 ((fldT 1 s).length + (sEkT 2 s).length)
  rw [Found.Owf140.lenB_app, Found.Owf140.lenB_app, len_fz]
  lib_nat

theorem hS_le (x y w : List Bool) : (hS (enc x (enc y w))).length <= x.length := by
  unfold hS
  rw [fldT_enc0]
  exact Found.Pnp264.tk_le _ _

theorem len_enS (c d : Nat) (f g : Nat -> Bool) : (enS (c, d, mk5 f, mk5 g)).length = 20 := rfl

/-- **one fold step is one automaton step.** -/
theorem hS_val (c0 : List Bool) (hc0 : c0.length = 20) (s : St) (hs : VS s) (b : Bool) :
    hS (enc c0 (enc (enS s) [b])) = enS (stA s b) /\ VS (stA s b) := by
  match s, hs with
  | (c, d, R, N), ⟨hc, hd, ⟨f, hf⟩, ⟨g, hg⟩⟩ =>
    subst hf
    subst hg
    have hv := vs_stA (c, d, mk5 f, mk5 g) b ⟨hc, hd, ⟨f, rfl⟩, ⟨g, rfl⟩⟩
    refine And.intro ?_ hv
    have hp : pF (enc c0 (enc (enS (c, d, mk5 f, mk5 g)) [b])) = enS (c, d, mk5 f, mk5 g) ++ [b] := by
      unfold pF
      rw [fldT_encS, fldT_enc0, sEkT_encS, sEkT_encS]
      show tk 21 (enS (c, d, mk5 f, mk5 g) ++ ([b] ++ fz 21)) = _
      rw [<- Found.Owf140.app_assoc']
      exact Found.Owf41.tk_app (enS (c, d, mk5 f, mk5 g) ++ [b]) (fz 21)
    have ⟨hd1, hd2⟩ := dec_enS c d f g b hc hd
    unfold hS
    rw [fldT_enc0, hc0, hp]
    have hr : rowO (fun j => dT (enS (c, d, mk5 f, mk5 g) ++ [b]) j) 0 20 = enS (stA (c, d, mk5 f, mk5 g) b) := by
      rw [rowO_congr _ (gb (enS (stA (c, d, mk5 f, mk5 g) b))) (fun j => by
        show gb (enS (stA (decS _) (gb _ 20))) j = _
        rw [hd1, hd2]) 0 20]
      match stA (c, d, mk5 f, mk5 g) b, hv with
      | (c', d', R', N'), ⟨_, _, ⟨f', hf'⟩, ⟨g', hg'⟩⟩ =>
        subst hf'
        subst hg'
        exact rowO_gb (enS (c', d', mk5 f', mk5 g')) []
    rw [hr]
    match stA (c, d, mk5 f, mk5 g) b, hv with
    | (c', d', R', N'), ⟨_, _, ⟨f', hf'⟩, ⟨g', hg'⟩⟩ =>
      subst hf'
      subst hg'
      have e := Found.Owf41.tk_app (enS (c', d', mk5 f', mk5 g')) []
      rw [Found.Pnp672.app_nil _] at e
      exact e

/-- the automaton run over a list. -/
def runL : St -> List Bool -> St
  | s, [] => s
  | s, b :: r => runL (stA s b) r

theorem fold_run (c0 : List Bool) (hc0 : c0.length = 20) : forall (r : List Bool) (s : St), VS s ->
    Found.Pnp2185.foldC hS c0 (enS s) r = enS (runL s r)
  | [], _, _ => rfl
  | b :: r, s, hs => by
    show Found.Pnp2185.foldC hS c0 (hS (enc c0 (enc (enS s) [b]))) r = enS (runL (stA s b) r)
    have ⟨h1, h2⟩ := hS_val c0 hc0 s hs b
    rw [h1]
    exact fold_run c0 hc0 r (stA s b) h2

theorem asg_app : forall (u v : List Bool) (i : Nat), Found.Pnp191.asg (u ++ v) (u.length + i) = Found.Pnp191.asg v i
  | [], v, i => by
    show Found.Pnp191.asg v (0 + i) = _
    rw [Nat.zero_add]
  | a :: u, v, i => by
    show Found.Pnp191.asg (a :: (u ++ v)) (u.length + 1 + i) = _
    rw [Found.Pnp3490.e2]
    exact asg_app u v i

theorem run_inv : forall (r u : List Bool),
    runL (inv (Found.Pnp191.asg (u ++ r)) u.length) r = inv (Found.Pnp191.asg (u ++ r)) (u ++ r).length
  | [], u => by rw [Found.Pnp672.app_nil u]; rfl
  | b :: r, u => by
    show runL (stA (inv (Found.Pnp191.asg (u ++ b :: r)) u.length) b) r = _
    have hb : Found.Pnp191.asg (u ++ b :: r) u.length = b := by
      have := asg_app u (b :: r) 0
      rw [Nat.add_zero] at this
      exact this
    have e : u ++ b :: r = (u ++ [b]) ++ r := (Found.Owf140.app_assoc' u [b] r).symm
    have h := run_inv r (u ++ [b])
    rw [<- e, Found.Pnp785.len_app1] at h
    have h' : runL (stA (inv (Found.Pnp191.asg (u ++ b :: r)) u.length) (Found.Pnp191.asg (u ++ b :: r) u.length)) r =
      inv (Found.Pnp191.asg (u ++ b :: r)) (u ++ b :: r).length := h
    rw [hb] at h'
    exact h'

/-- the acceptance table on 20 bits. -/
def dA (p : List Bool) (_ : Nat) : Bool := accS (decS (p ++ [false]))

theorem acc_fin (z : List Bool) :
    dA (enS (inv (Found.Pnp191.asg z) z.length)) 0 = W5L z := by
  rw [<- acc_inv z]
  match inv (Found.Pnp191.asg z) z.length, vs_inv (Found.Pnp191.asg z) z.length with
  | (c, d, R, N), ⟨hc, hd, ⟨f, hf⟩, ⟨g, hg⟩⟩ =>
    subst hf
    subst hg
    show accS (decS (enS (c, d, mk5 f, mk5 g) ++ [false])) = accS (c, d, mk5 f, mk5 g)
    rw [(dec_enS c d f g false hc hd).1]

theorem fin_val (z : List Bool) :
    Found.Pnp2185.foldC hS (fz 20) (enS (inv (Found.Pnp191.asg z) 0)) z = enS (inv (Found.Pnp191.asg z) z.length) := by
  rw [fold_run (fz 20) (len_fz 20) z _ (vs_inv _ 0)]
  have := run_inv z []
  exact congrArg enS this

theorem fin_len (z : List Bool) : (enS (inv (Found.Pnp191.asg z) z.length)).length = 20 := by
  match inv (Found.Pnp191.asg z) z.length, vs_inv (Found.Pnp191.asg z) z.length with
  | (c, d, R, N), ⟨_, _, ⟨f, hf⟩, ⟨g, hg⟩⟩ =>
    subst hf
    subst hg
    rfl

/-- the start code does not depend on the input. -/
theorem enS0 (x y : Nat -> Bool) : enS (inv x 0) = enS (inv y 0) := rfl

end Found.Pnp3495

#print axioms Found.Pnp3495.lt_of_beq4
#print axioms Found.Pnp3495.vs_stA
#print axioms Found.Pnp3495.vs_inv
#print axioms Found.Pnp3495.dec_oh
#print axioms Found.Pnp3495.dec_enS
#print axioms Found.Pnp3495.gb_mid
#print axioms Found.Pnp3495.rowO_gb
#print axioms Found.Pnp3495.rowO_congr
#print axioms Found.Pnp3495.len_rowO
#print axioms Found.Pnp3495.len_fz
#print axioms Found.Pnp3495.len_pF
#print axioms Found.Pnp3495.hS_le
#print axioms Found.Pnp3495.len_enS
#print axioms Found.Pnp3495.hS_val
#print axioms Found.Pnp3495.fold_run
#print axioms Found.Pnp3495.asg_app
#print axioms Found.Pnp3495.run_inv
#print axioms Found.Pnp3495.acc_fin
#print axioms Found.Pnp3495.fin_val
#print axioms Found.Pnp3495.fin_len
#print axioms Found.Pnp3495.enS0

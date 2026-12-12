/-
  T330 piece 294. found/Pnp294 -- a decision program as a family of CNFs (route W, step W4c (2)).

  For a decision program D of L within time T0 (Pnp280.DecT) let MZ D be the padded track machine
  (Pnp293) of the closed program PT (clampP |D| D) (Pnp291). Its run from the start tape of x shifted
  one cell to the right (d0) never needs cell 0 (Pnp290, Pnp288), its head stays below cell t + 1 at
  time t (pos_run), and the start tape is blank from cell |x| + 2 on (start_blank). Hence the local
  tableau of width W = Tz + 3 and depth Tz (Tz = the step bound of Pnp292 plus |x|) follows the
  machine (Pnp44.simulate), and at time Tz the head is on cell 1 or 2 carrying the answer bit.
  Pinning every bit of the shifted start layout (pinAll), Pnp287.cook_levin_any gives
    L x = true  <->  the CNF  fullA (rule (MZ D)) (K (MZ D)) (Tz + 3) Tz jsZ (pinAll ...)  is satisfiable
  (lx_cnf).
    * pinRow, pinAll, pinRow_to/of, pinAll_to/of, pos_step, pos_run, has_ge, nthd_ge, selR_len,
      start_blank, cell_false, DC, MZ, c0, d0, Tz, jsZ, lay_bit, lx_cnf.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp293
import found.Pnp287

namespace Found.Pnp294

open Found.Pnp3 (pe)
open Found.Pnp7 (nthd leftC)
open Found.Pnp8 (cnfv)
open Found.Pnp9 (lt_succ_cases)
open Found.Pnp10 (runW Conf)
open Found.Pnp11 (PinsOK)
open Found.Pnp12 (sel selN)
open Found.Pnp20 (Ins selR)
open Found.Pnp43
open Found.Pnp44 (TCk tmStep tmRun lay Inside simulate runW_ext hi2)
open Found.Pnp52 (rv rv_len)
open Found.Pnp54 (stepE)
open Found.Pnp56 (mach code code_len)
open Found.Pnp58 (startT stB has start_inv)
open Found.Pnp59 (inpR)
open Found.Pnp280 (DecT)
open Found.Pnp287 (AnyTrue AllIn fullA cook_levin_any any_congr)
open Found.Pnp288 (ShiftR LeftOK shift_run)
open Found.Pnp289 (clampP)
open Found.Pnp290 (Closed GoodQ all_leftOK)
open Found.Pnp291 (PT decT_clamp closed_pt_clamp)
open Found.Pnp292 (RD dec_loop)
open Found.Pnp293 (padM run_pad fixLen_len)

/-! ## Pinning a whole region -/

def pinRow (g : Conf) (j : Nat) : Nat -> List (Nat × (Nat × Bool))
  | 0 => []
  | b + 1 => (j, (b, g j b)) :: pinRow g j b

def pinAll (g : Conf) (k : Nat) : Nat -> List (Nat × (Nat × Bool))
  | 0 => pinRow g 0 k
  | W + 1 => pinRow g (W + 1) k ++ pinAll g k W

theorem pinRow_to (c g : Conf) (j : Nat) : forall n, PinsOK c (pinRow g j n) -> forall b, b < n -> c j b = g j b
  | 0, _, b, hb => absurd hb (Nat.not_lt_zero b)
  | n + 1, h, b, hb => Or.elim (lt_succ_cases b n hb)
      (fun hl => pinRow_to c g j n h.2 b hl)
      (fun e => by rw [e]; exact h.1)

theorem pinRow_of (c g : Conf) (j : Nat) : forall n, (forall b, b < n -> c j b = g j b) -> PinsOK c (pinRow g j n)
  | 0, _ => True.intro
  | n + 1, h => And.intro (h n (Nat.lt_succ_self n)) (pinRow_of c g j n (fun b hb => h b (Nat.lt_succ_of_lt hb)))

theorem pinAll_to (c g : Conf) (k : Nat) : forall W, PinsOK c (pinAll g k W) ->
    forall j, j < W + 1 -> forall b, b < k -> c j b = g j b
  | 0, h, j, hj, b, hb => by
    cases j with
    | zero => exact pinRow_to c g 0 k h b hb
    | succ j => exact absurd (Nat.lt_of_succ_lt_succ hj) (Nat.not_lt_zero j)
  | W + 1, h, j, hj, b, hb => by
    have hs := (Found.Pnp14.pins_app c (pinAll g k W) (pinRow g (W + 1) k)).1 h
    exact Or.elim (lt_succ_cases j (W + 1) hj)
      (fun hl => pinAll_to c g k W hs.2 j hl b hb)
      (fun e => by rw [e]; exact pinRow_to c g (W + 1) k hs.1 b hb)

theorem pinAll_of (c g : Conf) (k : Nat) : forall W, (forall j, j < W + 1 -> forall b, b < k -> c j b = g j b) ->
    PinsOK c (pinAll g k W)
  | 0, h => pinRow_of c g 0 k (h 0 (Nat.zero_lt_succ 0))
  | W + 1, h => (Found.Pnp14.pins_app c (pinAll g k W) (pinRow g (W + 1) k)).2
      (And.intro (pinRow_of c g (W + 1) k (h (W + 1) (Nat.lt_succ_self _)))
        (pinAll_of c g k W (fun j hj => h j (Nat.lt_succ_of_lt hj))))

/-! ## The head moves one cell per step -/

theorem sub1_le : forall n : Nat, n - 1 <= n
  | 0 => Nat.le_refl 0
  | n + 1 => Nat.le_succ n

theorem pos_step (M : TMk) (c : TCk) : (tmStep M c).pos <= c.pos + 1 := by
  show selN (M.right c.q (symAt M c.tape c.pos)) (c.pos + 1) (c.pos - 1) <= c.pos + 1
  cases M.right c.q (symAt M c.tape c.pos) with
  | true => exact Nat.le_refl _
  | false => exact Nat.le_trans (sub1_le c.pos) (Nat.le_succ c.pos)

theorem pos_run (M : TMk) (c : TCk) : forall t, (tmRun M t c).pos <= c.pos + t
  | 0 => Nat.le_refl _
  | t + 1 => Nat.le_trans (pos_step M _) (Nat.succ_le_succ (pos_run M c t))

/-! ## The start tape is blank beyond the input -/

theorem has_ge : forall (l : List Bool) (d : Nat), l.length <= d -> has l d = false
  | [], _, _ => rfl
  | _ :: _, 0, h => absurd h (Nat.not_succ_le_zero _)
  | _ :: l, d + 1, h => has_ge l d (Nat.le_of_succ_le_succ h)

theorem nthd_ge : forall (l : List Bool) (d : Nat), l.length <= d -> nthd l d = false
  | [], _, _ => rfl
  | _ :: _, 0, h => absurd h (Nat.not_succ_le_zero _)
  | _ :: l, d + 1, h => nthd_ge l d (Nat.le_of_succ_le_succ h)

theorem selR_len (x : List Bool) : forall b : Bool, (selR b x []).length <= x.length
  | true => Nat.le_refl _
  | false => Nat.zero_le _

theorem inp_len (x : List Bool) (m : Nat) : (rv (inpR x m)).length <= x.length := by
  rw [rv_len]
  exact selR_len x (Nat.beq m 13)

theorem sel_ff : forall b : Bool, sel b false false = false
  | true => rfl
  | false => rfl

theorem start_blank (R : Nat) (x : List Bool) : forall j i, x.length + 2 <= j -> startT R (inpR x) j i = false
  | 0, _, h => absurd h (Nat.not_succ_le_zero _)
  | 1, _, h => absurd (Nat.le_of_succ_le_succ h) (Nat.not_succ_le_zero _)
  | _ + 2, 0, _ => rfl
  | _ + 2, 1, _ => rfl
  | d + 2, m + 2, h => by
    have hd : x.length <= d + 1 := Nat.le_trans (Nat.le_succ x.length) (Nat.le_of_succ_le_succ h)
    show sel (Nat.blt m R) (has (rv (inpR x m)) (d + 1)) (nthd (rv (inpR x (Found.Pnp58.dropR m R))) (d + 1)) = false
    rw [has_ge _ _ (Nat.le_trans (inp_len x m) hd), nthd_ge _ _ (Nat.le_trans (inp_len x _) hd)]
    exact sel_ff _

theorem cell_false (M : TMk) (q : List Bool) (s : Nat -> Bool) (hs : forall i, i < M.k + 1 -> s i = false) :
    forall b, b < K M -> cellK M false q s b = false
  | 0, _ => hs 0 (Nat.zero_lt_succ _)
  | 1, _ => rfl
  | i + 2, hb => by
    show pick M.m i (fun i => false && nthd q i) (fun i => s (i + 1)) = false
    exact (pick_congr M.m M.k i (fun i => false && nthd q i) (fun i => s (i + 1)) (fun _ => false) (fun _ => false)
      (fun _ _ => rfl) (fun r hr => hs (r + 1) (Nat.succ_lt_succ hr)) (hi2 M i hb)).trans (pick_ff M.m i)

/-! ## The machine and its shifted start -/

def DC (D : List Ins) : List Ins := clampP D.length D

def MZ (D : List Ins) : TMk := padM (mach (PT (DC D)) (RD (DC D)) ((DC D).length + 3))

def c0 (D : List Ins) (x : List Bool) : TCk :=
  TCk.mk (startT (RD (DC D)) (inpR x)) 0 (code ((DC D).length + 3) 0)

def d0 (D : List Ins) (x : List Bool) : TCk :=
  TCk.mk (leftC (startT (RD (DC D)) (inpR x))) 1 (code ((DC D).length + 3) 0)

/-- Depth of the tableau: the step bound of Pnp292 plus the input length. -/
def Tz (T0 : Nat -> Nat) (n : Nat) : Nat := (T0 n + 1) * pe stepE (n + (T0 n + 1)) + n

/-- Where the answer is read: state bit |DC D| + 3 on cell 1 or 2. -/
def jsZ (D : List Ins) : List (Nat × Nat) := [(1, (DC D).length + 5), (2, (DC D).length + 5)]

theorem lay_bit (M : TMk) (c : TCk) (j B : Nat) (hB : B < M.m) :
    lay M c j (B + 2) = (Nat.beq j c.pos && nthd c.q B) :=
  pick_lo M.m B _ _ hB

theorem lt_add2 (n k : Nat) : n < n + 2 + k :=
  Nat.lt_of_lt_of_le (Nat.lt_succ_self n) (Nat.le_trans (Nat.le_succ (n + 1)) (Nat.le_add_right (n + 2) k))

theorem lx_cnf (D : List Ins) (T0 : Nat -> Nat) (L : List Bool -> Bool) (hD : DecT D T0 L) (x : List Bool) :
    L x = true <-> Exists fun s => cnfv s (fullA (rule (MZ D)) (K (MZ D)) (Tz T0 x.length + 3) (Tz T0 x.length)
      (jsZ D) (pinAll (lay (MZ D) (d0 D x)) (K (MZ D)) (Tz T0 x.length + 3))) = true := by
  -- names
  have hW : (PT (DC D)).length <= (DC D).length + 3 := Nat.le_of_eq (Found.Pnp286.len_app3 _ _ _ (DC D))
  have hcl : Closed (PT (DC D)) := closed_pt_clamp D
  have h0 : 0 < (PT (DC D)).length := Nat.lt_of_lt_of_le (Nat.zero_lt_succ ((DC D).length + 2))
    (Nat.le_of_eq (Found.Pnp286.len_app3 _ _ _ (DC D)).symm)
  have hinv := start_inv (RD (DC D)) (inpR x)
  have hg : GoodQ (PT (DC D)) ((DC D).length + 3) (c0 D x) := Or.inl (Exists.intro 0 (And.intro h0 rfl))
  -- the padded run is the run, and never moves left from cell 0
  have hpad : forall t, tmRun (MZ D) t (c0 D x) = tmRun (mach (PT (DC D)) (RD (DC D)) ((DC D).length + 3)) t (c0 D x) :=
    run_pad (PT (DC D)) (RD (DC D)) ((DC D).length + 3) hW hcl (c0 D x) hinv hg
  have hleft : forall t, LeftOK (MZ D) (tmRun (MZ D) t (c0 D x)) := fun t => by
    rw [hpad t]
    exact all_leftOK (PT (DC D)) (RD (DC D)) ((DC D).length + 3) hW hcl h0 (inpR x) t
  have hsh : forall t, ShiftR (tmRun (MZ D) t (c0 D x)) (tmRun (MZ D) t (d0 D x)) := fun t =>
    shift_run (MZ D) (c0 D x) (d0 D x) (And.intro rfl (And.intro rfl (fun _ _ => rfl))) t (fun s _ => hleft s)
  -- the tableau follows the shifted run
  let T := Tz T0 x.length
  have hxT : x.length <= T := Nat.le_add_left x.length _
  have hin : Inside (MZ D) (T + 3) T (d0 D x) := fun t ht =>
    Exists.intro (tmRun (MZ D) t (c0 D x)).pos (And.intro (hsh t).1
      (Nat.lt_of_lt_of_le (Nat.add_lt_add_right (Nat.lt_of_le_of_lt
        (Nat.le_trans (pos_run (MZ D) (c0 D x) t) (Nat.le_of_eq (Nat.zero_add t))) ht) 2) (Nat.le_succ _)))
  have htW : forall i, i < (MZ D).k + 1 -> (d0 D x).tape (T + 3) i = false := fun i _ =>
    start_blank (RD (DC D)) x (T + 2) i (Nat.add_le_add_right hxT 2)
  have hq : (d0 D x).q.length = (MZ D).m := code_len _ 0
  have hnext : forall a s, ((MZ D).next a s).length = (MZ D).m := fun a s => fixLen_len _ _
  have hsim := simulate (MZ D) (T + 3) T (d0 D x) hin htW hq hnext T (Nat.lt_succ_self T)
  -- the answer at time T
  have ⟨K0, hK0, hdec⟩ := dec_loop (DC D) T0 L (decT_clamp D T0 L hD) x
  have hT : K0 <= T := by
    show K0 <= (T0 x.length + 1) * pe stepE (x.length + (T0 x.length + 1)) + x.length
    exact Nat.le_trans hK0 (Nat.le_add_right _ _)
  have hd := hdec T hT
  have hcT : tmRun (MZ D) T (c0 D x) = tmRun (mach (PT (DC D)) (RD (DC D)) ((DC D).length + 3)) T
      (TCk.mk (startT (RD (DC D)) (inpR x)) 0 (code ((DC D).length + 3) 0)) := hpad T
  let e := tmRun (MZ D) T (d0 D x)
  have hepos : e.pos = (tmRun (MZ D) T (c0 D x)).pos + 1 := (hsh T).1
  have heq : e.q = (tmRun (MZ D) T (c0 D x)).q := (hsh T).2.1
  have hB : (DC D).length + 3 < (MZ D).m := Nat.lt_succ_of_lt (Nat.lt_succ_self _)
  have ans : AnyTrue (lay (MZ D) e) (jsZ D) <-> L x = true := by
    have b1 := lay_bit (MZ D) e 1 _ hB
    have b2 := lay_bit (MZ D) e 2 _ hB
    rw [heq, hcT, hd.2] at b1 b2
    rw [hepos, hcT] at b1 b2
    show (lay (MZ D) e 1 ((DC D).length + 3 + 2) = true \/ (lay (MZ D) e 2 ((DC D).length + 3 + 2) = true \/ False)) <-> _
    rw [b1, b2]
    cases hd.1 with
    | inl h =>
      rw [h]
      exact Iff.intro (fun h' => Or.elim h' (fun h1 => h1) (fun h2 => Or.elim h2 (fun h3 => Bool.noConfusion (show false = true from h3)) False.elim))
        (fun h' => Or.inl h')
    | inr h =>
      rw [h]
      exact Iff.intro (fun h' => Or.elim h' (fun h1 => Bool.noConfusion (show false = true from h1)) (fun h2 => Or.elim h2 (fun h3 => h3) False.elim))
        (fun h' => Or.inr (Or.inl h'))
  -- the places js lie in the tableau
  have hk : 0 < K (MZ D) := Nat.lt_of_le_of_lt (Nat.zero_le _) (lt_add2 (MZ D).m (MZ D).k)
  have hjs : AllIn (T + 3) (K (MZ D)) (jsZ D) :=
    And.intro (Nat.succ_lt_succ (Nat.zero_lt_succ _)) (And.intro (lt_add2 (MZ D).m (MZ D).k)
      (And.intro (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ _))) (And.intro (lt_add2 (MZ D).m (MZ D).k) True.intro)))
  have hblank : forall b, b < K (MZ D) -> lay (MZ D) (d0 D x) (T + 3) b = false := fun b hb =>
    cell_false (MZ D) (d0 D x).q ((d0 D x).tape (T + 3)) htW b hb
  have cl := cook_levin_any (rule (MZ D)) (K (MZ D)) (T + 3) T hk (jsZ D) hjs
    (pinAll (lay (MZ D) (d0 D x)) (K (MZ D)) (T + 3))
  apply Iff.intro
  · intro hL
    apply cl.2
    refine Exists.intro (lay (MZ D) (d0 D x)) (And.intro hblank (And.intro
      (pinAll_of _ _ _ (T + 3) (fun _ _ _ _ => rfl)) ?_))
    exact any_congr (T + 3) (K (MZ D)) _ _ (fun j hj b hb => (hsim j hj b hb).symm) (jsZ D) hjs (ans.2 hL)
  · intro hs
    have ⟨c', _, hp, ha⟩ := cl.1 hs
    have hag := pinAll_to c' _ _ (T + 3) hp
    have hr := runW_ext (MZ D) (T + 3) c' (lay (MZ D) (d0 D x)) hag T
    exact ans.1 (any_congr (T + 3) (K (MZ D)) _ _
      (fun j hj b hb => (hr j hj b hb).trans (hsim j hj b hb)) (jsZ D) hjs ha)

end Found.Pnp294

#print axioms Found.Pnp294.pinRow_to
#print axioms Found.Pnp294.pinRow_of
#print axioms Found.Pnp294.pinAll_to
#print axioms Found.Pnp294.pinAll_of
#print axioms Found.Pnp294.sub1_le
#print axioms Found.Pnp294.pos_step
#print axioms Found.Pnp294.pos_run
#print axioms Found.Pnp294.has_ge
#print axioms Found.Pnp294.nthd_ge
#print axioms Found.Pnp294.selR_len
#print axioms Found.Pnp294.inp_len
#print axioms Found.Pnp294.sel_ff
#print axioms Found.Pnp294.start_blank
#print axioms Found.Pnp294.cell_false
#print axioms Found.Pnp294.lay_bit
#print axioms Found.Pnp294.lt_add2
#print axioms Found.Pnp294.lx_cnf

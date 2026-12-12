/-
  T330 piece 306. found/Pnp306 -- the pins of the start row as generated clauses
  (route W, step W4c (2)).

  The pins of Pnp294 are the unit clauses [(lay (MZ D) (d0 D x) j b, (0, (j, b)))] for j <= W and
  b < K (mem_pins, pins_mem), and lay (MZ D) (d0 D x) j b = pinB m R q (fp x j) b (lay_pin).
  Beyond the input, j = |x| + 3 + e, all features are false and so is the value (fp_far, pinB_off).
  These blank pins are written by a program that copies the binary cell word: gblank sends
  enc (tr L1) (enc x (enc u (tr b))) to [(false, (0, (val u, b)))] coded with width L1 + 1 when
  |u| = L1 + 1 (gblank_val, cf_gblank).
    * pinCl_app, mem_pinRow, mem_pins, pinRow_mem, pins_mem, lay_pin, ltB_ge, fp_far, pinB_off,
      BlP, gblank, gblank_val, cf_gblank.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp305

namespace Found.Pnp306

open Found.Pnp4 (enc)
open Found.Pnp7 (nthd leftC)
open Found.Pnp9 (V)
open Found.Pnp11 (pinCl)
open Found.Pnp12 (sel)
open Found.Pnp23 (tr)
open Found.Owf20 (zs)
open Found.Owf147 (tr_len)
open Found.Owf219 (CompF fE sE fE_enc sE_enc cf_comp cf_ext cf_mono IsE)
open Found.Owf274 (cf_cons2 cf_app2)
open Found.Owf295 (val)
open Found.Owf308 (binB)
open Found.Pnp43 (TMk pick pick_ff cellK)
open Found.Pnp44 (TCk lay)
open Found.Pnp237 (Mem mem_app mem_app_l mem_app_r)
open Found.Pnp270 (encCl)
open Found.Pnp271 (cf_const)
open Found.Pnp272 (cmpl cf_cmpl)
open Found.Pnp294 (pinRow pinAll MZ DC d0)
open Found.Pnp292 (RD)
open Found.Pnp297 (bin_of)
open Found.Pnp299 (zs_cmpl)
open Found.Pnp300 (oneL)
open Found.Pnp304 (ltB ltB_zero_r fp trkV pinB pick_ext pin_formula)

theorem pinCl_app : forall (A B : List (Nat × (Nat × Bool))), pinCl (A ++ B) = pinCl A ++ pinCl B
  | [], _ => rfl
  | p :: A, B => by
    cases p with
    | mk j r => cases r with
      | mk b v => exact congrArg (List.cons [(v, (0, (j, b)))]) (pinCl_app A B)

theorem mem_pinRow (g : Nat -> Nat -> Bool) (j : Nat) (c : List (Bool × V)) : forall n,
    Mem c (pinCl (pinRow g j n)) -> Exists fun b => b < n /\ c = [(g j b, (0, (j, b)))]
  | 0, h => False.elim h
  | n + 1, h => match h with
    | Or.inl e => Exists.intro n (And.intro (Nat.lt_succ_self n) e)
    | Or.inr h' => match mem_pinRow g j c n h' with
      | Exists.intro b hb => Exists.intro b (And.intro (Nat.lt_succ_of_lt hb.1) hb.2)

theorem mem_pins (g : Nat -> Nat -> Bool) (k : Nat) (c : List (Bool × V)) : forall W,
    Mem c (pinCl (pinAll g k W)) -> Exists fun j => Exists fun b => j <= W /\ b < k /\ c = [(g j b, (0, (j, b)))]
  | 0, h => match mem_pinRow g 0 c k h with
    | Exists.intro b hb => Exists.intro 0 (Exists.intro b (And.intro (Nat.le_refl 0) hb))
  | W + 1, h => by
    have h' : Mem c (pinCl (pinRow g (W + 1) k) ++ pinCl (pinAll g k W)) := by
      have e := pinCl_app (pinRow g (W + 1) k) (pinAll g k W)
      have h0 : Mem c (pinCl (pinRow g (W + 1) k ++ pinAll g k W)) := h
      rw [e] at h0
      exact h0
    cases mem_app c _ _ h' with
    | inl h1 => match mem_pinRow g (W + 1) c k h1 with
      | Exists.intro b hb => exact Exists.intro (W + 1) (Exists.intro b (And.intro (Nat.le_refl _) hb))
    | inr h2 => match mem_pins g k c W h2 with
      | Exists.intro j (Exists.intro b hb) =>
        exact Exists.intro j (Exists.intro b (And.intro (Nat.le_succ_of_le hb.1) hb.2))

theorem pinRow_mem (g : Nat -> Nat -> Bool) (j : Nat) : forall n b, b < n ->
    Mem [(g j b, (0, (j, b)))] (pinCl (pinRow g j n))
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, b, h => match Nat.lt_or_ge b n with
    | Or.inl hl => Or.inr (pinRow_mem g j n b hl)
    | Or.inr hg => by
      have e : b = n := Nat.le_antisymm (Nat.le_of_lt_succ h) hg
      rw [e]
      exact Or.inl rfl

theorem pins_mem (g : Nat -> Nat -> Bool) (k : Nat) : forall W j b, j <= W -> b < k ->
    Mem [(g j b, (0, (j, b)))] (pinCl (pinAll g k W))
  | 0, j, b, hj, hb => by
    have e : j = 0 := Nat.le_antisymm hj (Nat.zero_le _)
    rw [e]
    exact pinRow_mem g 0 k b hb
  | W + 1, j, b, hj, hb => by
    show Mem _ (pinCl (pinRow g (W + 1) k ++ pinAll g k W))
    rw [pinCl_app]
    match Nat.lt_or_ge j (W + 1) with
    | Or.inl hl => exact mem_app_r _ _ _ (pins_mem g k W j b (Nat.le_of_lt_succ hl) hb)
    | Or.inr hg =>
      have e : j = W + 1 := Nat.le_antisymm hj hg
      rw [e]
      exact mem_app_l _ _ _ (pinRow_mem g (W + 1) k b hb)

theorem lay_pin (D : List Found.Pnp20.Ins) (x : List Bool) (j b : Nat) :
    lay (MZ D) (d0 D x) j b = pinB (MZ D).m (RD (DC D)) (d0 D x).q (fp x j) b :=
  pin_formula (MZ D) (RD (DC D)) (d0 D x).q x j b

theorem ltB_ge : forall n e : Nat, ltB (n + e) n = false
  | 0, e => by rw [Nat.zero_add]; exact ltB_zero_r e
  | n + 1, e => by rw [Nat.succ_add]; exact ltB_ge n e

theorem fp_far (x : List Bool) (e : Nat) :
    fp x (x.length + 3 + e) = [false, false, false, false, nthd x (Found.Pnp304.subT (x.length + 1) (x.length + 3 + e))] := by
  have h : x.length + 3 + e = (x.length + e) + 3 := Nat.add_right_comm _ _ _
  have l : ltB (x.length + e + 3) (x.length + 2) = false := by
    show ltB (x.length + e + 1) x.length = false
    rw [Nat.add_assoc]
    exact ltB_ge _ _
  show [Nat.beq (x.length + 3 + e) 0, Nat.beq (x.length + 3 + e) 1, Nat.beq (x.length + 3 + e) 2,
    ltB (x.length + 3 + e) (x.length + 2), _] = _
  rw [h, l]
  rfl

theorem pinB_off (m R : Nat) (q : List Bool) (v : Bool) : forall b, pinB m R q [false, false, false, false, v] b = false
  | 0 => rfl
  | 1 => rfl
  | i + 2 => by
    show pick m i (fun i => false && nthd q i) (trkV R [false, false, false, false, v]) = false
    have hT : forall t, trkV R [false, false, false, false, v] t = false := fun t => by
      cases t with
      | zero => rfl
      | succ m' =>
        show (true && (true && sel (Nat.blt m' R) (Nat.beq m' 13 && false)
          (Nat.beq (Found.Pnp58.dropR m' R) 13 && (false && v)))) = false
        cases Nat.blt m' R <;> cases Nat.beq m' 13 <;> cases Nat.beq (Found.Pnp58.dropR m' R) 13 <;> rfl
    exact (pick_ext m i (fun i => false && nthd q i) (trkV R [false, false, false, false, v]) (fun _ => false)
      (fun _ => false) (fun _ => rfl) hT).trans (pick_ff m i)

/-- Blank-pin inputs: a unary width, the input, a cell word of the width, a unary bit. -/
def BlP (w : List Bool) : Prop :=
  Exists fun L1 => Exists fun x => Exists fun u => Exists fun b =>
    w = enc (tr L1) (enc x (enc u (tr b)))

def gblank (w : List Bool) : List Bool :=
  enc (enc [false] (enc (cmpl (oneL w)) (enc (fE (sE (sE w))) (sE (sE (sE w)))))) [] ++ []

theorem gblank_val (L1 b : Nat) (x u : List Bool) (hu : u.length = L1 + 1) :
    gblank (enc (tr L1) (enc x (enc u (tr b)))) = encCl (L1 + 1) [(false, (0, (val u, b)))] := by
  have e1 : binB (L1 + 1) (val u) = u := by
    have h := bin_of u; rw [hu] at h; exact h
  unfold gblank oneL
  rw [fE_enc, sE_enc, sE_enc, sE_enc, fE_enc]
  show enc (enc [false] (enc (cmpl (tr (L1 + 1))) (enc u (tr b)))) [] ++ [] =
    enc (enc [false] (enc (binB (L1 + 1) 0) (enc (binB (L1 + 1) (val u)) (tr b)))) [] ++ []
  rw [zs_cmpl, e1]
  rfl

theorem cf_gblank : CompF BlP gblank := by
  have hE : forall w, BlP w -> IsE w := fun w h => match h with
    | Exists.intro L1 (Exists.intro x (Exists.intro u (Exists.intro b hw))) =>
      Exists.intro (tr L1) (Exists.intro _ hw)
  have hE2 : forall w, BlP w -> IsE (sE w) := fun w h => match h with
    | Exists.intro L1 (Exists.intro x (Exists.intro u (Exists.intro b hw))) => by
      rw [hw, sE_enc]; exact Exists.intro x (Exists.intro _ rfl)
  have hE3 : forall w, BlP w -> IsE (sE (sE w)) := fun w h => match h with
    | Exists.intro L1 (Exists.intro x (Exists.intro u (Exists.intro b hw))) => by
      rw [hw, sE_enc, sE_enc]; exact Exists.intro u (Exists.intro _ rfl)
  have cL : CompF BlP fE := cf_mono IsE BlP fE Found.Owf219.cf_fst hE
  have cS : CompF BlP sE := cf_mono IsE BlP sE Found.Owf219.cf_drop hE
  have cS2 : CompF BlP (fun w => sE (sE w)) := cf_comp BlP IsE sE sE cS Found.Owf219.cf_drop hE2
  have cU : CompF BlP (fun w => fE (sE (sE w))) := cf_comp BlP IsE (fun w => sE (sE w)) fE cS2 Found.Owf219.cf_fst hE3
  have cB : CompF BlP (fun w => sE (sE (sE w))) := cf_comp BlP IsE (fun w => sE (sE w)) sE cS2 Found.Owf219.cf_drop hE3
  have cO : CompF BlP oneL := cf_app2 BlP _ _ (cf_const BlP [true]) cL
  exact cf_app2 BlP _ _ (cf_cons2 BlP _ _ (cf_cons2 BlP _ _ (cf_const BlP [false])
    (cf_cons2 BlP _ _ (cf_cmpl BlP oneL cO) (cf_cons2 BlP _ _ cU cB))) (cf_const BlP [])) (cf_const BlP [])

end Found.Pnp306

#print axioms Found.Pnp306.pinCl_app
#print axioms Found.Pnp306.mem_pinRow
#print axioms Found.Pnp306.mem_pins
#print axioms Found.Pnp306.pinRow_mem
#print axioms Found.Pnp306.pins_mem
#print axioms Found.Pnp306.lay_pin
#print axioms Found.Pnp306.ltB_ge
#print axioms Found.Pnp306.fp_far
#print axioms Found.Pnp306.pinB_off
#print axioms Found.Pnp306.gblank_val
#print axioms Found.Pnp306.cf_gblank

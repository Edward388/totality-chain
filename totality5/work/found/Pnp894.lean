/-
  T330 piece 894. found/Pnp894 -- comparing a field with a register number without losing it
  (route (a)-2, route R1: the register pass for register r compares the register field of each
  instruction with r, held in unary on R; R must survive the test).

  RegEqAt: the copy of Pnp850 at o (R onto tmp, spare tm; exit o + 7), the equality test of Pnp840
  at o + 7 (f against tmp, spares s1 s2; exits yes and no) and at yes and at no the emptying of
  f, tmp, s1, s2 (Pnp880; exits yes + 4 and no + 4). With f = e ones, R = d ones and tmp, tm, s1,
  s2 empty, the run reaches yes + 4 when e = d and no + 4 otherwise, with R unchanged, f, tmp, tm,
  s1, s2 empty and every other register kept (regeq_yes, regeq_no).
    * four, RegEqAt, RD; fresh4, dist4, eq_neK, regeq_gen, regeq_yes, regeq_no.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp880
import found.Pnp840
import found.Pnp765
import found.Pnp850

namespace Found.Pnp894

open Found.Pnp774 (IIns)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp810 (trs)
open Found.Pnp831 (beq_symm)
open Found.Pnp840 (EqAt Keeps eq_yes eq_gt eq_lt)
open Found.Pnp849 (Fresh)
open Found.Pnp850 (DupAt dup_run)
open Found.Pnp880 (ClrsAt clrs_run)

def four (a b c d : Nat) : Nat -> Nat
  | 0 => a
  | 1 => b
  | 2 => c
  | _ + 3 => d

theorem fresh4 (a b c d r : Nat) (ha : Nat.beq r a = false) (hb : Nat.beq r b = false) (hc : Nat.beq r c = false)
    (hd : Nat.beq r d = false) : Fresh (four a b c d) r 4
  | 0, _ => ha
  | 1, _ => hb
  | 2, _ => hc
  | _ + 3, _ => hd

theorem dist4 (a b c d : Nat) (ab : Nat.beq a b = false) (ac : Nat.beq a c = false) (ad : Nat.beq a d = false)
    (bc : Nat.beq b c = false) (bd : Nat.beq b d = false) (cd : Nat.beq c d = false) :
    forall m m', m < 4 -> m' < 4 -> m' < m -> Nat.beq (four a b c d m) (four a b c d m') = false
  | 0, _, _, _, h => absurd h (Nat.not_lt_zero _)
  | 1, 0, _, _, _ => beq_symm _ _ ab
  | 1, _ + 1, _, _, h => absurd (Nat.lt_of_succ_lt_succ h) (Nat.not_lt_zero _)
  | 2, 0, _, _, _ => beq_symm _ _ ac
  | 2, 1, _, _, _ => beq_symm _ _ bc
  | 2, _ + 2, _, _, h => absurd (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ h)) (Nat.not_lt_zero _)
  | _ + 3, 0, _, _, _ => beq_symm _ _ ad
  | _ + 3, 1, _, _, _ => beq_symm _ _ bd
  | _ + 3, 2, _, _, _ => beq_symm _ _ cd
  | m + 3, m' + 3, hm, _, h => by
      have a : m < 1 := Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hm))
      have b : m' < m := Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ h))
      exact absurd (Nat.lt_of_lt_of_le b (Nat.le_of_lt_succ a)) (Nat.not_lt_zero _)

theorem eq_neK (xs : List (List Bool)) (q : List IIns) (o c W s1 s2 yes no : Nat) (h : EqAt q o c W s1 s2 yes no)
    (hcW : Nat.beq c W = false) (hc1 : Nat.beq c s1 = false) (hc2 : Nat.beq c s2 = false)
    (hW1 : Nat.beq W s1 = false) (hW2 : Nat.beq W s2 = false) (h12 : Nat.beq s1 s2 = false)
    (e d : Nat) (hne : e = d -> False) (x : Nat -> List Bool) (hc : x c = trs e) (hW : x W = trs d) :
    Exists fun N => Exists fun y => IRuns xs q N o x no y /\ Keeps x y c W s1 s2 := by
  cases Nat.lt_or_ge e d with
  | inl lt =>
    obtain ⟨k, hk⟩ := Found.Pnp765.le_ex (e + 1) d lt
    have e2 : d = e + (k + 1) := by rw [hk, Nat.add_assoc, Nat.add_comm 1 k]
    rw [e2] at hW
    obtain ⟨y, R, yk⟩ := eq_gt xs q o c W s1 s2 yes no h hcW hc1 hc2 hW1 hW2 h12 e k x hc hW
    exact ⟨_, y, R, yk⟩
  | inr ge =>
    cases Nat.lt_or_ge d e with
    | inl lt =>
      obtain ⟨k, hk⟩ := Found.Pnp765.le_ex (d + 1) e lt
      have e2 : e = d + k + 1 := by rw [hk, Nat.add_assoc, Nat.add_comm 1 k, ← Nat.add_assoc]
      rw [e2] at hc
      obtain ⟨y, R, yk⟩ := eq_lt xs q o c W s1 s2 yes no h hcW hc1 hc2 hW1 hW2 h12 d k x hc hW
      exact ⟨_, y, R, yk⟩
    | inr ge2 => exact absurd (Nat.le_antisymm ge2 ge) hne

structure RegEqAt (q : List IIns) (o f R tmp tm s1 s2 yes no : Nat) : Prop where
  dp : DupAt q o R tmp tm
  eq : EqAt q (o + 7) f tmp s1 s2 yes no
  cy : ClrsAt q yes (four f tmp s1 s2) 4
  cn : ClrsAt q no (four f tmp s1 s2) 4

/-- Distinct registers for the test. -/
structure RD (f R tmp tm s1 s2 : Nat) : Prop where
  fR : Nat.beq f R = false
  ft : Nat.beq f tmp = false
  fm : Nat.beq f tm = false
  f1 : Nat.beq f s1 = false
  f2 : Nat.beq f s2 = false
  Rt : Nat.beq R tmp = false
  Rm : Nat.beq R tm = false
  R1 : Nat.beq R s1 = false
  R2 : Nat.beq R s2 = false
  tM : Nat.beq tmp tm = false
  t1 : Nat.beq tmp s1 = false
  t2 : Nat.beq tmp s2 = false
  m1 : Nat.beq tm s1 = false
  m2 : Nat.beq tm s2 = false
  e12 : Nat.beq s1 s2 = false

theorem regeq_gen (xs : List (List Bool)) (q : List IIns) (o f R tmp tm s1 s2 yes no : Nat) (h : RegEqAt q o f R tmp tm s1 s2 yes no)
    (D : RD f R tmp tm s1 s2) (e d : Nat) (x : Nat -> List Bool) (hf : x f = trs e) (hR : x R = trs d)
    (ht : x tmp = []) (hm : x tm = []) (L : Nat) (hc : ClrsAt q L (four f tmp s1 s2) 4)
    (hrun : forall x1 : Nat -> List Bool, x1 f = trs e -> x1 tmp = trs d ->
      Exists fun N => Exists fun y => IRuns xs q N (o + 7) x1 L y /\ Keeps x1 y f tmp s1 s2) :
    Exists fun N => Exists fun y => IRuns xs q N o x (L + 4) y /\ y R = trs d /\ y f = [] /\ y tmp = [] /\
      y tm = [] /\ y s1 = [] /\ y s2 = [] /\
      forall r, Nat.beq r f = false -> Nat.beq r R = false -> Nat.beq r tmp = false -> Nat.beq r tm = false ->
        Nat.beq r s1 = false -> Nat.beq r s2 = false -> y r = x r := by
  obtain ⟨y1, R1, a1, b1, c1, k1⟩ := dup_run xs q o R tmp tm h.dp D.Rt D.Rm D.tM d x hR hm
  rw [ht, Found.Pnp785.app_nil'] at b1
  obtain ⟨N2, y2, R2, k2⟩ := hrun y1 (by rw [k1 f D.fR D.ft D.fm]; exact hf) b1
  obtain ⟨N3, y, R3, c3, k3⟩ := clrs_run xs q 4 L (four f tmp s1 s2) y2 hc
    (dist4 f tmp s1 s2 D.ft D.f1 D.f2 D.t1 D.t2 D.e12)
  have fR : Fresh (four f tmp s1 s2) R 4 := fresh4 _ _ _ _ R (beq_symm _ _ D.fR) D.Rt D.R1 D.R2
  have fm : Fresh (four f tmp s1 s2) tm 4 := fresh4 _ _ _ _ tm (beq_symm _ _ D.fm) (beq_symm _ _ D.tM) D.m1 D.m2
  refine ⟨_, y, iruns_seq xs q _ _ o L (L + 4) x y2 y (iruns_seq xs q _ _ o (o + 7) L x y1 y2 R1 R2) R3, ?_,
    c3 0 (Nat.le_of_ble_eq_true rfl), c3 1 (Nat.le_of_ble_eq_true rfl), ?_, c3 2 (Nat.le_of_ble_eq_true rfl),
    c3 3 (Nat.le_of_ble_eq_true rfl), ?_⟩
  · rw [k3 R fR, k2 R (beq_symm _ _ D.fR) D.Rt D.R1 D.R2]; exact a1
  · rw [k3 tm fm, k2 tm (beq_symm _ _ D.fm) (beq_symm _ _ D.tM) D.m1 D.m2]; exact c1
  · intro r rf rR rt rm r1 r2
    rw [k3 r (fresh4 _ _ _ _ r rf rt r1 r2), k2 r rf rt r1 r2]
    exact k1 r rR rt rm

theorem regeq_yes (xs : List (List Bool)) (q : List IIns) (o f R tmp tm s1 s2 yes no : Nat)
    (h : RegEqAt q o f R tmp tm s1 s2 yes no) (D : RD f R tmp tm s1 s2) (d : Nat) (x : Nat -> List Bool)
    (hf : x f = trs d) (hR : x R = trs d) (ht : x tmp = []) (hm : x tm = []) :
    Exists fun N => Exists fun y => IRuns xs q N o x (yes + 4) y /\ y R = trs d /\ y f = [] /\ y tmp = [] /\
      y tm = [] /\ y s1 = [] /\ y s2 = [] /\
      forall r, Nat.beq r f = false -> Nat.beq r R = false -> Nat.beq r tmp = false -> Nat.beq r tm = false ->
        Nat.beq r s1 = false -> Nat.beq r s2 = false -> y r = x r :=
  regeq_gen xs q o f R tmp tm s1 s2 yes no h D d d x hf hR ht hm yes h.cy (fun x1 h1 h2 => by
    obtain ⟨y, R, yk⟩ := eq_yes xs q (o + 7) f tmp s1 s2 yes no h.eq D.ft D.f1 D.f2 D.t1 D.t2 D.e12 d x1 h1 h2
    exact ⟨_, y, R, yk⟩)

theorem regeq_no (xs : List (List Bool)) (q : List IIns) (o f R tmp tm s1 s2 yes no : Nat)
    (h : RegEqAt q o f R tmp tm s1 s2 yes no) (D : RD f R tmp tm s1 s2) (e d : Nat) (hne : e = d -> False)
    (x : Nat -> List Bool) (hf : x f = trs e) (hR : x R = trs d) (ht : x tmp = []) (hm : x tm = []) :
    Exists fun N => Exists fun y => IRuns xs q N o x (no + 4) y /\ y R = trs d /\ y f = [] /\ y tmp = [] /\
      y tm = [] /\ y s1 = [] /\ y s2 = [] /\
      forall r, Nat.beq r f = false -> Nat.beq r R = false -> Nat.beq r tmp = false -> Nat.beq r tm = false ->
        Nat.beq r s1 = false -> Nat.beq r s2 = false -> y r = x r :=
  regeq_gen xs q o f R tmp tm s1 s2 yes no h D e d x hf hR ht hm no h.cn (fun x1 h1 h2 =>
    eq_neK xs q (o + 7) f tmp s1 s2 yes no h.eq D.ft D.f1 D.f2 D.t1 D.t2 D.e12 e d hne x1 h1 h2)

end Found.Pnp894

#print axioms Found.Pnp894.fresh4
#print axioms Found.Pnp894.dist4
#print axioms Found.Pnp894.eq_neK
#print axioms Found.Pnp894.regeq_gen
#print axioms Found.Pnp894.regeq_yes
#print axioms Found.Pnp894.regeq_no

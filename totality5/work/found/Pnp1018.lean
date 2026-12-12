/-
  T330 piece 1018. found/Pnp1018 -- the register-number test within a step bound (route (a)-2,
  route R1, the time count (viii): the test of Pnp894, which compares a field of e ones with the
  register number d kept on R, takes at most 7d + 2 steps to copy, 5(e + d) + 3 to compare and
  4(S + 1) to clear, where S bounds the cleared registers through Pnp1016).

  cRE S0 e d: the bound. regeq_genB, regeq_yesB, regeq_noB: regeq_gen, regeq_yes, regeq_no of
  Pnp894 with N <= cRE S0 e d, when f (e ones, e <= S0), s1 and s2 start with at most S0 bits.
    * cRE; regeq_genB, regeq_yesB, regeq_noB, eq_neKB.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp894
import found.Pnp1016
import found.Pnp868

namespace Found.Pnp1018

open Found.Pnp774 (IIns)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp810 (trs)
open Found.Pnp831 (beq_symm)
open Found.Pnp840 (EqAt Keeps eq_yes eq_gt eq_lt)
open Found.Pnp849 (Fresh)
open Found.Pnp850 (DupAt dup_run)
open Found.Pnp880 (ClrsAt)
open Found.Pnp894 (four fresh4 dist4 RegEqAt RD)

def cRE (S0 e d : Nat) : Nat := 7 * d + 2 + (5 * (e + d) + 3) + 4 * (S0 + (7 * d + 2 + (5 * (e + d) + 3)) + 1)

theorem eq_neKB (xs : List (List Bool)) (q : List IIns) (o c W s1 s2 yes no : Nat) (h : EqAt q o c W s1 s2 yes no)
    (hcW : Nat.beq c W = false) (hc1 : Nat.beq c s1 = false) (hc2 : Nat.beq c s2 = false)
    (hW1 : Nat.beq W s1 = false) (hW2 : Nat.beq W s2 = false) (h12 : Nat.beq s1 s2 = false)
    (e d : Nat) (hne : e = d -> False) (x : Nat -> List Bool) (hc : x c = trs e) (hW : x W = trs d) :
    Exists fun N => Exists fun y => N <= 5 * (e + d) + 3 /\ IRuns xs q N o x no y /\ Keeps x y c W s1 s2 := by
  cases Nat.lt_or_ge e d with
  | inl lt =>
    obtain ⟨k, hk⟩ := Found.Pnp765.le_ex (e + 1) d lt
    have e2 : d = e + (k + 1) := by rw [hk, Nat.add_assoc, Nat.add_comm 1 k]
    rw [e2] at hW
    obtain ⟨y, R, yk⟩ := eq_gt xs q o c W s1 s2 yes no h hcW hc1 hc2 hW1 hW2 h12 e k x hc hW
    refine ⟨_, y, Nat.le_trans (Nat.le_succ _) (Nat.succ_le_succ (Nat.add_le_add_right ?_ 2)), R, yk⟩
    exact Nat.mul_le_mul_left 5 (Nat.le_add_right e d)
  | inr ge =>
    cases Nat.lt_or_ge d e with
    | inl lt =>
      obtain ⟨k, hk⟩ := Found.Pnp765.le_ex (d + 1) e lt
      have e2 : e = d + k + 1 := by rw [hk, Nat.add_assoc, Nat.add_comm 1 k, ← Nat.add_assoc]
      rw [e2] at hc
      obtain ⟨y, R, yk⟩ := eq_lt xs q o c W s1 s2 yes no h hcW hc1 hc2 hW1 hW2 h12 d k x hc hW
      exact ⟨_, y, Nat.add_le_add_right (Nat.mul_le_mul_left 5 (Nat.le_add_left d e)) 3, R, yk⟩
    | inr ge2 => exact absurd (Nat.le_antisymm ge2 ge) hne

theorem regeq_genB (xs : List (List Bool)) (q : List IIns) (o f R tmp tm s1 s2 yes no : Nat) (h : RegEqAt q o f R tmp tm s1 s2 yes no)
    (D : RD f R tmp tm s1 s2) (e d S0 : Nat) (x : Nat -> List Bool) (hf : x f = trs e) (hR : x R = trs d)
    (ht : x tmp = []) (hm : x tm = []) (he : e <= S0) (h1 : (x s1).length <= S0) (h2 : (x s2).length <= S0)
    (L : Nat) (hc : ClrsAt q L (four f tmp s1 s2) 4)
    (hrun : forall x1 : Nat -> List Bool, x1 f = trs e -> x1 tmp = trs d ->
      Exists fun N => Exists fun y => N <= 5 * (e + d) + 3 /\ IRuns xs q N (o + 7) x1 L y /\ Keeps x1 y f tmp s1 s2) :
    Exists fun N => Exists fun y => N <= cRE S0 e d /\ IRuns xs q N o x (L + 4) y /\ y R = trs d /\ y f = [] /\
      y tmp = [] /\ y tm = [] /\ y s1 = [] /\ y s2 = [] /\
      forall r, Nat.beq r f = false -> Nat.beq r R = false -> Nat.beq r tmp = false -> Nat.beq r tm = false ->
        Nat.beq r s1 = false -> Nat.beq r s2 = false -> y r = x r := by
  obtain ⟨y1, R1, a1, b1, c1, k1⟩ := dup_run xs q o R tmp tm h.dp D.Rt D.Rm D.tM d x hR hm
  rw [ht, Found.Pnp785.app_nil'] at b1
  obtain ⟨N2, y2, bN2, R2, k2⟩ := hrun y1 (by rw [k1 f D.fR D.ft D.fm]; exact hf) b1
  have R12 := iruns_seq xs q _ _ o (o + 7) L x y1 y2 R1 R2
  have hS : forall m, m < 4 -> (y2 (four f tmp s1 s2 m)).length <= S0 + (7 * d + 2 + (5 * (e + d) + 3)) := by
    intro m hm
    refine Nat.le_trans (Found.Pnp1016.iruns_len xs q _ o L x y2 R12 _) (Nat.add_le_add ?_ (Nat.add_le_add_left bN2 _))
    cases m with
    | zero => show (x f).length <= S0; rw [hf, Found.Pnp868.len_trs]; exact he
    | succ m => cases m with
      | zero => show (x tmp).length <= S0; rw [ht]; exact Nat.zero_le _
      | succ m => cases m with
        | zero => exact h1
        | succ m => cases m with
          | zero => exact h2
          | succ m => exact absurd hm (Nat.not_succ_le_zero _ ∘ Nat.le_of_succ_le_succ ∘ Nat.le_of_succ_le_succ ∘
              Nat.le_of_succ_le_succ ∘ Nat.le_of_succ_le_succ)
  obtain ⟨N3, y, bN3, R3, c3, k3⟩ := Found.Pnp1014.clrs_runB xs q _ 4 L (four f tmp s1 s2) y2 hc
    (dist4 f tmp s1 s2 D.ft D.f1 D.f2 D.t1 D.t2 D.e12) hS
  have fR : Fresh (four f tmp s1 s2) R 4 := fresh4 _ _ _ _ R (beq_symm _ _ D.fR) D.Rt D.R1 D.R2
  have fm : Fresh (four f tmp s1 s2) tm 4 := fresh4 _ _ _ _ tm (beq_symm _ _ D.fm) (beq_symm _ _ D.tM) D.m1 D.m2
  refine ⟨_, y, ?_, iruns_seq xs q _ _ o L (L + 4) x y2 y R12 R3, ?_,
    c3 0 (Nat.le_of_ble_eq_true rfl), c3 1 (Nat.le_of_ble_eq_true rfl), ?_, c3 2 (Nat.le_of_ble_eq_true rfl),
    c3 3 (Nat.le_of_ble_eq_true rfl), ?_⟩
  · exact Nat.add_le_add (Nat.add_le_add_left bN2 _) bN3
  · rw [k3 R fR, k2 R (beq_symm _ _ D.fR) D.Rt D.R1 D.R2]; exact a1
  · rw [k3 tm fm, k2 tm (beq_symm _ _ D.fm) (beq_symm _ _ D.tM) D.m1 D.m2]; exact c1
  · intro r rf rR rt rm r1 r2
    rw [k3 r (fresh4 _ _ _ _ r rf rt r1 r2), k2 r rf rt r1 r2]
    exact k1 r rR rt rm

theorem regeq_yesB (xs : List (List Bool)) (q : List IIns) (o f R tmp tm s1 s2 yes no : Nat)
    (h : RegEqAt q o f R tmp tm s1 s2 yes no) (D : RD f R tmp tm s1 s2) (d S0 : Nat) (x : Nat -> List Bool)
    (hf : x f = trs d) (hR : x R = trs d) (ht : x tmp = []) (hm : x tm = []) (he : d <= S0)
    (h1 : (x s1).length <= S0) (h2 : (x s2).length <= S0) :
    Exists fun N => Exists fun y => N <= cRE S0 d d /\ IRuns xs q N o x (yes + 4) y /\ y R = trs d /\ y f = [] /\
      y tmp = [] /\ y tm = [] /\ y s1 = [] /\ y s2 = [] /\
      forall r, Nat.beq r f = false -> Nat.beq r R = false -> Nat.beq r tmp = false -> Nat.beq r tm = false ->
        Nat.beq r s1 = false -> Nat.beq r s2 = false -> y r = x r :=
  regeq_genB xs q o f R tmp tm s1 s2 yes no h D d d S0 x hf hR ht hm he h1 h2 yes h.cy (fun x1 h1 h2 => by
    obtain ⟨y, R, yk⟩ := eq_yes xs q (o + 7) f tmp s1 s2 yes no h.eq D.ft D.f1 D.f2 D.t1 D.t2 D.e12 d x1 h1 h2
    exact ⟨_, y, Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 5 (Nat.le_add_right d d)) 2) (Nat.le_succ _), R, yk⟩)

theorem regeq_noB (xs : List (List Bool)) (q : List IIns) (o f R tmp tm s1 s2 yes no : Nat)
    (h : RegEqAt q o f R tmp tm s1 s2 yes no) (D : RD f R tmp tm s1 s2) (e d S0 : Nat) (hne : e = d -> False)
    (x : Nat -> List Bool) (hf : x f = trs e) (hR : x R = trs d) (ht : x tmp = []) (hm : x tm = []) (he : e <= S0)
    (h1 : (x s1).length <= S0) (h2 : (x s2).length <= S0) :
    Exists fun N => Exists fun y => N <= cRE S0 e d /\ IRuns xs q N o x (no + 4) y /\ y R = trs d /\ y f = [] /\
      y tmp = [] /\ y tm = [] /\ y s1 = [] /\ y s2 = [] /\
      forall r, Nat.beq r f = false -> Nat.beq r R = false -> Nat.beq r tmp = false -> Nat.beq r tm = false ->
        Nat.beq r s1 = false -> Nat.beq r s2 = false -> y r = x r :=
  regeq_genB xs q o f R tmp tm s1 s2 yes no h D e d S0 x hf hR ht hm he h1 h2 no h.cn (fun x1 h1 h2 =>
    eq_neKB xs q (o + 7) f tmp s1 s2 yes no h.eq D.ft D.f1 D.f2 D.t1 D.t2 D.e12 e d hne x1 h1 h2)

end Found.Pnp1018

#print axioms Found.Pnp1018.eq_neKB
#print axioms Found.Pnp1018.regeq_genB
#print axioms Found.Pnp1018.regeq_yesB
#print axioms Found.Pnp1018.regeq_noB

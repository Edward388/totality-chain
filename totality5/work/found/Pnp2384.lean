/-
  T330 piece 2384. found/Pnp2384 -- a register program reading one instruction code (cell 3, step (S0')).

  rdP xE xB (104 instructions) reads one instruction code (Pnp238 encI) from register 46 and copies it, reversed, onto
  register 47; every jump target must be at most m, where register 48 holds 1^m (registers 50, 51 are scratch). It
  ends at its end 104 after an instruction, at xE after the end mark 11, and at xB on a bad code. This piece gives the
  bounded run steps on the state record St (46 = rest of the code, 47 = copied part, 48 = 1^m, 50, 51 empty, all
  other registers as at the start): b_pop, b_popnil, b_push, b_jmp, b_unr, b_unrN, b_unt, b_untN.
    * Rb, St, rb_le, b_pop, b_popnil, b_push, b_jmp, len_suf, b_unr, b_unrN, bnd_u, b_unt, b_untN.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2383
import lib.Semi

namespace Found.Pnp2384

set_option autoImplicit false

open Found.Pnp20 (Ins upd revApp upd_same upd_other nthI)
open Found.Pnp21 (shift Frag Runs runs_seq)
open Found.Pnp23 (tr)
open Found.Pnp70 (run1_pop_nil bsel)
open Found.Pnp238 (unC encI)
open Found.Pnp2345 (pop_after push_after jmp_after)
open Found.Pnp2346 (memN memN_false)
open Found.Pnp2380 (readU readU_sound chkU chkU_some)
open Found.Pnp2381 (unrP unr_run)
open Found.Pnp2382 (untP)
open Found.Pnp2383 (chkR UStep unt_step)

/-- A run of at most B steps from the start to pc with registers y. -/
def Rb (prog : List Ins) (o0 : Nat) (x0 : Nat -> List Bool) (B pc : Nat) (y : Nat -> List Bool) : Prop :=
  Exists fun M => M <= B /\ Runs prog M o0 x0 pc y

/-- The state record of the instruction reader. -/
def St (x y : Nat -> List Bool) (m : Nat) (s w : List Bool) : Prop :=
  y 46 = s /\ y 47 = w /\ y 48 = tr m /\ y 50 = [] /\ y 51 = [] /\
    (forall i, memN i [46, 47, 48, 50, 51] = false -> y i = x i)

theorem rb_le (prog : List Ins) (o0 : Nat) (x0 : Nat -> List Bool) (B B' pc : Nat) (y : Nat -> List Bool)
    (h : Rb prog o0 x0 B pc y) (hB : B <= B') : Rb prog o0 x0 B' pc y :=
  match h with
  | Exists.intro M hM => Exists.intro M (And.intro (Nat.le_trans hM.1 hB) hM.2)

theorem b_pop (prog : List Ins) (o0 : Nat) (x0 x : Nat -> List Bool) (B pc : Nat) (y : Nat -> List Bool) (m : Nat)
    (b : Bool) (s w : List Bool) (h : Rb prog o0 x0 B pc y) (st : St x y m (b :: s) w) (e z v : Nat)
    (hi : nthI prog pc = some (.pop 46 e z v)) :
    Exists fun y' => Rb prog o0 x0 (B + 1) (bsel b v z) y' /\ St x y' m s w := by
  obtain ⟨M, hM, r⟩ := h
  obtain ⟨s46, s47, s48, s50, s51, fr⟩ := st
  refine Exists.intro _ (And.intro (Exists.intro (M + 1) (And.intro (Nat.succ_le_succ hM)
    (pop_after prog M o0 x0 pc y r 46 e z v hi b s s46))) ?_)
  refine And.intro (upd_same _ _ _) (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))))
  · rw [upd_other _ 46 47 _ rfl, s47]
  · rw [upd_other _ 46 48 _ rfl, s48]
  · rw [upd_other _ 46 50 _ rfl, s50]
  · rw [upd_other _ 46 51 _ rfl, s51]
  · intro i hi'
    rw [upd_other _ 46 i _ (memN_false i 46 _ hi').1, fr i hi']

theorem b_popnil (prog : List Ins) (o0 : Nat) (x0 x : Nat -> List Bool) (B pc : Nat) (y : Nat -> List Bool) (m : Nat)
    (w : List Bool) (h : Rb prog o0 x0 B pc y) (st : St x y m [] w) (e z v : Nat)
    (hi : nthI prog pc = some (.pop 46 e z v)) : Rb prog o0 x0 (B + 1) e y := by
  obtain ⟨M, hM, r⟩ := h
  exact Exists.intro (M + 1) (And.intro (Nat.succ_le_succ hM)
    (runs_seq _ _ _ _ _ _ _ _ _ r (run1_pop_nil prog pc 46 e z v hi y st.1)))

theorem b_push (prog : List Ins) (o0 : Nat) (x0 x : Nat -> List Bool) (B pc : Nat) (y : Nat -> List Bool) (m : Nat)
    (s w : List Bool) (h : Rb prog o0 x0 B pc y) (st : St x y m s w) (b : Bool)
    (hi : nthI prog pc = some (.push 47 b)) :
    Exists fun y' => Rb prog o0 x0 (B + 1) (pc + 1) y' /\ St x y' m s (b :: w) := by
  obtain ⟨M, hM, r⟩ := h
  obtain ⟨s46, s47, s48, s50, s51, fr⟩ := st
  refine Exists.intro _ (And.intro (Exists.intro (M + 1) (And.intro (Nat.succ_le_succ hM)
    (push_after prog M o0 x0 pc y r 47 b hi))) ?_)
  refine And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))))
  · rw [upd_other _ 47 46 _ rfl, s46]
  · rw [upd_same, s47]
  · rw [upd_other _ 47 48 _ rfl, s48]
  · rw [upd_other _ 47 50 _ rfl, s50]
  · rw [upd_other _ 47 51 _ rfl, s51]
  · intro i hi'
    rw [upd_other _ 47 i _ (memN_false i 47 _ (memN_false i 46 _ hi').2).1, fr i hi']

theorem b_jmp (prog : List Ins) (o0 : Nat) (x0 : Nat -> List Bool) (B pc : Nat) (y : Nat -> List Bool)
    (h : Rb prog o0 x0 B pc y) (l : Nat) (hi : nthI prog pc = some (.jmp l)) : Rb prog o0 x0 (B + 1) l y := by
  obtain ⟨M, hM, r⟩ := h
  exact Exists.intro (M + 1) (And.intro (Nat.succ_le_succ hM) (jmp_after prog M o0 x0 pc y r l hi))

theorem len_suf : forall (a b : List Bool), b.length <= (a ++ b).length
  | [], _ => Nat.le_refl _
  | _ :: a, b => Nat.le_succ_of_le (len_suf a b)

theorem b_unr (prog : List Ins) (o0 : Nat) (x0 x : Nat -> List Bool) (B pc : Nat) (y : Nat -> List Bool) (m L : Nat)
    (s w : List Bool) (h : Rb prog o0 x0 B pc y) (st : St x y m s w) (hL : s.length <= L) (xB : Nat)
    (hf : Frag prog pc (unrP 46 47 xB)) (k : Nat) (t : List Bool) (hr : readU s = some (k, t)) :
    Exists fun y' => Rb prog o0 x0 (B + (3 * L + 1)) (pc + 5) y' /\ St x y' m t (revApp (unC k) w) /\
      t.length <= L := by
  obtain ⟨M, hM, r⟩ := h
  obtain ⟨s46, s47, s48, s50, s51, fr⟩ := st
  have u := unr_run prog pc 46 47 xB hf rfl rfl s M o0 x0 y r s46
  rw [hr] at u
  obtain ⟨M2, y2, b2, r2, a46, a47, f2⟩ := u
  have bnd : M2 <= B + (3 * L + 1) :=
    Nat.le_trans b2 (Nat.add_le_add_right (Nat.add_le_add hM (Nat.mul_le_mul_left 3 hL)) 1)
  refine Exists.intro y2 (And.intro (Exists.intro M2 (And.intro bnd r2)) (And.intro ?_ ?_))
  · refine And.intro a46 (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))))
    · rw [a47, s47]
    · rw [f2 48 rfl rfl, s48]
    · rw [f2 50 rfl rfl, s50]
    · rw [f2 51 rfl rfl, s51]
    · intro i hi'
      have q0 := memN_false i 46 _ hi'
      have q1 := memN_false i 47 _ q0.2
      rw [f2 i q0.1 q1.1, fr i hi']
  · have e := readU_sound s t k hr
    have l1 := len_suf (unC k) t
    rw [← e] at l1
    exact Nat.le_trans l1 hL

theorem b_unrN (prog : List Ins) (o0 : Nat) (x0 x : Nat -> List Bool) (B pc : Nat) (y : Nat -> List Bool) (m L : Nat)
    (s w : List Bool) (h : Rb prog o0 x0 B pc y) (st : St x y m s w) (hL : s.length <= L) (xB : Nat)
    (hf : Frag prog pc (unrP 46 47 xB)) (hr : readU s = none) :
    Exists fun y' => Rb prog o0 x0 (B + (3 * L + 1)) (pc + xB) y' := by
  obtain ⟨M, hM, r⟩ := h
  have u := unr_run prog pc 46 47 xB hf rfl rfl s M o0 x0 y r st.1
  rw [hr] at u
  obtain ⟨M2, y2, b2, r2⟩ := u
  exact Exists.intro y2 (Exists.intro M2 (And.intro
    (Nat.le_trans b2 (Nat.add_le_add_right (Nat.add_le_add hM (Nat.mul_le_mul_left 3 hL)) 1)) r2))

theorem bnd_u (M B N m a L : Nat) (h1 : M <= N + (7 * m + 2) + (4 * a + m + 3)) (h2 : N <= B) (h3 : a <= L) :
    M <= B + (8 * m + 4 * L + 5) := by
  have e1 : N + (7 * m + 2) + (4 * a + m + 3) = N + (8 * m + 4 * a + 5) := by lib_nat
  rw [e1] at h1
  exact Nat.le_trans h1 (Nat.add_le_add h2 (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left 4 h3) _) 5))

theorem b_unt (prog : List Ins) (o0 : Nat) (x0 x : Nat -> List Bool) (B pc : Nat) (y : Nat -> List Bool) (m L : Nat)
    (s w : List Bool) (h : Rb prog o0 x0 B pc y) (st : St x y m s w) (hL : s.length <= L) (xL : Nat)
    (hf : Frag prog pc (untP 46 47 48 50 51 xL)) (e : Nat) (t : List Bool) (hc : chkR m s = some (e, t)) :
    Exists fun y' => Rb prog o0 x0 (B + (8 * m + 4 * L + 5)) (pc + 19) y' /\ St x y' m t (revApp (unC e) w) /\
      t.length <= L := by
  obtain ⟨M, hM, r⟩ := h
  obtain ⟨s46, s47, s48, s50, s51, fr⟩ := st
  have u := unt_step prog pc xL hf m M o0 x0 y r s48 s50 s51
  rw [s46, hc] at u
  obtain ⟨M2, y2, b2, r2, a46, a47, a48, a50, a51, f2⟩ := u
  rw [s46] at b2
  refine Exists.intro y2 (And.intro (Exists.intro M2 (And.intro (bnd_u M2 B M m s.length L b2 hM hL) r2))
    (And.intro (And.intro a46 (And.intro ?_ (And.intro a48 (And.intro a50 (And.intro a51 ?_))))) ?_))
  · rw [a47, s47]
  · intro i hi'
    rw [f2 i hi', fr i hi']
  · obtain ⟨e', t', hs, _, hv⟩ := chkU_some m s _ _ hc
    cases hv
    have l1 := len_suf (unC e) t
    rw [← hs] at l1
    exact Nat.le_trans l1 hL

theorem b_untN (prog : List Ins) (o0 : Nat) (x0 x : Nat -> List Bool) (B pc : Nat) (y : Nat -> List Bool) (m L : Nat)
    (s w : List Bool) (h : Rb prog o0 x0 B pc y) (st : St x y m s w) (hL : s.length <= L) (xL : Nat)
    (hf : Frag prog pc (untP 46 47 48 50 51 xL)) (hc : chkR m s = none) :
    Exists fun y' => Rb prog o0 x0 (B + (8 * m + 4 * L + 5)) (pc + 12 + xL) y' := by
  obtain ⟨M, hM, r⟩ := h
  obtain ⟨s46, s47, s48, s50, s51, fr⟩ := st
  have u := unt_step prog pc xL hf m M o0 x0 y r s48 s50 s51
  rw [s46, hc] at u
  obtain ⟨M2, y2, b2, r2⟩ := u
  rw [s46] at b2
  exact Exists.intro y2 (Exists.intro M2 (And.intro (bnd_u M2 B M m s.length L b2 hM hL) r2))

end Found.Pnp2384

#print axioms Found.Pnp2384.rb_le
#print axioms Found.Pnp2384.b_pop
#print axioms Found.Pnp2384.b_popnil
#print axioms Found.Pnp2384.b_push
#print axioms Found.Pnp2384.b_jmp
#print axioms Found.Pnp2384.len_suf
#print axioms Found.Pnp2384.b_unr
#print axioms Found.Pnp2384.b_unrN
#print axioms Found.Pnp2384.bnd_u
#print axioms Found.Pnp2384.b_unt
#print axioms Found.Pnp2384.b_untN

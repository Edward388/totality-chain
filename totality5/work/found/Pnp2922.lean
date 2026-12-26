/-
  T330 piece 2922. found/Pnp2922 -- cell 3, step C2e-3e: the long-division loop.
  modM m r u feeds the bits of u (most significant first) through red: modM m r (b :: u) = modM m (red m (2 r + b)) u.
  On the turned-over word it is the remainder: modM m 0 (revApp s []) = modL m s (modM_rev), hence md m (val s) for
  m >= 1. modP pops register 29, pushes the bit onto R = 21 and runs divS (Pnp2921) at 5, then jumps back; it stops at
  74 when 29 is empty. mod_run: with R = r1 ++ [false] (val r1 < m) it ends with R = r1' ++ [false],
  val r1' = modM m (val r1) u, within |u| (25 W + 42) + 1 steps, scratch registers empty and the constant restored.
    * modM, app_assoc', revApp_nil, modM_app, modM_rev, two_lt, modP, fDiv, mod_run.
  CIC dependence: none.
-/
import found.Pnp2921
import lib.Semi
namespace Found.Pnp2922
set_option autoImplicit false
open Found.Pnp20 (Ins upd nthI revApp upd_same upd_other)
open Found.Pnp2879 (RunsI runsI_seq run1I_jmp run1I_pop0 run1I_pop1 run1I_popE run1I_push)
open Found.Pnp2882 (shiftL)
open Found.Pnp2883 (FragAt fragAt_head fragAt_skip runsI_fragI)
open Found.Pnp2873 (bv val)
open Found.Pnp2916 (red modL red_spec bv_le1)
open Found.Pnp2917 (notL)
open Found.Pnp2920 (divS)
open Found.Pnp2921 (div_run)

/-- the remainder, most significant bit first. -/
def modM (m : Nat) : Nat -> List Bool -> Nat
  | r, [] => r
  | r, b :: u => modM m (red m (2 * r + bv b)) u

theorem app_assoc' : forall (a b c : List Bool), (a ++ b) ++ c = a ++ (b ++ c)
  | [], _, _ => rfl
  | x :: a, b, c => congrArg (List.cons x) (app_assoc' a b c)

theorem revApp_nil : forall (l a : List Bool), revApp l a = revApp l [] ++ a
  | [], _ => rfl
  | x :: l, a => by
    show revApp l (x :: a) = revApp l [x] ++ a
    rw [revApp_nil l (x :: a), revApp_nil l [x], app_assoc']
    rfl

theorem modM_app (m : Nat) : forall (u v : List Bool) (r : Nat), modM m r (u ++ v) = modM m (modM m r u) v
  | [], _, _ => rfl
  | b :: u, v, r => modM_app m u v (red m (2 * r + bv b))

/-- **on the turned-over word modM is the remainder modL.** -/
theorem modM_rev (m : Nat) : forall (s : List Bool), modM m 0 (revApp s []) = modL m s
  | [] => rfl
  | b :: l => by
    show modM m 0 (revApp l [b]) = red m (2 * modL m l + bv b)
    rw [revApp_nil l [b], modM_app, modM_rev m l]
    rfl

theorem two_lt (r m : Nat) (b : Bool) (h : r < m) : bv b + 2 * r < m + m := by
  have h1 : bv b + 2 * r <= 1 + 2 * r := Nat.add_le_add_right (bv_le1 b) _
  have h2 : 1 + 2 * r < m + m := by
    have h3 := Nat.add_le_add h h
    have e : r + 1 + (r + 1) = 1 + 2 * r + 1 := by lib_nat
    rw [e] at h3
    exact h3
  exact Nat.lt_of_le_of_lt h1 h2

/-- **the loop: one bit of 29 per round; exit 74.** -/
def modP : List Ins :=
  [.pop 29 74 1 3, .push 21 false, .jmp 5, .push 21 true, .jmp 5] ++ (shiftL 5 divS ++ [.jmp 0])

theorem fDiv : Found.Pnp21.Frag modP 5 divS := by
  have f := fragAt_skip [.pop 29 74 1 3, .push 21 false, .jmp 5, .push 21 true, .jmp 5] _ 0 5 divS
    (fragAt_head 5 divS [.jmp 0])
  exact f

/-- **The loop computes modM on registers.** -/
theorem mod_run (W : Nat) (M : List Bool) (hM : M.length = W + 1) (hm : val M < 2 ^ W) :
    forall (u r1 : List Bool) (x : Nat -> List Bool), x 29 = u -> x 21 = r1 ++ [false] -> r1.length = W ->
    val r1 < val M ->
    x 22 = [] -> x 23 = [] -> x 24 = [] -> x 25 = [] -> x 26 = [] -> x 27 = [] -> x 40 = revApp (notL M) [] ->
    Exists fun n : Nat => Exists fun y : Nat -> List Bool => Exists fun r1' : List Bool =>
      n <= u.length * (25 * W + 42) + 1 /\ RunsI modP n 0 x 74 y /\ y 21 = r1' ++ [false] /\ r1'.length = W /\
      val r1' = modM (val M) (val r1) u /\ y 29 = [] /\
      y 22 = [] /\ y 23 = [] /\ y 24 = [] /\ y 25 = [] /\ y 26 = [] /\ y 27 = [] /\ y 40 = x 40 /\
      (forall i, Nat.beq i 21 = false -> Nat.beq i 22 = false -> Nat.beq i 23 = false -> Nat.beq i 24 = false ->
        Nat.beq i 25 = false -> Nat.beq i 26 = false -> Nat.beq i 27 = false -> Nat.beq i 29 = false ->
        Nat.beq i 40 = false -> y i = x i)
  | [], r1, x, h29, h21, hr, _, h22, h23, h24, h25, h26, h27, _ =>
    ⟨1, x, r1, Nat.le_add_left 1 _, run1I_popE modP 0 29 74 1 3 rfl x h29, h21, hr, rfl, h29,
      h22, h23, h24, h25, h26, h27, rfl, fun _ _ _ _ _ _ _ _ _ _ => rfl⟩
  | b :: u, r1, x, h29, h21, hr, hv, h22, h23, h24, h25, h26, h27, h40 => by
    -- pop the bit and push it onto R
    have ⟨x2, q12, c21, c29, cO⟩ : Exists fun x2 : Nat -> List Bool => RunsI modP 3 0 x 5 x2 /\
        x2 21 = (b :: r1) ++ [false] /\ x2 29 = u /\
        (forall i, Nat.beq i 21 = false -> Nat.beq i 29 = false -> x2 i = x i) := by
      cases b with
      | false =>
        have s1 := run1I_pop0 modP 0 29 74 1 3 rfl x u h29
        have s2 := run1I_push modP 1 21 false rfl (upd x 29 u)
        have s3 := run1I_jmp modP 2 5 rfl (upd (upd x 29 u) 21 (false :: upd x 29 u 21))
        refine ⟨_, runsI_seq _ 2 1 0 2 5 x _ _ (runsI_seq _ 1 1 0 1 2 x _ _ s1 s2) s3, ?_, ?_, ?_⟩
        · rw [upd_same]; show false :: upd x 29 u 21 = _; rw [upd_other x 29 21 u rfl, h21]; rfl
        · rw [upd_other _ 21 29 _ rfl]; exact upd_same x 29 u
        · intro i i21 i29; rw [upd_other _ 21 i _ i21]; exact upd_other x 29 i u i29
      | true =>
        have s1 := run1I_pop1 modP 0 29 74 1 3 rfl x u h29
        have s2 := run1I_push modP 3 21 true rfl (upd x 29 u)
        have s3 := run1I_jmp modP 4 5 rfl (upd (upd x 29 u) 21 (true :: upd x 29 u 21))
        refine ⟨_, runsI_seq _ 2 1 0 4 5 x _ _ (runsI_seq _ 1 1 0 3 4 x _ _ s1 s2) s3, ?_, ?_, ?_⟩
        · rw [upd_same]; show true :: upd x 29 u 21 = _; rw [upd_other x 29 21 u rfl, h21]; rfl
        · rw [upd_other _ 21 29 _ rfl]; exact upd_same x 29 u
        · intro i i21 i29; rw [upd_other _ 21 i _ i21]; exact upd_other x 29 i u i29
    have hv2 : val (b :: r1) < val M + val M := two_lt (val r1) (val M) b hv
    have ⟨n1, x3, r2, hn1, q3, d21, d2l, dv, d22, d23, d24, d25, d26, d27, d40, dO⟩ :=
      div_run W b r1 M hr hM hm hv2 x2 c21 ((cO 22 rfl rfl).trans h22) ((cO 23 rfl rfl).trans h23)
        ((cO 24 rfl rfl).trans h24) ((cO 25 rfl rfl).trans h25) ((cO 26 rfl rfl).trans h26)
        ((cO 27 rfl rfl).trans h27) ((cO 40 rfl rfl).trans h40)
    have q3' := runsI_fragI modP 5 divS fDiv n1 0 68 x2 x3 q3
    have q4 := run1I_jmp modP 73 0 rfl x3
    have hlt : val r2 < val M := by
      rw [dv]
      have hm0 : val (b :: r1) < val M + val M := hv2
      have ⟨_, _, h⟩ := red_spec (val M) (val (b :: r1)) hm0
      exact h
    have e29 : x3 29 = u := (dO 29 rfl rfl rfl rfl rfl rfl rfl rfl).trans c29
    have e40 : x3 40 = revApp (notL M) [] := d40.trans ((cO 40 rfl rfl).trans h40)
    have ⟨n2, y, r3, hn2, q5, f21, f2l, fv, f29, f22, f23, f24, f25, f26, f27, f40, fO⟩ :=
      mod_run W M hM hm u r2 x3 e29 d21 d2l hlt d22 d23 d24 d25 d26 d27 e40
    have all := runsI_seq _ _ _ 0 0 74 x x3 y (runsI_seq _ _ 1 0 73 0 x x3 x3
      (runsI_seq _ 3 _ 0 5 73 x x2 x3 q12 q3') q4) q5
    refine ⟨_, y, r3, ?_, all, f21, f2l, ?_, f29, f22, f23, f24, f25, f26, f27, ?_, ?_⟩
    · have h1 : 3 + n1 + 1 + n2 <= 3 + (25 * W + 38) + 1 + (u.length * (25 * W + 42) + 1) :=
        Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add_left hn1 3) 1) hn2
      refine Nat.le_trans h1 (Nat.le_of_eq ?_)
      show _ = (u.length + 1) * (25 * W + 42) + 1
      generalize u.length = k
      lib_nat
    · rw [fv, dv]
      show modM (val M) (red (val M) (bv b + 2 * val r1)) u = modM (val M) (red (val M) (2 * val r1 + bv b)) u
      rw [Nat.add_comm (bv b)]
    · rw [f40, e40]; exact h40.symm
    · intro i i21 i22 i23 i24 i25 i26 i27 i29 i40
      rw [fO i i21 i22 i23 i24 i25 i26 i27 i29 i40, dO i i21 i22 i23 i24 i25 i26 i27 i40, cO i i21 i29]

end Found.Pnp2922

#print axioms Found.Pnp2922.app_assoc'
#print axioms Found.Pnp2922.revApp_nil
#print axioms Found.Pnp2922.modM_app
#print axioms Found.Pnp2922.modM_rev
#print axioms Found.Pnp2922.two_lt
#print axioms Found.Pnp2922.fDiv
#print axioms Found.Pnp2922.mod_run

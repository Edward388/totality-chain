/-
  T330 piece 2386. found/Pnp2386 -- the register loop that reads a whole program code (cell 3, step (S0')).

  chkLP C xE xB (108 instructions): at the loop head pop the counter register C (1^k); if it is empty go to xB, else
  read one instruction with rdP (Pnp2385) and go back. chk_loop: started with 46 = s, 47 = w, 48 = 1^m, 50, 51 empty
  and C = 1^k, the loop follows the pure reader chk m k of Pnp2380 exactly -- none goes to o + xB, and some (p, r)
  goes to o + xE with 46 = r and 47 = revApp (encP p) w -- within (k + 1)(24m + 15L + 23) steps, L >= |s|.
    * chkLP, ChkOut, beq_comm, nb, chk_none, chk_end, chk_ins, chk_loop.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2385
import lib.Semi

namespace Found.Pnp2386

set_option autoImplicit false

open Found.Pnp20 (Ins upd revApp upd_same upd_other)
open Found.Pnp21 (shift Frag Runs)
open Found.Pnp23 (tr revApp_app)
open Found.Pnp238 (encI encP)
open Found.Pnp2342 (frag_mid)
open Found.Pnp2345 (pop_after)
open Found.Pnp2346 (memN memN_false)
open Found.Pnp2380 (rdI chk rdI_spec)
open Found.Pnp2384 (Rb St rb_le b_jmp len_suf)
open Found.Pnp2385 (rdP RdOut rd_core fin_le)

def chkLP (C xE xB : Nat) : List Ins := [.pop C 107 1 1] ++ ((rdP 105 106).map (shift 1) ++ [.jmp 0, .jmp xE, .jmp xB])

/-- What the loop does, by the result of the pure reader. -/
def ChkOut (prog : List Ins) (o0 : Nat) (x0 : Nat -> List Bool) (B o xE xB m C k : Nat) (x : Nat -> List Bool)
    (w : List Bool) : Option (Prod (List Ins) (List Bool)) -> Prop
  | none => Exists fun y => Rb prog o0 x0 B (o + xB) y
  | some (p, r) => Exists fun y => Rb prog o0 x0 B (o + xE) y /\ y 46 = r /\ y 47 = revApp (encP p) w /\
      y 48 = tr m /\ y 50 = [] /\ y 51 = [] /\
      (forall i, memN i [46, 47, 48, 50, 51] = false -> Nat.beq C i = false -> y i = x i) /\
      Exists fun j => y C = tr j /\ k = p.length + 1 + j

theorem beq_comm : forall a b : Nat, Nat.beq a b = Nat.beq b a
  | 0, 0 => rfl
  | 0, _ + 1 => rfl
  | _ + 1, 0 => rfl
  | a + 1, b + 1 => beq_comm a b

theorem nb (a b : Nat) (h : Nat.beq a b = false) : Nat.beq b a = false := (beq_comm b a).trans h

theorem chk_none (m k : Nat) (s : List Bool) (h : rdI m s = none) : chk m (k + 1) s = none := by
  show (match rdI m s with
    | none => none
    | some (none, r) => some ([], r)
    | some (some i, r) => match chk m k r with
      | none => none
      | some (p, r') => some (i :: p, r')) = none
  rw [h]

theorem chk_end (m k : Nat) (s r : List Bool) (h : rdI m s = some (none, r)) : chk m (k + 1) s = some ([], r) := by
  show (match rdI m s with
    | none => none
    | some (none, r) => some ([], r)
    | some (some i, r) => match chk m k r with
      | none => none
      | some (p, r') => some (i :: p, r')) = some ([], r)
  rw [h]

theorem chk_ins (m k : Nat) (s r : List Bool) (i : Ins) (h : rdI m s = some (some i, r)) :
    chk m (k + 1) s = (match chk m k r with
      | none => none
      | some (p, r') => some (i :: p, r')) := by
  show (match rdI m s with
    | none => none
    | some (none, r) => some ([], r)
    | some (some i, r) => match chk m k r with
      | none => none
      | some (p, r') => some (i :: p, r')) = _
  rw [h]

theorem chk_loop (prog : List Ins) (o C xE xB : Nat) (hf : Frag prog o (chkLP C xE xB))
    (hC : memN C [46, 47, 48, 50, 51] = false) (m L o0 : Nat) (x0 x : Nat -> List Bool) :
    forall (k : Nat) (s w : List Bool) (B : Nat) (y : Nat -> List Bool), Rb prog o0 x0 B o y ->
    y 46 = s -> y 47 = w -> y 48 = tr m -> y 50 = [] -> y 51 = [] -> y C = tr k ->
    (forall i, memN i [46, 47, 48, 50, 51] = false -> Nat.beq C i = false -> y i = x i) -> s.length <= L ->
    ChkOut prog o0 x0 (B + (k + 1) * (24 * m + 15 * L + 23)) o xE xB m C k x w (chk m k s)
  | 0, s, w, B, y, h, _, _, _, _, _, yC, _, _ => by
    obtain ⟨M, hM, r⟩ := h
    have r1 := Found.Pnp21.runs_seq _ _ _ _ _ _ _ _ _ r
      (Found.Pnp70.run1_pop_nil prog o C (o + 107) (o + 1) (o + 1) (hf 0 _ rfl) y yC)
    have r2 := b_jmp (h := Exists.intro (M + 1) (And.intro (Nat.add_le_add_right hM 1) r1)) (hi := hf 107 _ rfl)
    exact Exists.intro y (rb_le _ _ _ _ _ _ _ r2 (fin_le B ((0 + 1) * (24 * m + 15 * L + 23)) _ (24 * m + 15 * L + 21) (by lib_nat)))
  | k + 1, s, w, B, y, h, y46, y47, y48, y50, y51, yC, fr, hL => by
    obtain ⟨M, hM, r⟩ := h
    have q0 := memN_false C 46 _ hC
    have q1 := memN_false C 47 _ q0.2
    have q2 := memN_false C 48 _ q1.2
    have q3 := memN_false C 50 _ q2.2
    have q4 := memN_false C 51 _ q3.2
    have r1 := pop_after prog M o0 x0 o y r C (o + 107) (o + 1) (o + 1) (hf 0 _ rfl) true (tr k) yC
    have f1 : Frag prog (o + 1) (rdP 105 106) := frag_mid prog o [.pop C 107 1 1] (rdP 105 106) _ hf
    have st1 : St (upd y C (tr k)) (upd y C (tr k)) m s (upd y C (tr k) 47) :=
      And.intro (by rw [upd_other _ C 46 _ (nb _ _ q0.1), y46]) (And.intro rfl (And.intro (by rw [upd_other _ C 48 _ (nb _ _ q2.1), y48])
        (And.intro (by rw [upd_other _ C 50 _ (nb _ _ q3.1), y50]) (And.intro (by rw [upd_other _ C 51 _ (nb _ _ q4.1), y51])
        (fun _ _ => rfl)))))
    have e47 : upd y C (tr k) 47 = w := by rw [upd_other _ C 47 _ (nb _ _ q1.1), y47]
    have u := rd_core (hf := f1) (h := Exists.intro (M + 1) (And.intro (Nat.add_le_add_right hM 1) r1)) (st := st1) (hL := hL)
    cases hr : rdI m s with
    | none =>
      rw [hr] at u
      obtain ⟨y2, r2⟩ := u
      have r3 := b_jmp (h := r2) (hi := hf 107 _ rfl)
      rw [chk_none m k s hr]
      exact Exists.intro y2 (rb_le _ _ _ _ _ _ _ r3 (fin_le B ((k + 1 + 1) * (24 * m + 15 * L + 23)) _ ((k + 1) * (24 * m + 15 * L + 23)) (by lib_nat)))
    | some v =>
      cases v with
      | mk oi r0 =>
      cases oi with
      | none =>
        rw [hr] at u
        obtain ⟨y2, r2, a46, a47, a48, a50, a51, f2⟩ := u
        rw [e47] at a47
        have r3 := b_jmp (h := r2) (hi := hf 106 _ rfl)
        rw [chk_end m k s r0 hr]
        refine Exists.intro y2 (And.intro (rb_le _ _ _ _ _ _ _ r3
          (fin_le B ((k + 1 + 1) * (24 * m + 15 * L + 23)) _ ((k + 1) * (24 * m + 15 * L + 23)) (by lib_nat)))
          (And.intro a46 (And.intro a47 (And.intro a48 (And.intro a50 (And.intro a51 (And.intro ?_
          (Exists.intro k (And.intro (by rw [f2 C hC, upd_same]) (by show k + 1 = 0 + 1 + k; lib_nat))))))))))
        intro i hi hCi
        rw [f2 i hi, upd_other _ C i _ (nb _ _ hCi), fr i hi hCi]
      | some ins =>
        rw [hr] at u
        obtain ⟨y2, r2, a46, a47, a48, a50, a51, f2⟩ := u
        rw [e47] at a47
        have r3 := b_jmp (h := r2) (hi := hf 105 _ rfl)
        have aC : y2 C = tr k := by rw [f2 C hC, upd_same]
        have hL0 : r0.length <= L := by
          have sp := (rdI_spec m s r0 (some ins) hr).1
          have l1 := len_suf (encI ins) r0
          rw [← sp] at l1
          exact Nat.le_trans l1 hL
        have fr2 : forall i, memN i [46, 47, 48, 50, 51] = false -> Nat.beq C i = false -> y2 i = x i := by
          intro i hi hCi
          rw [f2 i hi, upd_other _ C i _ (nb _ _ hCi), fr i hi hCi]
        have ih := chk_loop prog o C xE xB hf hC m L o0 x0 x k r0 (revApp (encI ins) w) _ y2 r3 a46 a47 a48 a50 a51
          aC fr2 hL0
        rw [chk_ins m k s r0 ins hr]
        cases hc : chk m k r0 with
        | none =>
          rw [hc] at ih
          obtain ⟨y3, r4⟩ := ih
          exact Exists.intro y3 (rb_le _ _ _ _ _ _ _ r4 (fin_le B ((k + 1 + 1) * (24 * m + 15 * L + 23)) _ 0 (by lib_nat)))
        | some v =>
          cases v with
          | mk p r' =>
          rw [hc] at ih
          obtain ⟨y3, r4, b46, b47, b48, b50, b51, f3, j, bC, hk⟩ := ih
          refine Exists.intro y3 (And.intro (rb_le _ _ _ _ _ _ _ r4 (fin_le B ((k + 1 + 1) * (24 * m + 15 * L + 23)) _ 0 (by lib_nat)))
            (And.intro b46 (And.intro ?_ (And.intro b48 (And.intro b50 (And.intro b51 (And.intro f3
            (Exists.intro j (And.intro bC ?_)))))))))
          · rw [b47]
            show _ = revApp (encI ins ++ encP p) w
            rw [revApp_app]
          · rw [hk]
            show p.length + 1 + j + 1 = p.length + 1 + 1 + j
            lib_nat

end Found.Pnp2386

#print axioms Found.Pnp2386.beq_comm
#print axioms Found.Pnp2386.nb
#print axioms Found.Pnp2386.chk_none
#print axioms Found.Pnp2386.chk_end
#print axioms Found.Pnp2386.chk_ins
#print axioms Found.Pnp2386.chk_loop

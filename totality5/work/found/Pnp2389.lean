/-
  T330 piece 2389. found/Pnp2389 -- the code stage as a register program (cell 3, step (S0')).

  codeP xB (122 instructions) = hdP (Pnp2388) ++ chkLP 52 (Pnp2386) ++ [pop 52] ++ MVALL 47 -> 20. It reads a program
  code from register 46 and puts the program code encP p in front of register 20. code_run: started with
  47, 48, 50, 51, 52 empty it follows the pure code stage codeR of Pnp2387 exactly -- none goes to o + xB, and
  some (p, r) reaches o + 121 with 46 = r, 20 = encP p ++ (old 20), 48 = 1^|p| and 47, 50, 51, 52 empty -- within
  (L + 2)(39L + 30) steps, L = |46|.
    * codeP, CodeOut, zadd, ne_succ, len_pre, len_rev, big, code_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2388
import lib.Semi

namespace Found.Pnp2389

set_option autoImplicit false

open Found.Pnp20 (Ins upd revApp upd_same upd_other)
open Found.Pnp21 (shift Frag Runs runs_seq)
open Found.Pnp23 (tr)
open Found.Pnp238 (unC encP)
open Found.Pnp2342 (frag_mid)
open Found.Pnp2343 (mvallP)
open Found.Pnp2346 (memN memN_false)
open Found.Pnp2347 (frag_pre)
open Found.Pnp2352 (rev_rev)
open Found.Pnp2377 (mv_step)
open Found.Pnp2380 (readU readU_sound chk)
open Found.Pnp2384 (Rb rb_le b_jmp len_suf)
open Found.Pnp2385 (fin_le bindU_of bindU_none)
open Found.Pnp2386 (chkLP chk_loop nb)
open Found.Pnp2387 (codeR beq_self beq_eq)
open Found.Pnp2388 (hdP hd_run)

def codeP (xB : Nat) : List Ins :=
  hdP 120 ++ ((chkLP 52 108 115).map (shift 5) ++ ([.pop 52 114 120 120] ++ ((mvallP 47 20).map (shift 114) ++
  [.jmp 121, .jmp xB])))

/-- What the code stage does, by the result of the pure code stage. -/
def CodeOut (prog : List Ins) (o0 : Nat) (x0 : Nat -> List Bool) (B o xB : Nat) (x : Nat -> List Bool) :
    Option (Prod (List Ins) (List Bool)) -> Prop
  | none => Exists fun y => Rb prog o0 x0 B (o + xB) y
  | some (p, r) => Exists fun y => Rb prog o0 x0 B (o + 121) y /\ y 46 = r /\ y 20 = encP p ++ x 20 /\ y 47 = [] /\
      y 48 = tr p.length /\ y 50 = [] /\ y 51 = [] /\ y 52 = [] /\
      (forall i, memN i [20, 46, 47, 48, 50, 51, 52] = false -> y i = x i)

theorem zadd : forall n : Nat, 0 + n = n
  | 0 => rfl
  | n + 1 => congrArg Nat.succ (zadd n)

theorem ne_succ : forall n k : Nat, n = n + (k + 1) -> False
  | 0, _, h => Nat.noConfusion h
  | n + 1, k, h => by
    have e : n + 1 + (k + 1) = n + (k + 1) + 1 := by lib_nat
    rw [e] at h
    exact ne_succ n k (Nat.succ.inj h)

theorem len_pre : forall (a b : List Bool), a.length <= (a ++ b).length
  | [], _ => Nat.zero_le _
  | _ :: a, b => Nat.succ_le_succ (len_pre a b)

theorem len_rev : forall (a d : List Bool), (revApp a d).length = a.length + d.length
  | [], d => by
    show d.length = 0 + d.length
    rw [zadd]
  | b :: a, d => by
    show (revApp a (b :: d)).length = a.length + 1 + d.length
    rw [len_rev a (b :: d)]
    show a.length + (d.length + 1) = a.length + 1 + d.length
    lib_nat

theorem big (N L m c M : Nat) (hm : m <= L) (hc : c <= 3 * L + 3)
    (h : M <= N + 4 * L + 2 + (m + 1 + 1) * (24 * m + 15 * L + 23) + c) : M <= N + (L + 2) * (39 * L + 30) := by
  have h1 : (m + 1 + 1) * (24 * m + 15 * L + 23) <= (L + 1 + 1) * (24 * L + 15 * L + 23) :=
    Nat.mul_le_mul (Nat.add_le_add_right (Nat.add_le_add_right hm 1) 1)
      (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left 24 hm) _) 23)
  have h2 := Nat.add_le_add (Nat.add_le_add_left h1 (N + 4 * L + 2)) hc
  have e : N + (L + 2) * (39 * L + 30) = N + 4 * L + 2 + (L + 1 + 1) * (24 * L + 15 * L + 23) + (3 * L + 3) + 9 := by
    lib_nat
  rw [e]
  exact Nat.le_trans h (Nat.le_trans h2 (Nat.le_add_right _ _))

theorem code_run (prog : List Ins) (o xB : Nat) (hf : Frag prog o (codeP xB)) (N o0 : Nat) (x0 x : Nat -> List Bool)
    (h : Runs prog N o0 x0 o x) (h47 : x 47 = []) (h48 : x 48 = []) (h50 : x 50 = []) (h51 : x 51 = [])
    (h52 : x 52 = []) :
    CodeOut prog o0 x0 (N + ((x 46).length + 2) * (39 * (x 46).length + 30)) o xB x (codeR (x 46)) := by
  have fh : Frag prog o (hdP 120) := frag_pre prog o (hdP 120) _ hf
  have fc : Frag prog (o + 5) (chkLP 52 108 115) := frag_mid prog o (hdP 120) (chkLP 52 108 115) _ hf
  have fm : Frag prog (o + 114) (mvallP 47 20) :=
    frag_mid prog o (hdP 120 ++ ((chkLP 52 108 115).map (shift 5) ++ ([Ins.pop 52 114 120 120] : List Ins))) (mvallP 47 20) _ hf
  generalize hL : (x 46).length = L
  have hd := hd_run prog o 120 fh (x 46) 0 N o0 x0 x h rfl h48 h52
  rw [hL] at hd
  cases hr : readU (x 46) with
  | none =>
    rw [hr] at hd
    obtain ⟨M, y, bM, rM⟩ := hd
    have r2 := b_jmp (h := Exists.intro M (And.intro bM rM)) (hi := hf 120 _ rfl)
    have ed : codeR (x 46) = none := bindU_none _ _ hr
    rw [ed]
    exact Exists.intro y (rb_le _ _ _ _ _ _ _ r2 (fin_le N ((L + 2) * (39 * L + 30)) _ (39 * L * L + 104 * L + 57)
      (by lib_nat)))
  | some v =>
    cases v with
    | mk m t =>
    rw [hr] at hd
    obtain ⟨M, y1, bM, rM, a46, a48, a52, f1⟩ := hd
    rw [zadd] at a48 a52
    have es := readU_sound (x 46) t m hr
    have hm : m <= L := by
      have l1 : (unC m).length <= (unC m ++ t).length := len_pre _ _
      rw [← es, hL] at l1
      rw [Found.Pnp2341.lenU] at l1
      exact Nat.le_trans (Nat.le_succ m) l1
    have hLt : t.length <= L := by
      have l1 := len_suf (unC m) t
      rw [← es, hL] at l1
      exact l1
    have y47 : y1 47 = [] := by rw [f1 47 rfl rfl rfl, h47]
    have y50 : y1 50 = [] := by rw [f1 50 rfl rfl rfl, h50]
    have y51 : y1 51 = [] := by rw [f1 51 rfl rfl rfl, h51]
    have fr1 : forall i, memN i [46, 47, 48, 50, 51] = false -> Nat.beq 52 i = false -> y1 i = x i := by
      intro i hi hb
      have q0 := memN_false i 46 _ hi
      have q2 := memN_false i 48 _ (memN_false i 47 _ q0.2).2
      exact f1 i q0.1 q2.1 (nb _ _ hb)
    have u := chk_loop prog (o + 5) 52 108 115 fc rfl m L o0 x0 x (m + 1) t [] (N + 4 * L + 2) y1
      (Exists.intro M (And.intro bM rM)) a46 y47 a48 y50 y51 a52 fr1 hLt
    have ce : codeR (x 46) = (match chk m (m + 1) t with
      | none => none
      | some (p, r) => match Nat.beq p.length m with
        | true => some (p, r)
        | false => none) := bindU_of (x 46) t m _ hr
    rw [ce]
    have c1 : 1 <= 3 * L + 3 := Nat.le_trans (Nat.succ_le_succ (Nat.zero_le 2)) (Nat.le_add_left 3 (3 * L))
    have c2 : 2 <= 3 * L + 3 := Nat.le_trans (Nat.le_succ 2) (Nat.le_add_left 3 (3 * L))
    cases hc : chk m (m + 1) t with
    | none =>
      rw [hc] at u
      obtain ⟨y2, M2, bM2, rM2⟩ := u
      have r3 := b_jmp (h := Exists.intro M2 (And.intro bM2 rM2)) (hi := hf 120 _ rfl)
      obtain ⟨M3, bM3, rM3⟩ := r3
      exact Exists.intro y2 (Exists.intro M3 (And.intro (big N L m 1 M3 hm c1 bM3) rM3))
    | some v =>
      cases v with
      | mk p r =>
      rw [hc] at u
      show CodeOut prog o0 x0 (N + (L + 2) * (39 * L + 30)) o xB x (match Nat.beq p.length m with
        | true => some (p, r)
        | false => none)
      obtain ⟨y2, ⟨M2, bM2, rM2⟩, b46, b47, b48, b50, b51, f2, j, bC, hk⟩ := u
      cases j with
      | succ j' =>
        have r3 := Found.Pnp2345.pop_after prog M2 o0 x0 (o + 5 + 108) y2 rM2 52 (o + 114) (o + 120) (o + 120)
          (hf 113 _ rfl) true (tr j') bC
        have r4 := b_jmp (h := Exists.intro (M2 + 1) (And.intro (Nat.le_refl _) r3)) (hi := hf 120 _ rfl)
        obtain ⟨M4, bM4, rM4⟩ := r4
        have bnd : M4 <= N + 4 * L + 2 + (m + 1 + 1) * (24 * m + 15 * L + 23) + 2 :=
          Nat.le_trans bM4 (Nat.add_le_add_right (Nat.add_le_add_right bM2 1) 1)
        cases hb : Nat.beq p.length m with
        | true =>
          have em := beq_eq _ _ hb
          rw [em] at hk
          exact absurd hk (fun hk' => ne_succ (m + 1) j' hk')
        | false =>
          exact Exists.intro _ (Exists.intro M4 (And.intro (big N L m 2 M4 hm c2 bnd) rM4))
      | zero =>
        have e1 : m = p.length := Nat.succ.inj hk
        have r3 := runs_seq _ _ _ _ _ _ _ _ _ rM2
          (Found.Pnp70.run1_pop_nil prog (o + 5 + 108) 52 (o + 114) (o + 120) (o + 120) (hf 113 _ rfl) y2 bC)
        obtain ⟨y3, r4, c47, c20, f3⟩ := mv_step prog (M2 + 1) o0 x0 (o + 114) y2 r3 47 20 fm rfl
        have r5 := b_jmp (h := Exists.intro _ (And.intro (Nat.le_refl _) r4)) (hi := hf 119 _ rfl)
        obtain ⟨M5, bM5, rM5⟩ := r5
        have ts := (Found.Pnp2380.chk_sound m (m + 1) t r p hc).1
        have hq : (y2 47).length <= L := by
          rw [b47, len_rev]
          have l1 := len_pre (encP p) r
          rw [← ts] at l1
          exact Nat.le_trans l1 hLt
        have cq : 1 + (3 * (y2 47).length + 1) + 1 <= 3 * L + 3 := by
          have e : 1 + (3 * (y2 47).length + 1) + 1 = 3 * (y2 47).length + 3 := by lib_nat
          rw [e]
          exact Nat.add_le_add_right (Nat.mul_le_mul_left 3 hq) 3
        have bnd : M5 <= N + 4 * L + 2 + (m + 1 + 1) * (24 * m + 15 * L + 23) + (1 + (3 * (y2 47).length + 1) + 1) := by
          have e : M2 + 1 + (3 * (y2 47).length + 1) + 1 = M2 + (1 + (3 * (y2 47).length + 1) + 1) := by lib_nat
          exact Nat.le_trans bM5 (by rw [e]; exact Nat.add_le_add_right bM2 _)
        rw [e1, beq_self]
        refine Exists.intro y3 (And.intro (Exists.intro M5 (And.intro (big N L m _ M5 hm cq bnd) rM5))
          (And.intro ?_ (And.intro ?_ (And.intro c47 (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))))))))
        · rw [f3 46 rfl rfl, b46]
        · rw [c20, b47, f2 20 rfl rfl, rev_rev]
          rfl
        · rw [f3 48 rfl rfl, b48, e1]
        · rw [f3 50 rfl rfl, b50]
        · rw [f3 51 rfl rfl, b51]
        · rw [f3 52 rfl rfl, bC]
          rfl
        · intro i hi
          have q0 := memN_false i 20 _ hi
          have q1 := memN_false i 46 _ q0.2
          have q2 := memN_false i 47 _ q1.2
          have q3 := memN_false i 48 _ q2.2
          have q4 := memN_false i 50 _ q3.2
          have q5 := memN_false i 51 _ q4.2
          have q6 := memN_false i 52 _ q5.2
          have hm5 : memN i [46, 47, 48, 50, 51] = false := by
            show (Nat.beq i 46 || (Nat.beq i 47 || (Nat.beq i 48 || (Nat.beq i 50 || (Nat.beq i 51 || false))))) = false
            rw [q1.1, q2.1, q3.1, q4.1, q5.1]
            rfl
          rw [f3 i q2.1 q0.1, f2 i hm5 (nb _ _ q6.1)]

end Found.Pnp2389

#print axioms Found.Pnp2389.zadd
#print axioms Found.Pnp2389.ne_succ
#print axioms Found.Pnp2389.len_pre
#print axioms Found.Pnp2389.len_rev
#print axioms Found.Pnp2389.big
#print axioms Found.Pnp2389.code_run

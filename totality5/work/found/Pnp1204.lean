/-
  T330 piece 1204. found/Pnp1204 -- doubling a unary register (route (a)-2, PNP_MAP note 91
  progress 17, step (iv), clock C3a: a loop pops a and pushes two bits onto b until a is empty, so
  trs n in a becomes trs (2n) more bits in b in 4n + 1 steps; two such loops (a to b, b back to a)
  multiply by 4 in 12n + 2 steps, and a chain of k pairs puts trs (4^k n) in a with b empty after N steps with
  N + 4n <= 4 * 4^k * n + 2k).

  DblAt, dbl_run, Dbl2At, dbl2_run, Dbl2Chain, dbl2_chain.
    * DblAt, Dbl2At, Dbl2Chain; dbl_run, dbl2_run, dbl2_chain.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1100
import found.Pnp1179
import found.Pnp831
import lib.Semi

namespace Found.Pnp1204

open Found.Pnp20 (upd upd_same upd_other)
open Found.Pnp774 (IIns inthI)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp801 (irun1_push irun1_jmp irun1_pop_nil irun1_pop_cons)
open Found.Pnp810 (trs)
open Found.Pnp1179 (pw)

/-- pop a; push b; push b; jmp back. -/
structure DblAt (q : List IIns) (o a b e : Nat) : Prop where
  pp : inthI q o = some (.base (.pop a e (o + 1) (o + 1)))
  p1 : inthI q (o + 1) = some (.base (.push b true))
  p2 : inthI q (o + 2) = some (.base (.push b true))
  jb : inthI q (o + 3) = some (.base (.jmp o))

theorem e_steps (n : Nat) : 1 + 1 + 1 + 1 + (4 * n + 1) = 4 * (n + 1) + 1 := by lib_nat

theorem e_nn (n : Nat) : n + n + 1 + 1 = (n + 1) + (n + 1) := by lib_nat

theorem dbl_run (xs : List (List Bool)) (q : List IIns) (o a b e : Nat) (h : DblAt q o a b e) (hab : Nat.beq a b = false) :
    forall (n : Nat) (x : Nat -> List Bool), x a = trs n ->
      Exists fun y => IRuns xs q (4 * n + 1) o x e y /\ y a = [] /\ y b = trs (n + n) ++ x b /\
        forall j, Nat.beq j a = false -> Nat.beq j b = false -> y j = x j
  | 0, x, ha => ⟨x, irun1_pop_nil xs q o a e (o + 1) (o + 1) h.pp x ha, ha, rfl, fun _ _ _ => rfl⟩
  | n + 1, x, ha => by
    have hba : Nat.beq b a = false := Found.Pnp831.beq_symm a b hab
    have r1 := irun1_pop_cons xs q o a e (o + 1) (o + 1) h.pp x true (trs n) ha
    let x1 := upd x a (trs n)
    have r2 := irun1_push xs q (o + 1) b true h.p1 x1
    let x2 := upd x1 b (true :: x1 b)
    have r3 := irun1_push xs q (o + 1 + 1) b true h.p2 x2
    let x3 := upd x2 b (true :: x2 b)
    have r4 := irun1_jmp xs q (o + 1 + 1 + 1) o h.jb x3
    have h3a : x3 a = trs n := by
      show upd x2 b _ a = trs n
      rw [upd_other x2 b a _ hab]
      show upd x1 b _ a = trs n
      rw [upd_other x1 b a _ hab]
      exact upd_same x a (trs n)
    have h3b : x3 b = true :: true :: x b := by
      show upd x2 b (true :: x2 b) b = _
      rw [upd_same]
      show true :: upd x1 b (true :: x1 b) b = _
      rw [upd_same]
      show true :: true :: upd x a (trs n) b = _
      rw [upd_other x a b _ hba]
    obtain ⟨y, R, ya, yb, yk⟩ := dbl_run xs q o a b e h hab n x3 h3a
    refine ⟨y, ?_, ya, ?_, fun j hja hjb => ?_⟩
    · rw [<- e_steps n]
      exact iruns_seq xs q _ _ o o e x x3 y (iruns_seq xs q _ _ o (o + 1 + 1 + 1) o x x3 x3
        (iruns_seq xs q _ _ o (o + 1 + 1) (o + 1 + 1 + 1) x x2 x3
          (iruns_seq xs q _ _ o (o + 1) (o + 1 + 1) x x1 x2 r1 r2) r3) r4) R
    · rw [yb, h3b, Found.Pnp1100.trs_snoc, Found.Pnp1100.trs_snoc, e_nn]
    · rw [yk j hja hjb]
      show upd x2 b _ j = x j
      rw [upd_other x2 b j _ hjb]
      show upd x1 b _ j = x j
      rw [upd_other x1 b j _ hjb]
      exact upd_other x a j _ hja

/-- a to b, then b back to a. -/
structure Dbl2At (q : List IIns) (o a b e : Nat) : Prop where
  d1 : DblAt q o a b (o + 4)
  d2 : DblAt q (o + 4) b a e

theorem e_two (n : Nat) : (n + n) + (n + n) = 4 * n := by lib_nat

theorem e_s2 (n : Nat) : 4 * n + 1 + (4 * (n + n) + 1) = 12 * n + 2 := by lib_nat

theorem app_nil' : forall l : List Bool, l ++ [] = l
  | [] => rfl
  | b :: l => by
    show b :: (l ++ []) = b :: l
    rw [app_nil' l]

theorem dbl2_run (xs : List (List Bool)) (q : List IIns) (o a b e : Nat) (h : Dbl2At q o a b e) (hab : Nat.beq a b = false)
    (n : Nat) (x : Nat -> List Bool) (ha : x a = trs n) (hb : x b = []) :
    Exists fun y => IRuns xs q (12 * n + 2) o x e y /\ y a = trs (4 * n) /\ y b = [] /\
      forall j, Nat.beq j a = false -> Nat.beq j b = false -> y j = x j := by
  have hba : Nat.beq b a = false := Found.Pnp831.beq_symm a b hab
  obtain ⟨y1, R1, y1a, y1b, y1k⟩ := dbl_run xs q o a b (o + 4) h.d1 hab n x ha
  have y1b' : y1 b = trs (n + n) := by rw [y1b, hb, app_nil']
  obtain ⟨y2, R2, y2b, y2a, y2k⟩ := dbl_run xs q (o + 4) b a e h.d2 hba (n + n) y1 y1b'
  refine ⟨y2, ?_, ?_, y2b, fun j hja hjb => ?_⟩
  · rw [<- e_s2]
    exact iruns_seq xs q _ _ o (o + 4) e x y1 y2 R1 R2
  · rw [y2a, y1a, app_nil', e_two]
  · rw [y2k j hjb hja, y1k j hja hjb]

/-- k pairs of doublings from o on, ending at e. -/
def Dbl2Chain (q : List IIns) (a b e : Nat) : Nat -> Nat -> Prop
  | o, 0 => o = e
  | o, k + 1 => Dbl2At q o a b (o + 8) /\ Dbl2Chain q a b e (o + 8) k

theorem e_c0 (n : Nat) : 0 + 4 * n <= 4 * (1 * n) + 2 * 0 := by
  rw [Nat.zero_add, Nat.one_mul]; exact Nat.le_add_right _ _

theorem e_c1 (n N P k : Nat) (h : N + 4 * (4 * n) <= 4 * (P * (4 * n)) + 2 * k) :
    12 * n + 2 + N + 4 * n <= 4 * (4 * P * n) + 2 * (k + 1) := by
  have e1 : 12 * n + 2 + N + 4 * n = N + 4 * (4 * n) + 2 := by lib_nat
  have e2 : 4 * (4 * P * n) + 2 * (k + 1) = 4 * (P * (4 * n)) + 2 * k + 2 := by lib_nat
  rw [e1, e2]
  exact Nat.add_le_add_right h 2

theorem e_pw (P n : Nat) : P * (4 * n) = 4 * P * n := by lib_nat

theorem dbl2_chain (xs : List (List Bool)) (q : List IIns) (a b e : Nat) (hab : Nat.beq a b = false) :
    forall (k o n : Nat) (x : Nat -> List Bool), Dbl2Chain q a b e o k -> x a = trs n -> x b = [] ->
      Exists fun N => Exists fun y => N + 4 * n <= 4 * (pw 4 k * n) + 2 * k /\ IRuns xs q N o x e y /\
        y a = trs (pw 4 k * n) /\ y b = [] /\ forall j, Nat.beq j a = false -> Nat.beq j b = false -> y j = x j
  | 0, o, n, x, hc, ha, hb => by
    have ho : o = e := hc
    refine ⟨0, x, e_c0 n, ?_, ?_, hb, fun _ _ _ => rfl⟩
    · rw [ho]; exact ⟨rfl, fun _ => rfl⟩
    · show x a = trs (1 * n)
      rw [Nat.one_mul]; exact ha
  | k + 1, o, n, x, hc, ha, hb => by
    obtain ⟨y1, R1, y1a, y1b, y1k⟩ := dbl2_run xs q o a b (o + 8) hc.1 hab n x ha hb
    obtain ⟨N, y, hN, R, ya, yb, yk⟩ := dbl2_chain xs q a b e hab k (o + 8) (4 * n) y1 hc.2 y1a y1b
    refine ⟨12 * n + 2 + N, y, e_c1 n N (pw 4 k) k hN, iruns_seq xs q _ _ o (o + 8) e x y1 y R1 R, ?_, yb,
      fun j hja hjb => by rw [yk j hja hjb, y1k j hja hjb]⟩
    rw [ya]
    show trs (pw 4 k * (4 * n)) = trs (4 * pw 4 k * n)
    rw [e_pw]

end Found.Pnp1204

#print axioms Found.Pnp1204.e_steps
#print axioms Found.Pnp1204.e_nn
#print axioms Found.Pnp1204.dbl_run
#print axioms Found.Pnp1204.e_two
#print axioms Found.Pnp1204.e_s2
#print axioms Found.Pnp1204.app_nil'
#print axioms Found.Pnp1204.dbl2_run
#print axioms Found.Pnp1204.e_c0
#print axioms Found.Pnp1204.e_c1
#print axioms Found.Pnp1204.e_pw
#print axioms Found.Pnp1204.dbl2_chain

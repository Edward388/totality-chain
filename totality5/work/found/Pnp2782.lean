/-
  T330 piece 2782. found/Pnp2782 -- W53s attack (b2), step b2-6: the linear bound as a count statement.
  w53_linear of Pnp2675 says that a depth-2 MOD_6 circuit with top {0} computing AND_n has at least n/10 - 1 gates.
  Turned into the count form: when 10 (B + 1) <= n, every period-6 list of at most B gates on n inputs has an input
  with a zero that keeps the gate count mod 2 and mod 3 (cntW_lin, i.e. CntW n B). The input is found by a finite
  search over all bit lists of length n (anyB, anyB_true): if the search fails, every input with a zero changes the
  count mod 6 (via md2_of6, md3_of6), so the list separates AND (Sep), and sep_top6 with w53_linear bounds n.
  Combined with cntW_fan of Pnp2780 (m = 10 (B + 1) inputs per block) this gives the first full instance of the
  block attack (b2): period-6 lists whose total fan-in is below q (B + 1) on 10 (B + 1)(q + 1) inputs.
    * andB_ex, andB_all, andB_congr, cnt_congr', pre, len_pre, asg_pre, anyB, anyB_true, anyB_of, cntW_lin.
  CIC dependence: none.
-/
import found.Pnp2780
import found.Pnp2698
import found.Pnp2697
import found.Pnp2668
namespace Found.Pnp2782
set_option autoImplicit false
open LibMod (md)
open Found.Pnp2579 (Gate)
open Found.Pnp2589 (cnt)
open Found.Pnp2678 (Per Sep)
open Found.Pnp2770 (CntW)
open Found.Pnp191 (asg)

theorem andB_ex (x : Nat -> Bool) : forall n, LibAccDagAnd.andB x n = false -> Exists fun i => i < n /\ x i = false
  | 0, h => Bool.noConfusion h
  | n + 1, h => by
    have h' : (LibAccDagAnd.andB x n && x n) = false := h
    cases hn : x n with
    | false => exact ⟨n, Nat.lt_succ_self n, hn⟩
    | true =>
      rw [hn] at h'
      have h2 : LibAccDagAnd.andB x n = false := by
        cases e : LibAccDagAnd.andB x n with
        | false => rfl
        | true => rw [e] at h'; exact Bool.noConfusion h'
      obtain ⟨i, hi, hx⟩ := andB_ex x n h2
      exact ⟨i, Nat.lt_succ_of_lt hi, hx⟩

theorem andB_all (x : Nat -> Bool) : forall n, LibAccDagAnd.andB x n = true -> forall i, i < n -> x i = true
  | 0, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | n + 1, h, i, hi => by
    have h' : (LibAccDagAnd.andB x n && x n) = true := h
    cases Nat.lt_or_ge i n with
    | inl hl => exact andB_all x n (Found.Pnp2665.and_l h') i hl
    | inr hg =>
      have e : i = n := Nat.le_antisymm (Nat.le_of_lt_succ hi) hg
      rw [e]; exact Found.Pnp2665.and_r h'

theorem andB_congr (x y : Nat -> Bool) : forall n, (forall i, i < n -> x i = y i) -> LibAccDagAnd.andB x n = LibAccDagAnd.andB y n
  | 0, _ => rfl
  | n + 1, h => by
    show (LibAccDagAnd.andB x n && x n) = (LibAccDagAnd.andB y n && y n)
    rw [andB_congr x y n (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

theorem cnt_congr' (n : Nat) (x y : Nat -> Bool) (h : forall i, i < n -> x i = y i) : forall gs : List Gate, cnt n x gs = cnt n y gs
  | [] => rfl
  | g :: gs => by
    show cond (g.2 (Found.Pnp2578.lsum g.1 x n)) 1 0 + cnt n x gs = cond (g.2 (Found.Pnp2578.lsum g.1 y n)) 1 0 + cnt n y gs
    rw [Found.Pnp2770.lsum_congr g.1 x y n h, cnt_congr' n x y h gs]

/-- The first n bits of x. -/
def pre (x : Nat -> Bool) : Nat -> List Bool
  | 0 => []
  | n + 1 => pre x n ++ [x n]

theorem len_pre (x : Nat -> Bool) : forall n, (pre x n).length = n
  | 0 => rfl
  | n + 1 => by
    show (pre x n ++ [x n]).length = n + 1
    rw [Found.Pnp2621.len_app', len_pre x n]
    rfl

theorem asg_pre (x : Nat -> Bool) : forall n i, i < n -> asg (pre x n) i = x i
  | 0, _, hi => absurd hi (Nat.not_lt_zero _)
  | n + 1, i, hi => by
    rw [Found.Pnp2697.asg_rdW]
    show Found.Pnp679.rdW (pre x n ++ [x n]) i = x i
    cases Nat.lt_or_ge i n with
    | inl hl =>
      rw [Found.Pnp679.nthW_app _ _ i (by rw [len_pre]; exact hl), <- Found.Pnp2697.asg_rdW]
      exact asg_pre x n i hl
    | inr hg =>
      have e : i = n := Nat.le_antisymm (Nat.le_of_lt_succ hi) hg
      have h2 := Found.Pnp2596.rdW_app_len (pre x n) (x n)
      rw [len_pre] at h2
      rw [e]; exact h2

def anyB (p : List Bool -> Bool) : List (List Bool) -> Bool
  | [] => false
  | z :: zs => p z || anyB p zs

theorem anyB_true (p : List Bool -> Bool) : forall l : List (List Bool), anyB p l = true -> Exists fun z => List.Mem z l /\ p z = true
  | [], h => Bool.noConfusion h
  | z :: zs, h => by
    cases hz : p z with
    | true => exact ⟨z, .head _, hz⟩
    | false =>
      have h' : (p z || anyB p zs) = true := h
      rw [hz] at h'
      obtain ⟨w, hw, hp⟩ := anyB_true p zs h'
      exact ⟨w, .tail _ hw, hp⟩

theorem anyB_of (p : List Bool -> Bool) (z : List Bool) (hp : p z = true) : forall l : List (List Bool), List.Mem z l -> anyB p l = true
  | [], h => nomatch h
  | w :: ws, h => by
    show (p w || anyB p ws) = true
    cases h with
    | head => rw [hp]; rfl
    | tail _ h' => rw [anyB_of p z hp ws h']; cases p w <;> rfl

/-- **The linear bound as a count statement.** -/
theorem cntW_lin (n B : Nat) (hn : 10 * (B + 1) ≤ n) : CntW n B := by
  intro gs hp hl
  let one := cnt n (fun _ => true) gs
  let p : List Bool -> Bool := fun z => (!(LibAccDagAnd.andB (asg z) n)) &&
    (Nat.beq (md 2 (cnt n (asg z) gs)) (md 2 one) && Nat.beq (md 3 (cnt n (asg z) gs)) (md 3 one))
  cases hs : anyB p (Found.Pnp8.allBits n) with
  | true =>
    obtain ⟨z, _, hz⟩ := anyB_true p _ hs
    have hz1 : LibAccDagAnd.andB (asg z) n = false := by
      have := Found.Pnp2665.and_l hz
      cases e : LibAccDagAnd.andB (asg z) n with
      | false => rfl
      | true => rw [e] at this; exact Bool.noConfusion this
    have hz2 := Found.Pnp2665.and_r hz
    obtain ⟨i, hi, h0⟩ := andB_ex (asg z) n hz1
    exact ⟨asg z, i, hi, h0, Nat.eq_of_beq_eq_true (Found.Pnp2665.and_l hz2), Nat.eq_of_beq_eq_true (Found.Pnp2665.and_r hz2)⟩
  | false =>
    have hsep : Sep n gs := by
      intro x y hx hy heq
      have hcx : cnt n x gs = one := cnt_congr' n x (fun _ => true) (fun i hi => andB_all x n hx i hi) gs
      have hcy : cnt n (asg (pre y n)) gs = cnt n y gs := cnt_congr' n _ _ (asg_pre y n) gs
      have hay : LibAccDagAnd.andB (asg (pre y n)) n = false := (andB_congr _ _ n (asg_pre y n)).trans hy
      rw [hcx] at heq
      have h2 : md 2 (cnt n (asg (pre y n)) gs) = md 2 one := by
        rw [hcy, <- Found.Pnp2698.md2_of6, <- heq, Found.Pnp2698.md2_of6]
      have h3 : md 3 (cnt n (asg (pre y n)) gs) = md 3 one := by
        rw [hcy, <- Found.Pnp2698.md3_of6, <- heq, Found.Pnp2698.md3_of6]
      have hpz : p (pre y n) = true := by
        show ((!(LibAccDagAnd.andB (asg (pre y n)) n)) &&
          (Nat.beq (md 2 (cnt n (asg (pre y n)) gs)) (md 2 one) && Nat.beq (md 3 (cnt n (asg (pre y n)) gs)) (md 3 one))) = true
        rw [hay, h2, h3, Found.Pnp2776.bself, Found.Pnp2776.bself]
        rfl
      have := anyB_of p (pre y n) hpz _ (Found.Pnp2668.mem_allBits n _ (len_pre y n))
      rw [hs] at this
      exact Bool.noConfusion this
    have ht := Found.Pnp2678.sep_top6 n gs hp hsep
    have hlin := Found.Pnp2675.w53_linear n _ gs ht.1 ht.2
    exact absurd (Nat.lt_of_lt_of_le hlin (Nat.le_trans (Nat.mul_le_mul_left 10 (Nat.succ_le_succ hl)) hn)) (Nat.lt_irrefl n)

end Found.Pnp2782

#print axioms Found.Pnp2782.andB_ex
#print axioms Found.Pnp2782.andB_all
#print axioms Found.Pnp2782.andB_congr
#print axioms Found.Pnp2782.cnt_congr'
#print axioms Found.Pnp2782.len_pre
#print axioms Found.Pnp2782.asg_pre
#print axioms Found.Pnp2782.anyB_true
#print axioms Found.Pnp2782.anyB_of
#print axioms Found.Pnp2782.cntW_lin

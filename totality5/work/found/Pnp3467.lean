/-
  T330 piece 3467. found/Pnp3467 -- H67 route (i), near-linear decider, step (c4g-14c-8f-2c): the structural log loop.
  LG A D T (13 instructions): HALF A T (Pnp3465); pop T (empty -> end); push D true; MVALL T A (Pnp2343); push A true;
  jump back. lg_run: with A = a, D = d and T empty, and |a| <= k, the run reaches its end with A and T empty,
  D = true^(lgF k |a|) ++ d (lgF the fuel-bounded structural log of Pnp2290) and every other register kept, in at most
  (lgF k |a| + 1) (5 k + 12) steps. With k = |a| this is the structural log lg |a|, equal to the exponent of the table
  length on gap instances (Pnp3463 lg_tab), in time |a| times polylog |a|.
    * lgP, lgF_small, revApp_rep, len_rep, lg_arith, frag_half, frag_mv, lg_small, lg_run.
  CIC dependence: none.
-/
import found.Pnp3465
import found.Pnp2360
import found.Pnp2291
namespace Found.Pnp3467
set_option autoImplicit false
open Found.Pnp20 (Ins upd upd_same upd_other revApp)
open Found.Pnp21 (shift Frag Runs runs_seq)
open Found.Pnp70 (run1_push run1_jmp run1_pop_cons run1_pop_nil nsym)
open Found.Pnp2290 (hv lgF)
open Found.Pnp2343 (mvallP mvall_run)
open Found.Pnp3465 (halfP hsL hsL_le half_run rep_mid)

def lgP (A D T : Nat) : List Ins :=
  (halfP A T ++ [.pop T 13 5 5, .push D true]) ++ ((mvallP T A).map (shift 6) ++ [.push A true, .jmp 0])

theorem lgF_small : forall (k n : Nat), n <= 1 -> lgF k n = 0
  | 0, _, _ => rfl
  | _ + 1, 0, _ => rfl
  | _ + 1, 1, _ => rfl
  | _ + 1, n + 2, h => absurd (Nat.le_of_succ_le_succ h) (Nat.not_succ_le_zero n)

theorem revApp_rep : forall (m : Nat) (l : List Bool), revApp (List.replicate m true) l = List.replicate m true ++ l
  | 0, _ => rfl
  | m + 1, l => by
    show revApp (List.replicate m true) (true :: l) = List.replicate (m + 1) true ++ l
    rw [revApp_rep m (true :: l), rep_mid]

theorem len_rep : forall m : Nat, (List.replicate m true).length = m
  | 0 => rfl
  | m + 1 => congrArg Nat.succ (len_rep m)

theorem lg_arith (h m n k r N : Nat) (hh : h <= 2 * (n + 1 + 1) + 2) (hm : m <= n) (hk : n + 2 <= k + 1)
    (hN : N <= (r + 1) * (5 * k + 12)) :
    h + (1 + (1 + ((3 * m + 1) + (1 + (1 + N))))) <= (r + 1 + 1) * (5 * (k + 1) + 12) := by
  have e1 : h + (1 + (1 + ((3 * m + 1) + (1 + (1 + N))))) = (h + 3 * m + 5) + N := by lib_nat
  have e2 : (r + 1 + 1) * (5 * (k + 1) + 12) = (5 * (k + 1) + 12) + (r + 1) * (5 * (k + 1) + 12) := by lib_nat
  rw [e1, e2]
  have e3 : 2 * (n + 1 + 1) + 2 + 3 * n + 5 = 5 * (n + 2) + 1 := by lib_nat
  have hA : h + 3 * m + 5 <= 5 * (k + 1) + 12 := by
    have s1 : h + 3 * m + 5 <= 2 * (n + 1 + 1) + 2 + 3 * n + 5 :=
      Nat.add_le_add_right (Nat.add_le_add hh (Nat.mul_le_mul_left 3 hm)) 5
    rw [e3] at s1
    exact Nat.le_trans s1 (Nat.add_le_add (Nat.mul_le_mul_left 5 hk) (Nat.le_add_left 1 11))
  have hB : (r + 1) * (5 * k + 12) <= (r + 1) * (5 * (k + 1) + 12) :=
    Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_left 5 (Nat.le_succ k)) 12)
  exact Nat.add_le_add hA (Nat.le_trans hN hB)

theorem frag_half (prog : List Ins) (o A D T : Nat) (hf : Frag prog o (lgP A D T)) : Frag prog o (halfP A T) :=
  Found.Pnp2347.frag_pre prog o _ _ (Found.Pnp2347.frag_pre prog o _ _ hf)

theorem frag_mv (prog : List Ins) (o A D T : Nat) (hf : Frag prog o (lgP A D T)) : Frag prog (o + 6) (mvallP T A) := by
  have h := Found.Pnp2342.frag_mid prog o (halfP A T ++ [Ins.pop T 13 5 5, Ins.push D true]) (mvallP T A)
    [Ins.push A true, Ins.jmp 0] hf
  exact h

/-- the result of LG from x. -/
def LgOut (prog : List Ins) (o A D T k : Nat) (a d : List Bool) (x : Nat -> List Bool) : Prop :=
  Exists fun N => Exists fun y => N <= (lgF k a.length + 1) * (5 * k + 12) /\ Runs prog N o x (o + 13) y /\
    y A = [] /\ y T = [] /\ y D = List.replicate (lgF k a.length) true ++ d /\
    (forall i, Nat.beq i A = false -> Nat.beq i D = false -> Nat.beq i T = false -> y i = x i)

/-- the case |a| <= 1: HALF, then the test finds T empty. -/
theorem lg_small (prog : List Ins) (o A D T : Nat) (hf : Frag prog o (lgP A D T))
    (hAD : Nat.beq A D = false) (hAT : Nat.beq A T = false) (hDT : Nat.beq D T = false)
    (k : Nat) (a d : List Bool) (x : Nat -> List Bool) (ha : x A = a) (hd : x D = d) (hT : x T = [])
    (h1 : hv a.length = 0) (h2 : a.length <= 1) : LgOut prog o A D T k a d x := by
  cases half_run prog o A T (frag_half prog o A D T hf) hAT a [] x ha hT with
  | intro y1 hy =>
    have hT1 : y1 T = [] := by rw [hy.2.2.1, h1]; rfl
    have s1 := run1_pop_nil prog (o + 4) T (o + 13) (o + 5) (o + 5) (hf 4 _ rfl) y1 hT1
    have hD1 : y1 D = d := by rw [hy.2.2.2 D (nsym A D hAD) hDT]; exact hd
    have hl0 : lgF k a.length = 0 := lgF_small k a.length h2
    refine Exists.intro (hsL a + 1) (Exists.intro y1 (And.intro ?_ (And.intro
      (runs_seq prog (hsL a) 1 o (o + 4) (o + 13) x y1 y1 hy.1 s1) (And.intro hy.2.1 (And.intro hT1 (And.intro ?_
      (fun i i1 _ i3 => hy.2.2.2 i i1 i3)))))))
    · rw [hl0]
      have e : (0 + 1) * (5 * k + 12) = 5 * k + 12 := by lib_nat
      rw [e]
      have hs := hsL_le a
      have h4 : hsL a + 1 <= 2 * 1 + 2 + 1 := Nat.add_le_add_right (Nat.le_trans hs (Nat.add_le_add_right (Nat.mul_le_mul_left 2 h2) 2)) 1
      exact Nat.le_trans h4 (Nat.le_trans (Nat.le_add_left 5 7) (Nat.le_add_left 12 (5 * k)))
    · rw [hl0, hD1]
      rfl

/-- **LG computes the fuel-bounded structural log of |A| into D, in (lg + 1)(5 k + 12) steps.** -/
theorem lg_run (prog : List Ins) (o A D T : Nat) (hf : Frag prog o (lgP A D T))
    (hAD : Nat.beq A D = false) (hAT : Nat.beq A T = false) (hDT : Nat.beq D T = false) :
    forall (k : Nat) (a d : List Bool) (x : Nat -> List Bool), x A = a -> x D = d -> x T = [] -> a.length <= k ->
      LgOut prog o A D T k a d x
  | k, [], d, x, ha, hd, hT, _ => lg_small prog o A D T hf hAD hAT hDT k [] d x ha hd hT rfl (Nat.zero_le 1)
  | k, [v], d, x, ha, hd, hT, _ => lg_small prog o A D T hf hAD hAT hDT k [v] d x ha hd hT rfl (Nat.le_refl 1)
  | 0, _ :: _ :: a', _, _, _, _, _, hk => absurd hk (Nat.not_succ_le_zero _)
  | k + 1, v :: w :: a', d, x, ha, hd, hT, hk => by
    cases half_run prog o A T (frag_half prog o A D T hf) hAT (v :: w :: a') [] x ha hT with
    | intro y1 hy =>
      have hT1 : y1 T = true :: (List.replicate (hv a'.length) true ++ []) := by rw [hy.2.2.1]; rfl
      have hD1 : y1 D = d := by rw [hy.2.2.2 D (nsym A D hAD) hDT]; exact hd
      have s1 := run1_pop_cons prog (o + 4) T (o + 13) (o + 5) (o + 5) (hf 4 _ rfl) y1 true _ hT1
      rw [Found.Pnp2349.bsel_same] at s1
      have hD2 : upd y1 T (List.replicate (hv a'.length) true ++ []) D = d := by
        rw [upd_other y1 T D _ hDT]; exact hD1
      have s2 := run1_push prog (o + 5) D true (hf 5 _ rfl) (upd y1 T (List.replicate (hv a'.length) true ++ []))
      rw [hD2] at s2
      generalize hy2 : upd y1 T (List.replicate (hv a'.length) true ++ []) = y2 at s1 s2
      generalize hy3 : upd y2 D (true :: d) = y3 at s2
      have h3T : y3 T = List.replicate (hv a'.length) true := by
        rw [← hy3, upd_other y2 D T _ (nsym D T hDT), ← hy2, upd_same, Found.Pnp2360.app_nil2]
      have h3A : y3 A = [] := by
        rw [← hy3, upd_other y2 D A _ hAD, ← hy2, upd_other y1 T A _ hAT]; exact hy.2.1
      have h3D : y3 D = true :: d := by rw [← hy3, upd_same]
      cases mvall_run prog (o + 6) T A (frag_mv prog o A D T hf) (nsym A T hAT) (y3 T) (y3 A) y3 rfl rfl with
      | intro y4 h4 =>
        have s4 := run1_push prog (o + 6 + 5) A true (hf 11 _ rfl) y4
        have s5 := run1_jmp prog (o + 6 + 5 + 1) o (hf 12 _ rfl) (upd y4 A (true :: y4 A))
        generalize hy5 : upd y4 A (true :: y4 A) = y5 at s4 s5
        have h5A : y5 A = List.replicate (hv a'.length + 1) true := by
          rw [← hy5, upd_same, h4.2.2.1, h3T, h3A, revApp_rep, Found.Pnp2360.app_nil2]
          rfl
        have h5D : y5 D = true :: d := by
          rw [← hy5, upd_other y4 A D _ (nsym A D hAD), h4.2.2.2 D hDT (nsym A D hAD), h3D]
        have h5T : y5 T = [] := by
          rw [← hy5, upd_other y4 A T _ (nsym A T hAT), h4.2.1]
        have hlen : (y5 A).length <= k := by
          rw [h5A, len_rep]
          exact Nat.le_trans (Nat.succ_le_succ (Found.Pnp2291.hv_le a'.length)) (Nat.le_of_succ_le_succ hk)
        cases lg_run prog o A D T hf hAD hAT hDT k (y5 A) (true :: d) y5 rfl h5D h5T hlen with
        | intro N' hN =>
          cases hN with
          | intro y hy' =>
            have hr : lgF k (y5 A).length = lgF k (hv a'.length + 1) := by rw [h5A, len_rep]
            refine Exists.intro (hsL (v :: w :: a') + (1 + (1 + ((3 * (y3 T).length + 1) + (1 + (1 + N'))))))
              (Exists.intro y (And.intro ?_ (And.intro ?_ (And.intro hy'.2.2.1 (And.intro hy'.2.2.2.1 (And.intro ?_ ?_))))))
            · have hN' := hy'.1
              rw [hr] at hN'
              have hm : (y3 T).length <= a'.length := by
                rw [h3T, len_rep]; exact Found.Pnp2291.hv_le a'.length
              exact lg_arith _ _ a'.length k _ N' (hsL_le (v :: w :: a')) hm (Nat.le_trans (Nat.le_refl _) hk) hN'
            · exact runs_seq prog _ _ o (o + 4) (o + 13) x y1 y hy.1
                (runs_seq prog 1 _ (o + 4) (o + 5) (o + 13) y1 y2 y s1
                  (runs_seq prog 1 _ (o + 5) (o + 6) (o + 13) y2 y3 y s2
                    (runs_seq prog _ _ (o + 6) (o + 6 + 5) (o + 13) y3 y4 y h4.1
                      (runs_seq prog 1 _ (o + 6 + 5) (o + 6 + 5 + 1) (o + 13) y4 y5 y s4
                        (runs_seq prog 1 _ (o + 6 + 5 + 1) o (o + 13) y5 y5 y s5 hy'.2.1)))))
            · rw [hy'.2.2.2.2.1, hr, rep_mid]
              rfl
            · intro i i1 i2 i3
              rw [hy'.2.2.2.2.2 i i1 i2 i3, ← hy5, upd_other y4 A i _ i1, h4.2.2.2 i i3 i1, ← hy3,
                upd_other y2 D i _ i2, ← hy2, upd_other y1 T i _ i3, hy.2.2.2 i i1 i3]

end Found.Pnp3467

#print axioms Found.Pnp3467.lgF_small
#print axioms Found.Pnp3467.revApp_rep
#print axioms Found.Pnp3467.len_rep
#print axioms Found.Pnp3467.lg_arith
#print axioms Found.Pnp3467.frag_half
#print axioms Found.Pnp3467.frag_mv
#print axioms Found.Pnp3467.lg_small
#print axioms Found.Pnp3467.lg_run

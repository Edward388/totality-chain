/-
  lib/acc/AccSumTools.lean — T46 shared library, P vs NP cell 5' (round 1191, ladder U4 tools of slice_unc).
  Sums over {0,1}^n (sumV, Int; sumN, Nat):
    sumV_swap (exchange of two sums), delta_sum, inv_walsh (sum_m fhat(m) eps m x = 2^n f x),
    shift_inv (x -> x xor y), flip_inv / flip_invN (x -> complement), Mm_Mm (Mm is an involution in even length),
    Mm_inv / Mm_invN (reindexing a sum by Mm), ip_comm, eps_comm, par_flip, cnt_flip.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccGBent
namespace LibAccSumTools
open LibAccWalsh3 LibAccB2Walsh LibAccB2Aff LibAccSpars LibAccE2Polar LibAccGBent

theorem sumV_swap (k : Nat) : ∀ (n : Nat) (F : List Bool → List Bool → Int),
    sumV n (fun x => sumV k (fun y => F x y)) = sumV k (fun y => sumV n (fun x => F x y))
  | 0, _ => rfl
  | n + 1, F => by
    show sumV n (fun x => sumV k (fun y => F (false :: x) y)) + sumV n (fun x => sumV k (fun y => F (true :: x) y)) =
      sumV k (fun y => sumV n (fun x => F (false :: x) y) + sumV n (fun x => F (true :: x) y))
    rw [sumV_swap k n (fun x y => F (false :: x) y), sumV_swap k n (fun x y => F (true :: x) y), sumV_add]

theorem ip_comm : ∀ (a b : List Bool), a.length = b.length → ip a b = ip b a
  | [], [], _ => rfl
  | [], _ :: _, h => Nat.noConfusion h
  | _ :: _, [], h => Nat.noConfusion h
  | s :: a, t :: b, h => by
    show pxor (s && t) (ip a b) = pxor (t && s) (ip b a)
    rw [ip_comm a b (Nat.succ.inj h)]; cases s <;> cases t <;> rfl

theorem eps_comm (a b : List Bool) (h : a.length = b.length) : eps a b = eps b a := by
  unfold eps; rw [ip_comm a b h]

theorem delta_sum : ∀ (n : Nat) (f : List Bool → Int) (x : List Bool), x.length = n →
    sumV n (fun y => cond (eqB y x) (f y) 0) = f x
  | 0, f, [], _ => by show cond true (f []) 0 = f []; rfl
  | 0, _, _ :: _, h => Nat.noConfusion h
  | _ + 1, _, [], h => Nat.noConfusion h
  | n + 1, f, false :: x, h => by
    show sumV n (fun y => cond (eqB y x) (f (false :: y)) 0) +
      sumV n (fun _ => (0 : Int)) = f (false :: x)
    rw [delta_sum n (fun y => f (false :: y)) x (Nat.succ.inj h)]
    rw [sumV_zero]; generalize f (false :: x) = z; lib_int
  | n + 1, f, true :: x, h => by
    show sumV n (fun _ => (0 : Int)) +
      sumV n (fun y => cond (eqB y x) (f (true :: y)) 0) = f (true :: x)
    rw [delta_sum n (fun y => f (true :: y)) x (Nat.succ.inj h)]
    rw [sumV_zero]; generalize f (true :: x) = z; lib_int

/-- **Walsh inversion.** -/
theorem inv_walsh (n : Nat) (f : List Bool → Int) (x : List Bool) (hx : x.length = n) :
    sumV n (fun m => sumV n (fun y => f y * eps m y) * eps m x) = P2 n * f x := by
  have e1 : sumV n (fun m => sumV n (fun y => f y * eps m y) * eps m x) =
      sumV n (fun m => sumV n (fun y => f y * (eps m y * eps m x))) :=
    sumV_congr n _ _ (fun m _ => by
      rw [show sumV n (fun y => f y * eps m y) * eps m x = eps m x * sumV n (fun y => f y * eps m y) by
        generalize sumV n (fun y => f y * eps m y) = s; generalize eps m x = e; lib_int, ← sumV_mul]
      exact sumV_congr n _ _ (fun y _ => by generalize f y = a; generalize eps m y = b; generalize eps m x = c; lib_int))
  rw [e1, sumV_swap]
  have e2 : sumV n (fun y => sumV n (fun m => f y * (eps m y * eps m x))) =
      sumV n (fun y => P2 n * cond (eqB y x) (f y) 0) :=
    sumV_congr n _ _ (fun y hy => by
      rw [sumV_mul, sumV_congr n (fun m => eps m y * eps m x) (fun m => eps y m * eps x m)
        (fun m hm => by rw [eps_comm m y (by rw [hm, hy]), eps_comm m x (by rw [hm, hx])]), orth n y x hy hx]
      cases eqB y x
      · show f y * 0 = P2 n * 0; generalize f y = a; lib_int
      · show f y * P2 n = P2 n * f y; generalize f y = a; generalize P2 n = p; lib_int)
  rw [e2, sumV_mul, delta_sum n f x hx]

theorem len_lx2 (x y : List Bool) (h : x.length = y.length) : (lx x y).length = x.length := len_lx x y h

theorem split1 (c : Bool) (z : Int) : z = cond c 0 z + cond c z 0 := by
  cases c
  · show z = z + 0; lib_int
  · show z = 0 + z; lib_int

theorem split1N (c : Bool) (z : Nat) : z = cond c 0 z + cond c z 0 := by
  cases c
  · show z = z + 0; rfl
  · show z = 0 + z; exact (Nat.zero_add z).symm

/-- **Translation invariance.** -/
theorem shift_inv : ∀ (n : Nat) (F : List Bool → Int) (y : List Bool), y.length = n →
    sumV n (fun x => F (lx x y)) = sumV n F
  | 0, F, [], _ => rfl
  | 0, _, _ :: _, h => Nat.noConfusion h
  | _ + 1, _, [], h => Nat.noConfusion h
  | n + 1, F, false :: y, h => by
    show sumV n (fun x => F (false :: lx x y)) + sumV n (fun x => F (true :: lx x y)) =
      sumV n (fun x => F (false :: x)) + sumV n (fun x => F (true :: x))
    rw [shift_inv n (fun x => F (false :: x)) y (Nat.succ.inj h), shift_inv n (fun x => F (true :: x)) y (Nat.succ.inj h)]
  | n + 1, F, true :: y, h => by
    show sumV n (fun x => F (true :: lx x y)) + sumV n (fun x => F (false :: lx x y)) =
      sumV n (fun x => F (false :: x)) + sumV n (fun x => F (true :: x))
    rw [shift_inv n (fun x => F (false :: x)) y (Nat.succ.inj h), shift_inv n (fun x => F (true :: x)) y (Nat.succ.inj h)]
    generalize sumV n (fun x => F (false :: x)) = a; generalize sumV n (fun x => F (true :: x)) = b; lib_int

/-- **Flip invariance** (Int and Nat sums). -/
theorem flip_inv : ∀ (n : Nat) (F : List Bool → Int), sumV n (fun x => F (flipAll x)) = sumV n F
  | 0, _ => rfl
  | n + 1, F => by
    show sumV n (fun x => F (true :: flipAll x)) + sumV n (fun x => F (false :: flipAll x)) =
      sumV n (fun x => F (false :: x)) + sumV n (fun x => F (true :: x))
    rw [flip_inv n (fun x => F (true :: x)), flip_inv n (fun x => F (false :: x))]
    generalize sumV n (fun x => F (false :: x)) = a; generalize sumV n (fun x => F (true :: x)) = b; lib_int

theorem flip_invN : ∀ (n : Nat) (F : List Bool → Nat), sumN n (fun x => F (flipAll x)) = sumN n F
  | 0, _ => rfl
  | n + 1, F => by
    show sumN n (fun x => F (true :: flipAll x)) + sumN n (fun x => F (false :: flipAll x)) =
      sumN n (fun x => F (false :: x)) + sumN n (fun x => F (true :: x))
    rw [flip_invN n (fun x => F (true :: x)), flip_invN n (fun x => F (false :: x)), Nat.add_comm]

theorem cnt_flip : ∀ x : List Bool, cntB (flipAll x) + cntB x = x.length
  | [] => rfl
  | false :: x => by
    show cntB (flipAll x) + 1 + cntB x = x.length + 1
    rw [Nat.add_right_comm, cnt_flip x]
  | true :: x => by
    show cntB (flipAll x) + (cntB x + 1) = x.length + 1
    rw [← Nat.add_assoc, cnt_flip x]

theorem par_flip (x : List Bool) (hn : par x.length = false) : par (cntB (flipAll x)) = par (cntB x) := by
  have h := cnt_flip x
  have e : par (cntB (flipAll x) + cntB x) = false := by rw [h]; exact hn
  rw [par_add] at e
  revert e; generalize par (cntB (flipAll x)) = p; generalize par (cntB x) = q
  cases p <;> cases q <;> intro e <;> first | rfl | exact Bool.noConfusion e

theorem flip_flip : ∀ x : List Bool, flipAll (flipAll x) = x
  | [] => rfl
  | b :: x => by show (!!b) :: flipAll (flipAll x) = b :: x; rw [flip_flip x]; cases b <;> rfl

theorem len_flipAll : ∀ x : List Bool, (flipAll x).length = x.length := len_flip

/-- Mm is an involution when the length is even. -/
theorem Mm_Mm (x : List Bool) (hn : par x.length = false) : Mm (Mm x) = x := by
  unfold Mm
  cases hp : par (cntB x)
  · show cond (par (cntB x)) (flipAll x) x = x; rw [hp]; rfl
  · show cond (par (cntB (flipAll x))) (flipAll (flipAll x)) (flipAll x) = x
    rw [par_flip x hn, hp, flip_flip]; rfl

/-- **Reindexing by Mm** (Int sums, even length). -/
theorem Mm_inv (n : Nat) (hn : par n = false) (F : List Bool → Int) : sumV n (fun x => F (Mm x)) = sumV n F := by
  have split : ∀ G : List Bool → Int, sumV n G =
      sumV n (fun x => cond (par (cntB x)) 0 (G x)) + sumV n (fun x => cond (par (cntB x)) (G x) 0) := by
    intro G
    rw [← sumV_add]
    exact sumV_congr n _ _ (fun x _ => split1 (par (cntB x)) (G x))
  rw [split (fun x => F (Mm x)), split F]
  have h1 : sumV n (fun x => cond (par (cntB x)) 0 (F (Mm x))) = sumV n (fun x => cond (par (cntB x)) 0 (F x)) :=
    sumV_congr n _ _ (fun x _ => by unfold Mm; cases par (cntB x) <;> rfl)
  have h2 : sumV n (fun x => cond (par (cntB x)) (F (Mm x)) 0) = sumV n (fun x => cond (par (cntB x)) (F x) 0) := by
    rw [sumV_congr n (fun x => cond (par (cntB x)) (F (Mm x)) 0) (fun x => cond (par (cntB (flipAll x))) (F (flipAll x)) 0)
      (fun x hx => by
        have := par_flip x (by rw [hx]; exact hn)
        unfold Mm; rw [this]; cases par (cntB x) <;> rfl)]
    exact flip_inv n (fun x => cond (par (cntB x)) (F x) 0)
  rw [h1, h2]

/-- **Reindexing by Mm** (Nat sums). -/
theorem Mm_invN (n : Nat) (hn : par n = false) (F : List Bool → Nat) : sumN n (fun x => F (Mm x)) = sumN n F := by
  have split : ∀ G : List Bool → Nat, sumN n G =
      sumN n (fun x => cond (par (cntB x)) 0 (G x)) + sumN n (fun x => cond (par (cntB x)) (G x) 0) := by
    intro G
    rw [← sumN_add]
    exact sumN_congr n _ _ (fun x _ => split1N (par (cntB x)) (G x))
  rw [split (fun x => F (Mm x)), split F]
  have h1 : sumN n (fun x => cond (par (cntB x)) 0 (F (Mm x))) = sumN n (fun x => cond (par (cntB x)) 0 (F x)) :=
    sumN_congr n _ _ (fun x _ => by unfold Mm; cases par (cntB x) <;> rfl)
  have h2 : sumN n (fun x => cond (par (cntB x)) (F (Mm x)) 0) = sumN n (fun x => cond (par (cntB x)) (F x) 0) := by
    rw [sumN_congr n (fun x => cond (par (cntB x)) (F (Mm x)) 0) (fun x => cond (par (cntB (flipAll x))) (F (flipAll x)) 0)
      (fun x hx => by
        have := par_flip x (by rw [hx]; exact hn)
        unfold Mm; rw [this]; cases par (cntB x) <;> rfl)]
    exact flip_invN n (fun x => cond (par (cntB x)) (F x) 0)
  rw [h1, h2]

end LibAccSumTools

#print axioms LibAccSumTools.sumV_swap
#print axioms LibAccSumTools.ip_comm
#print axioms LibAccSumTools.eps_comm
#print axioms LibAccSumTools.delta_sum
#print axioms LibAccSumTools.inv_walsh
#print axioms LibAccSumTools.shift_inv
#print axioms LibAccSumTools.flip_inv
#print axioms LibAccSumTools.flip_invN
#print axioms LibAccSumTools.cnt_flip
#print axioms LibAccSumTools.par_flip
#print axioms LibAccSumTools.flip_flip
#print axioms LibAccSumTools.Mm_Mm
#print axioms LibAccSumTools.Mm_inv
#print axioms LibAccSumTools.Mm_invN
#print axioms LibAccSumTools.len_lx2
#print axioms LibAccSumTools.len_flipAll
#print axioms LibAccSumTools.split1
#print axioms LibAccSumTools.split1N

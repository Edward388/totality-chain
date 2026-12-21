/-
  lib/acc/AccEwProb.lean — T46 shared library, P vs NP cell 4 (A3-EW), attack A5f: probabilistic low-degree
  approximation hits dense circuits on the low-weight words, with no shift. Ps is a list of F_2-degree-D functions
  (a probabilistic polynomial written out) such that at every point x at most E of them differ from C at x. If
  8·E < |Ps|, 2·|lw ell D|·E ≤ |Ps| and C is true on at least a quarter of the cube, then C is true on some word of
  lw ell D (prob_hit): at least half of Ps agree with C on all of lw; if C were false on lw these would be false on lw,
  hence (lowwt_hit) false everywhere, and the total disagreement would exceed |cube|·E.
    sumS_add', swap_sum          sums over two lists commute
    bv_any_le, cnt_bridge        counting helpers
    prob_hit                     the theorem above
    lw_one, lw_mono, lw_big      |lw ell D| ≥ 2^D when D ≤ ell
    prob_wall                    E ≥ 1, D ≤ ell, 2·|lw ell D|·E ≤ |Ps| ⇒ 2^(D+1) ≤ |Ps|: the error E/|Ps| must be
                                 below 2^(−(D+1)); Razborov–Smolensky reaches error 2^(−e) only with degree ≥ e per
                                 layer, so with one layer the requirement is met only when e > D ≥ e — the exact block.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccEwMulti

namespace LibAccEwProb
open LibAccSmallBias LibAccFqRounds LibAccUnionL LibAccEwSplit LibAccEwHit LibAccEwSZ LibAccEwLowWt LibAccEwMulti

abbrev bv := LibAccMultilin.bv

theorem sumS_add' {X : Type} (S T : X → Nat) : ∀ l : List X, sumS (fun a => S a + T a) l = sumS S l + sumS T l
  | [] => rfl
  | a :: l => by
    show S a + T a + sumS (fun a => S a + T a) l = S a + sumS S l + (T a + sumS T l)
    rw [sumS_add' S T l]; generalize S a = p; generalize T a = q; generalize sumS S l = u; generalize sumS T l = v; lib_nat

/-- **Sums over two lists commute.** -/
theorem swap_sum {X Y : Type} (g : X → Y → Nat) (Ys : List Y) : ∀ Xs : List X,
    sumS (fun x => sumS (fun y => g x y) Ys) Xs = sumS (fun y => sumS (fun x => g x y) Xs) Ys
  | [] => by
    show 0 = sumS (fun y => sumS (fun x => g x y) ([] : List X)) Ys
    have e : ∀ Ys' : List Y, sumS (fun y => sumS (fun x => g x y) ([] : List X)) Ys' = 0 := by
      intro Ys'; induction Ys' with
      | nil => rfl
      | cons _ _ ih => show 0 + _ = 0; rw [ih]
    rw [e]
  | x :: Xs => by
    show sumS (fun y => g x y) Ys + sumS (fun x => sumS (fun y => g x y) Ys) Xs =
      sumS (fun y => g x y + sumS (fun x => g x y) Xs) Ys
    rw [sumS_add', swap_sum g Ys Xs]

theorem bv_any_le (f : List Bool → Bool) : ∀ l : List (List Bool), bv (anyB f l) ≤ sumS (fun w => bv (f w)) l
  | [] => Nat.le_refl 0
  | w :: l => by
    show bv (f w || anyB f l) ≤ bv (f w) + sumS (fun w => bv (f w)) l
    exact Nat.le_trans (bv_or _ _) (Nat.add_le_add_left (bv_any_le f l) _)

theorem cnt_bridge (C : List Bool → Bool) : ∀ ws : List (List Bool), cntT C ws = sumS (fun w => bv (C w)) ws
  | [] => rfl
  | w :: ws => by
    show cntT C ws + (match C w with | true => 1 | false => 0) = bv (C w) + sumS (fun w => bv (C w)) ws
    rw [cnt_bridge C ws]
    cases C w
    · exact (Nat.zero_add _).symm.trans rfl
    · exact Nat.add_comm _ _

theorem sum_le_all (ell E : Nat) (S : List Bool → Nat) (h : ∀ x : List Bool, x.length = ell → S x ≤ E) :
    ∀ ws : List (List Bool), AllLen ell ws → sumS S ws ≤ sumS (fun _ => E) ws
  | [], _ => Nat.le_refl 0
  | w :: ws, ⟨hw, hs⟩ => Nat.add_le_add (h w hw) (sum_le_all ell E S h ws hs)

/-- disagreement of P and C at x. -/
def dis (C P : List Bool → Bool) (x : List Bool) : Bool := xor (P x) (C x)

/-- P agrees with C on all of W. -/
def agB (C : List Bool → Bool) (W : List (List Bool)) (P : List Bool → Bool) : Bool := !anyB (dis C P) W

theorem one_split (b : Bool) : 1 = bv b + bv (!b) := by cases b <;> rfl

theorem false_on (C P : List Bool → Bool) : ∀ W : List (List Bool), anyB (dis C P) W = false → anyB C W = false →
    anyB P W = false
  | [], _, _ => rfl
  | w :: W, h1, h2 => by
    have h1' : (dis C P w || anyB (dis C P) W) = false := h1
    have h2' : (C w || anyB C W) = false := h2
    cases hc : C w with
    | true => rw [hc] at h2'; exact Bool.noConfusion h2'
    | false =>
      rw [hc] at h2'
      cases hd : dis C P w with
      | true => rw [hd] at h1'; exact Bool.noConfusion h1'
      | false =>
        rw [hd] at h1'
        have hp : P w = false := by
          have : xor (P w) (C w) = false := hd
          rw [hc] at this; revert this; cases P w <;> intro t
          · rfl
          · exact Bool.noConfusion t
        show (P w || anyB P W) = false
        rw [hp, false_on C P W h1' h2']; rfl

theorem dis_sum_false (C P : List Bool → Bool) : ∀ ws : List (List Bool), anyB P ws = false →
    sumS (fun x => bv (dis C P x)) ws = sumS (fun x => bv (C x)) ws
  | [], _ => rfl
  | w :: ws, h => by
    have h' : (P w || anyB P ws) = false := h
    cases hp : P w with
    | true => rw [hp] at h'; exact Bool.noConfusion h'
    | false =>
      rw [hp] at h'
      show bv (xor (P w) (C w)) + _ = bv (C w) + _
      rw [hp, dis_sum_false C P ws h']
      cases C w <;> rfl

/-- **Probabilistic approximation hits dense circuits on the low-weight words.** -/
theorem prob_hit (ell D E : Nat) (C : List Bool → Bool) (Ps : List (List Bool → Bool))
    (hdeg : AllQ (fun P => DegB ell D P) Ps)
    (hpt : ∀ x : List Bool, x.length = ell → sumS (fun P => bv (dis C P x)) Ps ≤ E)
    (h8 : 8 * E < Ps.length) (h2 : 2 * ((lw ell D).length * E) ≤ Ps.length)
    (hd : Dense C ell) : anyB C (lw ell D) = true := by
  cases hC : anyB C (lw ell D) with
  | true => rfl
  | false =>
    exfalso
    -- the number A of P agreeing with C on lw
    have hA : Ps.length ≤ sumS (fun P => bv (agB C (lw ell D) P)) Ps + (lw ell D).length * E := by
      have s1 : sumS (fun _ => 1) Ps = sumS (fun P => bv (agB C (lw ell D) P)) Ps + sumS (fun P => bv (!agB C (lw ell D) P)) Ps := by
        rw [← sumS_add']; exact sumS_congr (fun P => one_split _) Ps
      have s2 : sumS (fun P => bv (!agB C (lw ell D) P)) Ps ≤ sumS (fun P => sumS (fun w => bv (dis C P w)) (lw ell D)) Ps :=
        sumS_le (fun P => by
          show bv (!!anyB (dis C P) (lw ell D)) ≤ _
          have t := bv_any_le (dis C P) (lw ell D)
          revert t; cases anyB (dis C P) (lw ell D) <;> intro t <;> exact t) Ps
      have s3 : sumS (fun P => sumS (fun w => bv (dis C P w)) (lw ell D)) Ps ≤ (lw ell D).length * E := by
        rw [← swap_sum (fun w P => bv (dis C P w))]
        refine Nat.le_trans (sum_le_all ell E _ hpt _ (lw_all ell D)) (Nat.le_of_eq ?_)
        rw [sumS_const, len_sum]
      rw [← len_sum Ps, s1]
      exact Nat.add_le_add_left (Nat.le_trans s2 s3) _
    -- total disagreement over the cube
    have hT : sumS (fun P => sumS (fun x => bv (dis C P x)) (cube ell)) Ps ≤ 2 ^ ell * E := by
      rw [← swap_sum (fun x P => bv (dis C P x))]
      refine Nat.le_trans (sum_le_all ell E _ hpt _ (LibAccEwAvg.all_cube ell)) (Nat.le_of_eq ?_)
      rw [sumS_const, len_sum, LibAccEwAvg.len_cube]
    have hL : ∀ Ps' : List (List Bool → Bool), AllQ (fun P => DegB ell D P) Ps' →
        sumS (fun P => bv (agB C (lw ell D) P)) Ps' * cntT C (cube ell) ≤
          sumS (fun P => sumS (fun x => bv (dis C P x)) (cube ell)) Ps' := by
      intro Ps' hd'
      induction Ps' with
      | nil => exact Nat.le_of_eq (Nat.zero_mul _)
      | cons P Ps' ih =>
        show (bv (agB C (lw ell D) P) + sumS _ Ps') * cntT C (cube ell) ≤ sumS (fun x => bv (dis C P x)) (cube ell) + sumS _ Ps'
        have e : ∀ a b K : Nat, (a + b) * K = a * K + b * K := fun a b K => by lib_nat
        rw [e]
        refine Nat.add_le_add ?_ (ih hd'.2)
        cases ha : agB C (lw ell D) P with
        | false => show 0 * _ ≤ _; rw [Nat.zero_mul]; exact Nat.zero_le _
        | true =>
          have hn : anyB (dis C P) (lw ell D) = false := by
            have : (!anyB (dis C P) (lw ell D)) = true := ha
            revert this; cases anyB (dis C P) (lw ell D) <;> intro t
            · rfl
            · exact Bool.noConfusion t
          have hPl := false_on C P _ hn hC
          have hPc : anyB P (cube ell) = false := by
            cases hq : anyB P (cube ell) with
            | false => rfl
            | true => rw [lowwt_hit ell D P hd'.1 hq] at hPl; exact Bool.noConfusion hPl
          rw [dis_sum_false C P _ hPc, ← cnt_bridge]
          exact Nat.le_of_eq (Nat.one_mul _)
    have hAC := Nat.le_trans (hL Ps hdeg) hT
    have hP0 : 0 < 2 ^ ell := Nat.lt_of_lt_of_le Nat.zero_lt_one (LibAccEwParam.one_le_pow 2 (Nat.le_succ 1) ell)
    generalize sumS (fun P => bv (agB C (lw ell D) P)) Ps = A at hA hAC
    generalize (lw ell D).length * E = mE at hA h2
    have hd' : 2 ^ ell ≤ 4 * cntT C (cube ell) := hd
    generalize cntT C (cube ell) = K at hAC hd'
    generalize Ps.length = N at hA h2 h8
    generalize 2 ^ ell = P at hT hAC hd' hP0
    have hN : N ≤ 2 * A := by
      have t1 : N + N ≤ (A + mE) + (A + mE) := Nat.add_le_add hA hA
      have t2 : (A + mE) + (A + mE) = 2 * A + 2 * mE := by lib_nat
      have t3 : 2 * A + 2 * mE ≤ 2 * A + N := Nat.add_le_add_left h2 _
      exact LibAccEwGreedy.le_of_add_r N (Nat.le_trans t1 (Nat.le_trans (Nat.le_of_eq t2) t3))
    have c1 : N * P ≤ 2 * A * (4 * K) := Nat.mul_le_mul hN hd'
    have c2 : 2 * A * (4 * K) = 8 * (A * K) := by lib_nat
    have c3 : 8 * (A * K) ≤ 8 * (P * E) := Nat.mul_le_mul_left 8 hAC
    have c4 : 8 * (P * E) < N * P := by
      have : 8 * E * P < N * P := Nat.mul_lt_mul_of_pos_right h8 hP0
      exact Nat.lt_of_le_of_lt (Nat.le_of_eq (by lib_nat)) this
    exact Nat.lt_irrefl _ (Nat.lt_of_le_of_lt (Nat.le_trans c1 (Nat.le_trans (Nat.le_of_eq c2) c3)) c4)

theorem lw_one : ∀ ell, (lw ell 0).length = 1
  | 0 => rfl
  | ell + 1 => by show (consL false (lw ell 0)).length = 1; rw [LibAccEwAvg.len_consL]; exact lw_one ell

theorem lw_mono : ∀ ell d, (lw ell d).length ≤ (lw ell (d + 1)).length
  | 0, _ => Nat.le_refl 1
  | ell + 1, 0 => by
    show (consL false (lw ell 0)).length ≤ (consL false (lw ell 1) ++ consL true (lw ell 0)).length
    rw [LibAccCodeCost.len_app, LibAccEwAvg.len_consL, LibAccEwAvg.len_consL, LibAccEwAvg.len_consL]
    exact Nat.le_trans (lw_mono ell 0) (Nat.le_add_right _ _)
  | ell + 1, d + 1 => by
    show (consL false (lw ell (d + 1)) ++ consL true (lw ell d)).length ≤
      (consL false (lw ell (d + 2)) ++ consL true (lw ell (d + 1))).length
    rw [LibAccCodeCost.len_app, LibAccEwAvg.len_consL, LibAccEwAvg.len_consL, LibAccCodeCost.len_app, LibAccEwAvg.len_consL, LibAccEwAvg.len_consL]
    exact Nat.add_le_add (lw_mono ell (d + 1)) (lw_mono ell d)

/-- **The low-weight list has at least 2^D words.** -/
theorem lw_big : ∀ ell D, D ≤ ell → 2 ^ D ≤ (lw ell D).length
  | _, 0, _ => by rw [lw_one]; exact Nat.le_refl 1
  | 0, _ + 1, h => absurd h (Nat.not_succ_le_zero _)
  | ell + 1, D + 1, h => by
    show 2 ^ D * 2 ≤ (consL false (lw ell (D + 1)) ++ consL true (lw ell D)).length
    rw [LibAccCodeCost.len_app, LibAccEwAvg.len_consL, LibAccEwAvg.len_consL]
    have h1 := lw_big ell D (Nat.le_of_succ_le_succ h)
    have h2 := Nat.le_trans h1 (lw_mono ell D)
    exact Nat.le_trans (Nat.le_of_eq (Nat.mul_two _)) (Nat.add_le_add h2 h1)

/-- **The wall: the error must be below 2^(−(D+1)).** -/
theorem prob_wall (ell D E N : Nat) (hE : 1 ≤ E) (hD : D ≤ ell) (h : 2 * ((lw ell D).length * E) ≤ N) :
    2 ^ (D + 1) ≤ N := by
  have h1 := lw_big ell D hD
  have h2 : (lw ell D).length ≤ (lw ell D).length * E := Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm) (Nat.mul_le_mul_left _ hE)
  show 2 ^ D * 2 ≤ N
  exact Nat.le_trans (Nat.le_trans (Nat.le_of_eq (Nat.mul_comm _ _)) (Nat.mul_le_mul_left 2 (Nat.le_trans h1 h2))) h

end LibAccEwProb

#print axioms LibAccEwProb.sumS_add'
#print axioms LibAccEwProb.swap_sum
#print axioms LibAccEwProb.bv_any_le
#print axioms LibAccEwProb.cnt_bridge
#print axioms LibAccEwProb.sum_le_all
#print axioms LibAccEwProb.one_split
#print axioms LibAccEwProb.false_on
#print axioms LibAccEwProb.dis_sum_false
#print axioms LibAccEwProb.prob_hit
#print axioms LibAccEwProb.lw_one
#print axioms LibAccEwProb.lw_mono
#print axioms LibAccEwProb.lw_big
#print axioms LibAccEwProb.prob_wall

/-
  T330 piece 3643. found/Pnp3643 -- H67 route (i), UConv step u2e-2: a call block that passes its input unchanged.
  callAtD of Pnp3580 calls F on false :: v. The decider D of UDecP has to be called on the input itself, so callX z s
  A T C U F moves register A through T into the relocated input register 13 + s, runs the relocated F, moves the answer
  from 16 + s through T into U, and clears the call registers (the call of Pnp3577 after two moves). callX_len gives its
  end; callX_run (by Pnp3639.callT_out): when D is known by one run on y within B steps, the block takes at most
  2 (3 |y| + 1) + callD |y| B (maxR D + 17) steps, leaves the answer of D in U, empties A and C and every relocated
  register, and keeps every other register below s.
    * callX, callX_len, callX_run.
  Lean 4 core only, proofs by hand, no axioms.
-/
import found.Pnp3639
import found.Pnp3580

namespace Found.Pnp3643
set_option autoImplicit false
open Found.Pnp3 (PE pe)
open Found.Pnp20 (Ins Cfg move revApp)
open Found.Pnp21 (Frag Runs runs_seq shift)
open Found.Pnp59 (inpR)
open Found.Pnp67 (relocP)
open Found.Pnp68 (Inside)
open Found.Owf127 (maxR)
open Found.Owf129 (Sub sub_app_l sub_app_r sub_frag)
open Found.Owf169 (clrA rng)
open Found.Owf148 (mvR)
open Found.Pnp56 (beq_lt beq_gt beq_add_r)
open Found.Pnp3391 (sub_at len5 len_clr)
open Found.Pnp3577 (callD)

/-- a call block at z that runs F on the content of A and leaves the answer in U. -/
def callX (z s A T C U : Nat) (F : List Ins) : List Ins :=
  (move A T).map (shift z) ++ ((move T (13 + s)).map (shift (z + 5)) ++
  ((relocP s F).map (shift (z + 10)) ++
  ((move (16 + s) T).map (shift (z + 10 + F.length)) ++ ((move T U).map (shift (z + 10 + F.length + 5)) ++
  clrA (z + 10 + F.length + 10) (C :: rng s (maxR F + 17))))))

theorem callX_len (z s A T C U : Nat) (F : List Ins) :
    z + (callX z s A T C U F).length = z + 10 + F.length + 10 + (maxR F + 17 + 1) := by
  unfold callX
  rw [Found.Pnp2467.len_app, len5, Found.Pnp2467.len_app, len5, Found.Pnp2467.len_app, Found.Pnp3580.len_rel,
    Found.Pnp2467.len_app, len5, Found.Pnp2467.len_app, len5, len_clr]
  show z + (5 + (5 + (F.length + (5 + (5 + (maxR F + 17 + 1)))))) = z + 10 + F.length + 10 + (maxR F + 17 + 1)
  lib_nat

/-- **the plain call block leaves the answer of D on y in U.** -/
theorem callX_run (D : List Ins) (y : List Bool) (n B : Nat) (xf : Nat -> List Bool) (hn : n <= B)
    (hr : Runs D n 0 (inpR y) D.length xf) (hin : Inside D n (Cfg.mk 0 (inpR y)))
    (prog : List Ins) (z s A T C U : Nat) (hsub : Sub prog z (callX z s A T C U D))
    (hAs : A < s) (hTs : T < s) (hCs : C < s) (hUs : U < s)
    (hAT : Nat.beq A T = false) (hAC : Nat.beq A C = false) (hAU : Nat.beq A U = false)
    (hCT : Nat.beq C T = false) (hCU : Nat.beq C U = false) (hTU : Nat.beq T U = false)
    (x : Nat -> List Bool) (xA : x A = y) (xT : x T = []) (xC : x C = []) (xU : x U = [])
    (xs : forall d, x (d + s) = []) :
    Exists fun N => Exists fun R' =>
      N <= (3 * y.length + 1) + (3 * y.length + 1) + callD y.length B (maxR D + 17) /\
      Runs prog N z x (z + 10 + D.length + 10 + (maxR D + 17 + 1)) R' /\
      R' U = xf 16 /\ (forall d, R' (d + s) = []) /\ R' C = [] /\ R' A = [] /\
      (forall i, i < s -> Nat.beq i A = false -> Nat.beq i T = false -> Nat.beq i C = false -> Nat.beq i U = false ->
        R' i = x i) := by
  unfold callX at hsub
  have h1 := sub_app_r prog z _ _ hsub
  rw [len5] at h1
  have h2 := sub_app_r prog _ _ _ h1
  rw [len5] at h2
  have h3 := sub_app_r prog _ _ _ h2
  rw [Found.Pnp3580.len_rel] at h3
  have h4 := sub_app_r prog _ _ _ h3
  rw [len5] at h4
  have h5 := sub_app_r prog _ _ _ h4
  rw [len5] at h5
  have f1 : Frag prog z (move A T) := sub_frag prog z _ (sub_app_l prog z _ _ hsub)
  have f2 : Frag prog (z + 5) (move T (13 + s)) := sub_frag prog (z + 5) _ (sub_app_l prog _ _ _ h1)
  have fb : Frag prog (z + 10) (relocP s D) := sub_frag prog (z + 10) _ (sub_at prog _ _ _ (sub_app_l prog _ _ _ h2) rfl)
  have fm1 : Frag prog (z + 10 + D.length) (move (16 + s) T) :=
    sub_frag prog _ _ (sub_at prog _ _ _ (sub_app_l prog _ _ _ h3) rfl)
  have fm2 : Frag prog (z + 10 + D.length + 5) (move T U) :=
    sub_frag prog _ _ (sub_at prog _ _ _ (sub_app_l prog _ _ _ h4) rfl)
  have hc : Sub prog (z + 10 + D.length + 10) (clrA (z + 10 + D.length + 10) (C :: rng s (maxR D + 17))) :=
    sub_at prog _ _ _ h5 rfl
  have bT13 : Nat.beq T (13 + s) = false := beq_lt T _ (Nat.lt_of_lt_of_le hTs (Nat.le_add_left s 13))
  match mvR prog z A T f1 hAT y x xA xT with
  | ⟨R1, r1, h1T, h1A, h1o⟩ =>
  have h1s : R1 (13 + s) = [] := by
    rw [h1o _ (beq_gt _ A (Nat.lt_of_lt_of_le hAs (Nat.le_add_left s 13)))
      (beq_gt _ T (Nat.lt_of_lt_of_le hTs (Nat.le_add_left s 13)))]
    exact xs 13
  match mvR prog (z + 5) T (13 + s) f2 bT13 (revApp y []) R1 h1T h1s with
  | ⟨R2, r2, h2s, h2T, h2o⟩ =>
  have hR : forall i, R2 (i + s) = inpR y i := by
    intro i
    cases hb : Nat.beq i 13 with
    | true =>
      have ei : i = 13 := Found.Pnp115.beq_eq i 13 hb
      rw [ei, h2s, Found.Owf125.rev_rev y]
      rfl
    | false =>
      have bT : Nat.beq (i + s) T = false := beq_gt _ T (Nat.lt_of_lt_of_le hTs (Nat.le_add_left s i))
      have b13 : Nat.beq (i + s) (13 + s) = false := by rw [beq_add_r]; exact hb
      have bA : Nat.beq (i + s) A = false := beq_gt _ A (Nat.lt_of_lt_of_le hAs (Nat.le_add_left s i))
      rw [h2o _ bT b13, h1o _ bA bT, xs i]
      show [] = Found.Pnp20.selR (Nat.beq i 13) y []
      rw [hb]
      rfl
  have bC13 : Nat.beq C (13 + s) = false := beq_lt C _ (Nat.lt_of_lt_of_le hCs (Nat.le_add_left s 13))
  have bU13 : Nat.beq U (13 + s) = false := beq_lt U _ (Nat.lt_of_lt_of_le hUs (Nat.le_add_left s 13))
  have bA13 : Nat.beq A (13 + s) = false := beq_lt A _ (Nat.lt_of_lt_of_le hAs (Nat.le_add_left s 13))
  have bCA : Nat.beq C A = false := Found.Pnp70.nsym A C hAC
  have bUA : Nat.beq U A = false := Found.Pnp70.nsym A U hAU
  have bUT : Nat.beq U T = false := Found.Pnp70.nsym T U hTU
  have hC2 : R2 C = [] := by rw [h2o C hCT bC13, h1o C bCA hCT, xC]
  have hU2 : R2 U = [] := by rw [h2o U bUT bU13, h1o U bUA bUT, xU]
  match Found.Pnp3639.callT_out D y n B xf hn hr hin prog (z + 10) C s T U hCs hTs hUs hCT hCU hTU fb fm1 fm2 hc
    R2 hR hC2 h2T hU2 with
  | ⟨N3, R', hN3, r3, hU', hs', hC', ho'⟩ =>
  have hA' : R' A = [] := by rw [ho' A hAs hAC hAU, h2o A hAT bA13, h1A]
  refine ⟨(3 * y.length + 1) + (3 * (revApp y []).length + 1) + N3, R', ?_,
    runs_seq prog _ N3 z (z + 10) _ x R2 R' (runs_seq prog _ _ z (z + 5) (z + 10) x R1 R2 r1 r2) r3,
    hU', hs', hC', hA', ?_⟩
  · rw [Found.Owf147.len_revApp_nil]
    exact Nat.add_le_add_left hN3 _
  · intro i hi biA biT biC biU
    have bi13 : Nat.beq i (13 + s) = false := beq_lt i _ (Nat.lt_of_lt_of_le hi (Nat.le_add_left s 13))
    rw [ho' i hi biC biU, h2o i biT bi13, h1o i biA biT]

end Found.Pnp3643

#print axioms Found.Pnp3643.callX_len
#print axioms Found.Pnp3643.callX_run

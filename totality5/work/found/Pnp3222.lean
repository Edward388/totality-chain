/-
  T330 piece 3222. found/Pnp3222 -- H67 route (i), MagU piece MU3c-28b-6r15c-2: the hypothesis hpb from the state shape
  alone. Every entry y of a coded list satisfies 2|y| <= |cList ys| (mem_cList2), so in a state with SShP every candidate
  has length at most |s| (ys_mem_shP). With pt_code_shP (Pnp3221) every candidate's point code is at most 37|s| + 6, and
  hpb_shP (Pnp3219) gives the hypothesis hpb of cf_loopG5 (Pnp3213) with QM := x and QP := 37x + 6 (hpb_full).
    * mem_cList2, ys_mem_shP, pt_le, hpb_full.
  CIC dependence: none.
-/
import found.Pnp3221
namespace Found.Pnp3222
set_option autoImplicit false
open Found.Pnp4 (enc)
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Pnp614 (cList)
open Found.Pnp3078 (xsS c0S ysS)
open Found.Pnp3102 (usOf2)
open Found.Pnp3108 (ptL)
open Found.Pnp3192 (TP)
open Found.Pnp3208 (SShP)

theorem e2 (a b : Nat) : 2 * a <= a + a + 2 + b := by
  have e : a + a + 2 + b = 2 * a + (2 + b) := by lib_nat
  rw [e]; exact Nat.le_add_right _ _

theorem e2t (a b c : Nat) (h : 2 * a <= c) : 2 * a <= b + b + 2 + c :=
  Nat.le_trans h (Nat.le_add_left _ _)

/-- **an entry of a coded list is at most half as long as the code.** -/
theorem mem_cList2 (y : List Bool) : forall ys : List (List Bool), List.Mem y ys -> 2 * y.length <= (cList (fun x => x) ys).length
  | [], h => nomatch h
  | a :: ys, h => by
    show 2 * y.length <= (enc a (cList (fun x => x) ys)).length
    rw [Found.Owf140.enc_len]
    cases h with
    | head => exact e2 _ _
    | tail _ h' => exact e2t _ _ _ (mem_cList2 y ys h')

/-- **every candidate of a state with SShP is at most |s| long.** -/
theorem ys_mem_shP (s : List Bool) (h : SShP s) (y : List Bool) (hy : List.Mem y (ysS s)) : y.length <= s.length :=
  match Found.Pnp3217.invL_shP s h with
  | ⟨Bd, M, ys, cR, hL⟩ => by
    rw [(Found.Pnp3088.dec_invL Bd _ ys cR s hL).2] at hy
    match hL with
    | ⟨_, hs, _⟩ =>
      rw [hs, Found.Pnp3084.inp_len]
      exact Found.Pnp3092.ar3 _ _ _ _ _ (mem_cList2 y ys hy)

theorem pt_le (a L : Nat) (h : a <= L) : (18 * a + 2) + (18 * a + 2) + 2 + L <= 37 * L + 6 := by
  have e : 37 * L + 6 = (18 * L + 2) + (18 * L + 2) + 2 + L := by lib_nat
  rw [e]
  have h18 : 18 * a + 2 <= 18 * L + 2 := Nat.add_le_add_right (Nat.mul_le_mul_left 18 h) 2
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add h18 h18) 2) L

/-- **the hypothesis hpb of cf_loopG5 from the state shape alone.** -/
theorem hpb_full (qf : List Bool -> List Bool) (s : List Bool) (h : SShP s) :
    forall p, List.Mem p (usOf2 qf (ptL (P := .list .bool) (fun z => z)) (c0S s) (xsS s) (ysS s)) ->
      p.1.length <= s.length /\ (cV (vc TP p.2)).length <= 37 * s.length + 6 :=
  Found.Pnp3219.hpb_shP qf _ s h _ (fun y hy =>
    Nat.le_trans (Found.Pnp3221.pt_code_shP s h y) (pt_le _ _ (ys_mem_shP s h y hy)))

end Found.Pnp3222

#print axioms Found.Pnp3222.e2
#print axioms Found.Pnp3222.e2t
#print axioms Found.Pnp3222.mem_cList2
#print axioms Found.Pnp3222.ys_mem_shP
#print axioms Found.Pnp3222.pt_le
#print axioms Found.Pnp3222.hpb_full

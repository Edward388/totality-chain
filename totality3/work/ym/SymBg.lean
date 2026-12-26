/-
  ym/SymBg — T45, CL1-b3, step 4b, route 3, step 3-5b1g: the spread flux on a box with arbitrary sides, and on the symmetric box.
  The background of ym/TwoBg, abelian rotations that carry the flux of the planes (1,2) and (0,3), written for the boxes of ym/GBox.
    bg         the links; f1 and f2 are the flux sequences of the two planes
    bg_def     the signed defect of a plaquette is at most 2 t1² in the plane (1,2), 2 t2² in the plane (0,3), and 0 in the other planes
    sym_exist  **on the box 2^k, 2^k, 2^k, 2^k, k ≥ 1, such a background exists with t1 = t2 = 2/4^k**
    sym_act    **its signed action is at most 16, for every k**
  Status: 16 is not the best constant.  With rotations closer to the exact angle the action of the spread flux tends to π² = 9.87 in
  double precision; that sharper bound is not proved here.
  Lean 4 core only, no axioms.
-/
import ym.TwoBg
import ym.GainBox

namespace SymBg

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.RatORing SphPos
open TwistGap SheetSum RectStokes TwistBox RotCross TorLink TwoBg
open GBox (nx InS stG stG_in)
open LatKer (ss)
open SU2Char (cN)

/-- **the links of the spread flux** -/
def bg (f1 f2 : Nat → Q × Q) (s z : St) : Nat → H4 Q
  | 0 => em (u0 f2 s.1 z.1 z.2.2.2)
  | 1 => em (u0 f1 s.2.1 z.2.1 z.2.2.1)
  | 2 => em (u1 f1 s.2.1 z.2.1 z.2.2.1)
  | _ + 3 => em (u1 f2 s.1 z.1 z.2.2.2)

theorem bg_un (f1 f2 : Nat → Q × Q) (h1 : ∀ i, nq (f1 i) = ratR.one) (h2 : ∀ i, nq (f2 i) = ratR.one) (s z : St) : ∀ μ, qn ratR (bg f1 f2 s z μ) = ratR.one
  | 0 => em_un _ (un_u0 f2 h2 _ _ _)
  | 1 => em_un _ (un_u0 f1 h1 _ _ _)
  | 2 => em_un _ (un_u1 f1 h1 _ _ _)
  | _ + 3 => em_un _ (un_u1 f2 h2 _ _ _)

/-- the plaquette of the background -/
def bp (f1 f2 : Nat → Q × Q) (s z : St) (p : Nat × Nat) : H4 Q :=
  p4 (bg f1 f2 s z p.1) (bg f1 f2 s (nx s z p.1) p.2) (bg f1 f2 s (nx s z p.2) p.1) (bg f1 f2 s z p.2)

/-- the signed defect -/
def bd (f1 f2 : Nat → Q × Q) (s z : St) (p : Nat × Nat) : Q := ratR.add ratR.one (ratR.neg (ratR.mul (sg BoxFlux.FF z p) (bp f1 f2 s z p).w))

/-- **the defects of the background** -/
theorem bg_def (s : St) (t1 t2 : Q) (M1 M2 : Nat) (n0 : 0 < s.1) (n1 : 0 < s.2.1) (P1 : Pp (fs (rr t1) M1) (s.2.2.1 * s.2.1) = I1) (P2 : Pp (fs (rr t2) M2) (s.2.2.2 * s.1) = I1)
    (D1 : ∀ i, ratO.le (ratR.add ratR.one (ratR.neg (gs (rr t1) M1 i).1)) (tt t1)) (D2 : ∀ i, ratO.le (ratR.add ratR.one (ratR.neg (gs (rr t2) M2 i).1)) (tt t2))
    (z : St) (hz : InS s z) (p : Nat × Nat) (hp : p ∈ pls) : ratO.le (bd (fs (rr t1) M1) (fs (rr t2) M2) s z p) (dp (tt t1) (tt t2) p) := by
  have u1' := un_fs (rr t1) (rr_un t1) M1
  have u2' := un_fs (rr t2) (rr_un t2) M2
  have fl : ∀ a b : Q × Q, nq a = ratR.one → nq b = ratR.one → ratO.le (ratR.add ratR.one (ratR.neg (ratR.mul ratR.one (p4 (em a) (em b) (em a) (em b)).w))) ratR.zero := fun a b ha hb => by
    rw [em_p4, show (em (pl a b a b)).w = ratR.one from pl_comm a b ha hb]
    exact R2aAbs.leq ratR ratO _ _ (by lib_ring)
  refine RpPlaq.pls_all (fun p => ratO.le (bd (fs (rr t1) M1) (fs (rr t2) M2) s z p) (dp (tt t1) (tt t2) p))
    (fl _ _ (un_u0 _ u2' _ _ _) (un_u0 _ u1' _ _ _)) (fl _ _ (un_u0 _ u2' _ _ _) (un_u1 _ u1' _ _ _)) ?_ ?_ (fl _ _ (un_u0 _ u1' _ _ _) (un_u1 _ u2' _ _ _)) (fl _ _ (un_u1 _ u1' _ _ _) (un_u1 _ u2' _ _ _)) p hp
  · show ratO.le (ratR.add ratR.one (ratR.neg (ratR.mul (BoxFlux.sgn (Nat.beq z.1 0 && Nat.beq z.2.2.2 0)) (p4 (em _) (em _) (em _) (em _)).w))) (tt t2)
    rw [em_p4]
    have t := tor (fs (rr t2) M2) u2' s.1 s.2.2.2 z.1 z.2.2.2 hz.1 hz.2.2.2 P2
    refine ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ ?_) (D2 (z.2.2.2 * s.1 + z.1))
    rw [← fs_sg (rr t2) M2 s.1 n0 z.1 z.2.2.2, ← t]
    rfl
  · show ratO.le (ratR.add ratR.one (ratR.neg (ratR.mul (BoxFlux.sgn (Nat.beq z.2.1 0 && Nat.beq z.2.2.1 0)) (p4 (em _) (em _) (em _) (em _)).w))) (tt t1)
    rw [em_p4]
    have t := tor (fs (rr t1) M1) u1' s.2.1 s.2.2.1 z.2.1 z.2.2.1 hz.2.1 hz.2.2.1 P1
    refine ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ ?_) (D1 (z.2.2.1 * s.2.1 + z.2.1))
    rw [← fs_sg (rr t1) M1 s.2.1 n1 z.2.1 z.2.2.1, ← t]
    rfl

/-! ## the symmetric box -/

/-- 2/4^k -/
def wk (k : Nat) : Q := ratR.add (vk k) (vk k)

/-- **the background on the symmetric box** -/
theorem sym_exist (i : Nat) : ∃ f1 f2 : Nat → Q × Q, (∀ j, nq (f1 j) = ratR.one) ∧ (∀ j, nq (f2 j) = ratR.one) ∧
    ∀ z p, InS (GainBox.qb (i + 1)) z → p ∈ pls → ratO.le (bd f1 f2 (GainBox.qb (i + 1)) z p) (dp (tt (wk (i + 1))) (tt (wk (i + 1))) p) := by
  obtain ⟨m, e⟩ := RatLow.pw_suc i
  have n : 2 ^ (i + 1) = (m + 1) * 2 := by
    show 2 ^ i * 2 = _
    rw [e]
  have v := vk_mul (i + 1)
  have v0 := vk_nn (i + 1)
  have a1 : 2 ^ (i + 1) * 2 ^ (i + 1) = (2 * m * m + 4 * m + 1 + 1) + (2 * m * m + 4 * m + 1 + 1) := by
    rw [n]
    lib_nat
  have b1 : ratO.le ratR.one (ratR.mul (cN ratR (2 * m * m + 4 * m + 1 + 1)) (wk (i + 1))) := by
    rw [← SU2CharExp.cN_mul, a1, SU2Char.cN_add] at v
    refine R2aAbs.leq ratR ratO _ _ (v.symm.trans ?_)
    unfold wk
    generalize cN ratR (2 * m * m + 4 * m + 1 + 1) = x
    generalize vk (i + 1) = y
    lib_ring
  obtain ⟨M, P, U, D⟩ := flux (wk (i + 1)) (UVRec.nn_add ratR ratO _ _ v0 v0) _ b1
  rw [← a1] at P
  have pz : 0 < 2 ^ (i + 1) := by
    rw [n]
    exact Nat.succ_pos _
  exact ⟨_, _, U, U, fun z p hz hp => bg_def (GainBox.qb (i + 1)) _ _ M M pz pz P P D D z hz p hp⟩

/-! ## the action -/

theorem ss_le {A : Type} (f g : A → Q) : ∀ l : List A, (∀ a, a ∈ l → ratO.le (f a) (g a)) → ratO.le (ss f l) (ss g l)
  | [], _ => ratO.le_refl _
  | a :: l, h => ratO.add_le_add _ _ _ _ (h a (List.Mem.head _)) (ss_le f g l (fun b hb => h b (List.Mem.tail _ hb)))

theorem ss_con (c : Q) : ∀ n, ss (fun _ => c) (rg n) = ratR.mul (cN ratR n) c
  | 0 => by
    show ratR.zero = ratR.mul ratR.zero c
    lib_ring
  | n + 1 => by
    show ratR.add c (ss (fun _ => c) (rg n)) = ratR.mul (ratR.add ratR.one (cN ratR n)) c
    rw [ss_con c n]
    lib_ring

/-- the signed action of the background -/
def ba (f1 f2 : Nat → Q × Q) (s : St) : Q := ss (fun z => ss (fun p => bd f1 f2 s z p) pls) (stG s)

/-- **the spread flux on the symmetric box has action at most 16** -/
theorem sym_act (i : Nat) : ∃ f1 f2 : Nat → Q × Q, (∀ j, nq (f1 j) = ratR.one) ∧ (∀ j, nq (f2 j) = ratR.one) ∧ ratO.le (ba f1 f2 (GainBox.qb (i + 1))) (cN ratR 16) := by
  obtain ⟨f1, f2, h1, h2, h⟩ := sym_exist i
  refine ⟨f1, f2, h1, h2, ratO.le_trans _ _ _ (ss_le _ (fun _ => ratR.add (tt (wk (i + 1))) (tt (wk (i + 1)))) _ (fun z hz =>
    ratO.le_trans _ _ _ (ss_le _ (dp (tt (wk (i + 1))) (tt (wk (i + 1)))) _ (fun p hp => h z p (stG_in _ _ hz) hp)) (R2aAbs.leq ratR ratO _ _ ?_))) (R2aAbs.leq ratR ratO _ _ ?_)⟩
  · generalize tt (wk (i + 1)) = a
    show ratR.add ratR.zero (ratR.add ratR.zero (ratR.add a (ratR.add a (ratR.add ratR.zero (ratR.add ratR.zero ratR.zero))))) = ratR.add a a
    lib_ring
  · rw [GBox.ss_st]
    show ss (fun _ => ss (fun _ => ss (fun _ => ss (fun _ => _) (rg (2 ^ (i + 1)))) (rg (2 ^ (i + 1)))) (rg (2 ^ (i + 1)))) (rg (2 ^ (i + 1))) = _
    rw [ss_con, ss_con, ss_con, ss_con]
    have q := vk_mul (i + 1)
    unfold wk
    generalize cN ratR (2 ^ (i + 1)) = n at q ⊢
    generalize vk (i + 1) = v at q ⊢
    refine Eq.trans (b := ratR.mul (cN ratR 16) (ratR.mul (ratR.mul (ratR.mul n n) v) (ratR.mul (ratR.mul n n) v))) ?_ (by rw [q]; lib_ring)
    rw [show cN ratR 16 = ratR.mul (cN ratR 4) (cN ratR 4) from SU2CharExp.cN_mul ratR 4 4,
      show cN ratR 4 = ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one ratR.zero))) from rfl]
    unfold tt
    lib_ring

end SymBg

#print axioms SymBg.bg_un
#print axioms SymBg.bg_def
#print axioms SymBg.sym_exist
#print axioms SymBg.sym_act

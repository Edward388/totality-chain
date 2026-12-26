/-
  ym/TwoBg — T45, CL1-b3, step 4a2 (iii): a background of the doubly twisted box whose action is bounded uniformly in the side.  Abelian
  rational rotations carry the flux of the plane (1,2) spread over 4^k plaquettes and the flux of the plane (0,3) spread over 2·4^k.
    plaq5     the signed plaquette of W·U is a product of four conjugates of links of U and the signed plaquette of W
    plaq5_low 1 − s re(plaquette of W·U) ≤ 5 (Σ_{four links} (1 − re U_l) + (1 − s re(plaquette of W)))
    wb_def    1 − s re(plaquette of W) is at most 2 t1² in the plane (1,2), 2 t2² in the plane (0,3) and 0 in the other planes
    def_sum   **the sum of these bounds over the box is 20 for t1 = 2/4^k, t2 = 1/4^k**
    exist     the background exists on every box of side 2^k, k ≥ 1
  Lean 4 core only, no axioms.
-/
import ym.TorLink

namespace TwoBg

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.RatORing SphPos
open TwistGap SheetSum RectStokes TwistBox RpPlaq BoxFlux RotCross TorLink
open SU2Char (cN)

/-! ## one plaquette -/

theorem qcc (a : H4 Q) : qc ratR (qc ratR a) = a := by
  apply h4_ext
  · rfl
  · show ratR.neg (ratR.neg a.v.x) = a.v.x
    lib_ring
  · show ratR.neg (ratR.neg a.v.y) = a.v.y
    lib_ring
  · show ratR.neg (ratR.neg a.v.z) = a.v.z
    lib_ring

theorem can' (g x : H4 Q) (h : qn ratR g = ratR.one) : qm ratR g (qm ratR (qc ratR g) x) = x := by
  rw [← qm_assoc, inv_r ratR g h, one_qm]

/-- the plaquette of four quaternions -/
def p4 (a b c d : H4 Q) : H4 Q := qm ratR (qm ratR (qm ratR a b) (qc ratR c)) (qc ratR d)

theorem plaq5 (a b c d U1 U2 U3 U4 : H4 Q) (s : Q) (ha : qn ratR a = ratR.one) (hb : qn ratR b = ratR.one) (hc : qn ratR c = ratR.one) :
    qs ratR s (p4 (qm ratR a U1) (qm ratR b U2) (qm ratR c U3) (qm ratR d U4)) =
      prd ratR [qs ratR s (p4 a b c d),
        qm ratR (qm ratR (qm ratR (qm ratR a b) (qc ratR c)) (qc ratR U4)) (qc ratR (qm ratR (qm ratR a b) (qc ratR c))),
        qm ratR (qm ratR (qm ratR a b) (qc ratR U3)) (qc ratR (qm ratR a b)),
        qm ratR (qm ratR (qm ratR a b) U2) (qc ratR (qm ratR a b)), qm ratR (qm ratR a U1) (qc ratR a)] := by
  show _ = qm ratR (qm ratR (qm ratR (qm ratR (qm ratR (qo ratR) (qm ratR (qm ratR a U1) (qc ratR a))) (qm ratR (qm ratR (qm ratR a b) U2) (qc ratR (qm ratR a b))))
    (qm ratR (qm ratR (qm ratR a b) (qc ratR U3)) (qc ratR (qm ratR a b))))
    (qm ratR (qm ratR (qm ratR (qm ratR a b) (qc ratR c)) (qc ratR U4)) (qc ratR (qm ratR (qm ratR a b) (qc ratR c))))) (qs ratR s (p4 a b c d))
  rw [qs_r]
  refine congrArg (qs ratR s) ?_
  unfold p4
  rw [one_qm, qc_qm ratR (qm ratR a b) (qc ratR c), qcc, qc_qm ratR a b, qc_qm ratR c U3, qc_qm ratR d U4]
  repeat rw [qm_assoc]
  repeat rw [can ratR a _ ha]
  repeat rw [can ratR b _ hb]
  repeat rw [can' c _ hc]

/-- **one plaquette near any background** -/
theorem plaq5_low (a b c d U1 U2 U3 U4 : H4 Q) (s : Q) (hs : ratR.mul s s = ratR.one) (ha : qn ratR a = ratR.one) (hb : qn ratR b = ratR.one) (hc : qn ratR c = ratR.one)
    (hd : qn ratR d = ratR.one) (h1 : qn ratR U1 = ratR.one) (h2 : qn ratR U2 = ratR.one) (h3 : qn ratR U3 = ratR.one) (h4 : qn ratR U4 = ratR.one) :
    ratO.le (ratR.add ratR.one (ratR.neg (ratR.mul s (p4 (qm ratR a U1) (qm ratR b U2) (qm ratR c U3) (qm ratR d U4)).w)))
      (ratR.mul (cN ratR 5) (ratR.add (ratR.add (ratR.add (ratR.add (ratR.add ratR.one (ratR.neg U1.w)) (ratR.add ratR.one (ratR.neg U2.w))) (ratR.add ratR.one (ratR.neg U3.w))) (ratR.add ratR.one (ratR.neg U4.w)))
        (ratR.add ratR.one (ratR.neg (ratR.mul s (p4 a b c d).w))))) := by
  have hG := un_mul ratR a b ha hb
  have c' : ∀ q : H4 Q, qn ratR q = ratR.one → qn ratR (qc ratR q) = ratR.one := fun q h => by rw [qn_qc, h]
  have hK := un_mul ratR _ _ hG (c' c hc)
  have hP : ∀ x y z w : H4 Q, qn ratR x = ratR.one → qn ratR y = ratR.one → qn ratR z = ratR.one → qn ratR w = ratR.one → qn ratR (p4 x y z w) = ratR.one :=
    fun x y z w hx hy hz hw => un_mul ratR _ _ (un_mul ratR _ _ (un_mul ratR _ _ hx hy) (c' z hz)) (c' w hw)
  have hS : ∀ q : H4 Q, qn ratR q = ratR.one → qn ratR (qs ratR s q) = ratR.one := fun q h => by
    rw [qn_qs, hs, h]
    exact ratR.one_mul _
  have cj4 : ∀ g x : H4 Q, qn ratR g = ratR.one → qn ratR x = ratR.one → qn ratR (qm ratR (qm ratR g x) (qc ratR g)) = ratR.one := fun g x hg hx =>
    un_mul ratR _ _ (un_mul ratR _ _ hg hx) (c' g hg)
  have B0 := hS _ (hP a b c d ha hb hc hd)
  have L := sheet ratR ratO _ (fun q (hq : q ∈ [qs ratR s (p4 a b c d),
        qm ratR (qm ratR (qm ratR (qm ratR a b) (qc ratR c)) (qc ratR U4)) (qc ratR (qm ratR (qm ratR a b) (qc ratR c))),
        qm ratR (qm ratR (qm ratR a b) (qc ratR U3)) (qc ratR (qm ratR a b)),
        qm ratR (qm ratR (qm ratR a b) U2) (qc ratR (qm ratR a b)), qm ratR (qm ratR a U1) (qc ratR a)]) => by
    cases hq with
    | head => exact B0
    | tail _ hq => cases hq with
      | head => exact cj4 _ _ hK (c' U4 h4)
      | tail _ hq => cases hq with
        | head => exact cj4 _ _ hG (c' U3 h3)
        | tail _ hq => cases hq with
          | head => exact cj4 _ _ hG h2
          | tail _ hq => cases hq with
            | head => exact cj4 _ _ ha h1
            | tail _ hq => exact nomatch hq)
  rw [← plaq5 a b c d U1 U2 U3 U4 s ha hb hc, df_unit ratR _ (hS _ (hP _ _ _ _ (un_mul ratR _ _ ha h1) (un_mul ratR _ _ hb h2) (un_mul ratR _ _ hc h3) (un_mul ratR _ _ hd h4)))] at L
  change ratO.le _ (ratR.mul (cN ratR 5) (ratR.add (ratR.add (ratR.add (ratR.add (ratR.add ratR.zero (df ratR (qm ratR (qm ratR a U1) (qc ratR a))))
    (df ratR (qm ratR (qm ratR (qm ratR a b) U2) (qc ratR (qm ratR a b))))) (df ratR (qm ratR (qm ratR (qm ratR a b) (qc ratR U3)) (qc ratR (qm ratR a b)))))
    (df ratR (qm ratR (qm ratR (qm ratR (qm ratR a b) (qc ratR c)) (qc ratR U4)) (qc ratR (qm ratR (qm ratR a b) (qc ratR c)))))) (df ratR (qs ratR s (p4 a b c d))))) at L
  rw [df_conj ratR _ _ ha, df_conj ratR _ _ hG, df_conj ratR _ _ hG, df_conj ratR _ _ hK, BgPlaq.df_w U3 h3, BgPlaq.df_w U4 h4,
    df_unit ratR _ h1, df_unit ratR _ h2, df_unit ratR _ h3, df_unit ratR _ h4, df_unit ratR _ B0] at L
  generalize p4 (qm ratR a U1) (qm ratR b U2) (qm ratR c U3) (qm ratR d U4) = Z at L ⊢
  generalize p4 a b c d = Y at L ⊢
  have L' := UVRec.to_sub ratR ratO _ _ L
  change ratO.le ratR.zero (ratR.add (ratR.mul (cN ratR 5) (ratR.add (ratR.add (ratR.add (ratR.add (ratR.add ratR.zero (ratR.add (ratR.add ratR.one (ratR.neg U1.w)) (ratR.add ratR.one (ratR.neg U1.w))))
    (ratR.add (ratR.add ratR.one (ratR.neg U2.w)) (ratR.add ratR.one (ratR.neg U2.w)))) (ratR.add (ratR.add ratR.one (ratR.neg U3.w)) (ratR.add ratR.one (ratR.neg U3.w))))
    (ratR.add (ratR.add ratR.one (ratR.neg U4.w)) (ratR.add ratR.one (ratR.neg U4.w)))) (ratR.add (ratR.add ratR.one (ratR.neg (ratR.mul s Y.w))) (ratR.add ratR.one (ratR.neg (ratR.mul s Y.w))))))
    (ratR.neg (ratR.add (ratR.add ratR.one (ratR.neg (ratR.mul s Z.w))) (ratR.add ratR.one (ratR.neg (ratR.mul s Z.w)))))) at L'
  generalize ratR.mul s Z.w = X at L' ⊢
  generalize ratR.mul s Y.w = Y' at L' ⊢
  generalize cN ratR 5 = C at L' ⊢
  apply UVRec.of_sub ratR ratO
  apply B2Box.nn_cancel ratR ratO _ _ (ActLog.cN_pos 2 (Nat.succ_pos 1))
  refine ratO.le_trans _ _ _ L' (R2aAbs.leq ratR ratO _ _ ?_)
  show _ = ratR.mul (ratR.add ratR.one (ratR.add ratR.one ratR.zero)) _
  lib_ring

/-! ## the background -/

/-- a rotation as a quaternion -/
def em (x : Q × Q) : H4 Q := ⟨x.1, ⟨x.2, ratR.zero, ratR.zero⟩⟩

theorem em_un (x : Q × Q) (h : nq x = ratR.one) : qn ratR (em x) = ratR.one := by
  rw [← h]
  dsimp only [em, qn, nr, dot, nq]
  lib_ring

theorem em_p4 (a b c d : Q × Q) : p4 (em a) (em b) (em c) (em d) = em (pl a b c d) := by
  unfold p4
  apply h4_ext <;>
  · dsimp only [em, pl, cm, TorLink.cj, qm, qc, dot, cr, ad, ng, sc]
    lib_ring

/-- **the background**: f1 the fluxes of the plane (1,2), f2 those of the plane (0,3) -/
def wb (f1 f2 : Nat → Q × Q) (k : Nat) (z : St) : Nat → H4 Q
  | 0 => em (u0 f2 (2 ^ k) z.1 z.2.2.2)
  | 1 => em (u0 f1 (2 ^ k) z.2.1 z.2.2.1)
  | 2 => em (u1 f1 (2 ^ k) z.2.1 z.2.2.1)
  | _ + 3 => em (u1 f2 (2 ^ k) z.1 z.2.2.2)

theorem wb_un (f1 f2 : Nat → Q × Q) (h1 : ∀ i, nq (f1 i) = ratR.one) (h2 : ∀ i, nq (f2 i) = ratR.one) (k : Nat) (z : St) : ∀ μ, qn ratR (wb f1 f2 k z μ) = ratR.one
  | 0 => em_un _ (un_u0 f2 h2 _ _ _)
  | 1 => em_un _ (un_u0 f1 h1 _ _ _)
  | 2 => em_un _ (un_u1 f1 h1 _ _ _)
  | _ + 3 => em_un _ (un_u1 f2 h2 _ _ _)

/-- the plaquette of the background -/
def pb (f1 f2 : Nat → Q × Q) (k : Nat) (z : St) (p : Nat × Nat) : H4 Q :=
  p4 (wb f1 f2 k z p.1) (wb f1 f2 k (up k z p.1) p.2) (wb f1 f2 k (up k z p.2) p.1) (wb f1 f2 k z p.2)

/-- two commuting rotations -/
theorem pl_comm (a b : Q × Q) (ha : nq a = ratR.one) (hb : nq b = ratR.one) : (pl a b a b).1 = ratR.one := by
  refine Eq.trans (b := ratR.mul (nq a) (nq b)) ?_ (by rw [ha, hb]; exact ratR.one_mul _)
  dsimp only [pl, cm, TorLink.cj, nq]
  lib_ring

/-- the place 0 of the flux sequence is the corner of the torus -/
theorem fs_sg (r : Q × Q) (M n0 : Nat) (h0 : 0 < n0) : ∀ x y : Nat, ratR.mul (sgn (Nat.beq x 0 && Nat.beq y 0)) (fs r M (y * n0 + x)).1 = (gs r M (y * n0 + x)).1
  | 0, 0 => by
    rw [Nat.zero_mul]
    show ratR.mul (ratR.neg ratR.one) (ratR.neg (gs r M 0).1) = (gs r M 0).1
    lib_ring
  | 0, y + 1 => by
    obtain ⟨m, e⟩ : ∃ m, (y + 1) * n0 + 0 = m + 1 := by
      obtain ⟨j, e⟩ := TwPoin.ex_add 1 n0 h0
      refine ⟨(y + 1) * j + y, ?_⟩
      rw [e]
      lib_nat
    rw [e]
    show ratR.mul ratR.one (gs r M (m + 1)).1 = (gs r M (m + 1)).1
    lib_ring
  | x + 1, y => by
    show ratR.mul ratR.one (gs r M (y * n0 + x + 1)).1 = (gs r M (y * n0 + x + 1)).1
    lib_ring

/-- the bounds of the three kinds of planes -/
def dp (a b : Q) (p : Nat × Nat) : Q := cond (Nat.beq p.1 1 && Nat.beq p.2 2) a (cond (Nat.beq p.1 0 && Nat.beq p.2 3) b ratR.zero)

def tt (t : Q) : Q := ratR.add (ratR.mul t t) (ratR.mul t t)

/-- **the defects of the background** -/
theorem wb_def (k : Nat) (t1 t2 : Q) (M1 M2 : Nat) (P1 : Pp (fs (rr t1) M1) (2 ^ k * 2 ^ k) = I1) (P2 : Pp (fs (rr t2) M2) (2 ^ (k + 1) * 2 ^ k) = I1)
    (D1 : ∀ i, ratO.le (ratR.add ratR.one (ratR.neg (gs (rr t1) M1 i).1)) (tt t1)) (D2 : ∀ i, ratO.le (ratR.add ratR.one (ratR.neg (gs (rr t2) M2 i).1)) (tt t2))
    (z : St) (hz : InB k z) (p : Nat × Nat) (hp : p ∈ pls) :
    ratO.le (ratR.add ratR.one (ratR.neg (ratR.mul (sg FF z p) (pb (fs (rr t1) M1) (fs (rr t2) M2) k z p).w))) (dp (tt t1) (tt t2) p) := by
  have u1' := un_fs (rr t1) (rr_un t1) M1
  have u2' := un_fs (rr t2) (rr_un t2) M2
  obtain ⟨n, en⟩ := RatLow.pw_suc k
  have n0 : 0 < 2 ^ k := by rw [en]; exact Nat.succ_pos n
  have fl : ∀ a b : Q × Q, nq a = ratR.one → nq b = ratR.one → ratO.le (ratR.add ratR.one (ratR.neg (ratR.mul ratR.one (p4 (em a) (em b) (em a) (em b)).w))) ratR.zero := fun a b ha hb => by
    rw [em_p4, show (em (pl a b a b)).w = ratR.one from pl_comm a b ha hb]
    exact R2aAbs.leq ratR ratO _ _ (by lib_ring)
  refine pls_all (fun p => ratO.le (ratR.add ratR.one (ratR.neg (ratR.mul (sg FF z p) (pb (fs (rr t1) M1) (fs (rr t2) M2) k z p).w))) (dp (tt t1) (tt t2) p))
    (fl _ _ (un_u0 _ u2' _ _ _) (un_u0 _ u1' _ _ _)) (fl _ _ (un_u0 _ u2' _ _ _) (un_u1 _ u1' _ _ _)) ?_ ?_ (fl _ _ (un_u0 _ u1' _ _ _) (un_u1 _ u2' _ _ _)) (fl _ _ (un_u1 _ u1' _ _ _) (un_u1 _ u2' _ _ _)) p hp
  · show ratO.le (ratR.add ratR.one (ratR.neg (ratR.mul (sgn (Nat.beq z.1 0 && Nat.beq z.2.2.2 0)) (p4 (em _) (em _) (em _) (em _)).w))) (tt t2)
    rw [em_p4]
    have t := tor (fs (rr t2) M2) u2' (2 ^ k) (2 ^ (k + 1)) z.1 z.2.2.2 hz.1 hz.2.2.2 P2
    refine ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ ?_) (D2 (z.2.2.2 * 2 ^ k + z.1))
    rw [← fs_sg (rr t2) M2 (2 ^ k) n0 z.1 z.2.2.2, ← t]
    rfl
  · show ratO.le (ratR.add ratR.one (ratR.neg (ratR.mul (sgn (Nat.beq z.2.1 0 && Nat.beq z.2.2.1 0)) (p4 (em _) (em _) (em _) (em _)).w))) (tt t1)
    rw [em_p4]
    have t := tor (fs (rr t1) M1) u1' (2 ^ k) (2 ^ k) z.2.1 z.2.2.1 hz.2.1 hz.2.2.1 P1
    refine ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ ?_) (D1 (z.2.2.1 * 2 ^ k + z.2.1))
    rw [← fs_sg (rr t1) M1 (2 ^ k) n0 z.2.1 z.2.2.1, ← t]
    rfl

/-! ## the choice of the rotations -/

/-- 1/4^k -/
def vk (k : Nat) : Q := invQ (ratR.mul (cN ratR (2 ^ k)) (cN ratR (2 ^ k)))

theorem vk_mul (k : Nat) : ratR.mul (ratR.mul (cN ratR (2 ^ k)) (cN ratR (2 ^ k))) (vk k) = ratR.one := by
  obtain ⟨n, e⟩ := RatLow.pw_suc k
  have p : YMChain.Pos ratR ratO (ratR.mul (cN ratR (2 ^ k)) (cN ratR (2 ^ k))) := by
    rw [← SU2CharExp.cN_mul, e]
    exact ActLog.cN_pos _ (Nat.succ_le_succ (Nat.zero_le _))
  exact mul_invQ _ p.2

theorem vk_nn (k : Nat) : ratO.le ratR.zero (vk k) := by
  obtain ⟨n, e⟩ := RatLow.pw_suc k
  have p : YMChain.Pos ratR ratO (ratR.mul (cN ratR (2 ^ k)) (cN ratR (2 ^ k))) := by
    rw [← SU2CharExp.cN_mul, e]
    exact ActLog.cN_pos _ (Nat.succ_le_succ (Nat.zero_le _))
  exact (inv_pos _ p).1

/-- **the total defect is 20, uniformly in the side** -/
theorem def_sum (k : Nat) : SS k (fun _ p => dp (tt (ratR.add (vk k) (vk k))) (tt (vk k)) p) = cN ratR 20 := by
  unfold SS
  have e : ∀ a b : Q, sl (fun p => dp a b p) pls = ratR.add a b := fun a b => by
    show ratR.add ratR.zero (ratR.add ratR.zero (ratR.add b (ratR.add a (ratR.add ratR.zero (ratR.add ratR.zero ratR.zero))))) = ratR.add a b
    lib_ring
  rw [sl_ext _ _ _ (fun _ _ => e _ _), TwPoin.sl_sts, sl_con, sl_con, sl_con, sl_con]
  have h := vk_mul k
  have c2 : cN ratR (2 ^ (k + 1)) = ratR.mul (cN ratR (2 ^ k)) (cN ratR 2) := SU2CharExp.cN_mul ratR (2 ^ k) 2
  rw [c2]
  generalize cN ratR (2 ^ k) = n at h ⊢
  generalize vk k = v at h ⊢
  refine Eq.trans (b := ratR.mul (cN ratR 20) (ratR.mul (ratR.mul (ratR.mul n n) v) (ratR.mul (ratR.mul n n) v))) ?_ (by rw [h]; lib_ring)
  rw [show cN ratR 20 = ratR.mul (cN ratR 4) (cN ratR 5) from SU2CharExp.cN_mul ratR 4 5]
  show ratR.mul n (ratR.mul n (ratR.mul n (ratR.mul (ratR.mul n (ratR.add ratR.one (ratR.add ratR.one ratR.zero))) _))) =
    ratR.mul (ratR.mul (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one ratR.zero)))) (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one ratR.zero)))))) _
  unfold tt
  lib_ring

/-- **the background exists on every box of side 2^k, k ≥ 1** -/
theorem exist (i : Nat) : ∃ f1 f2 : Nat → Q × Q, (∀ j, nq (f1 j) = ratR.one) ∧ (∀ j, nq (f2 j) = ratR.one) ∧
    ∀ z p, InB (i + 1) z → p ∈ pls → ratO.le (ratR.add ratR.one (ratR.neg (ratR.mul (sg FF z p) (pb f1 f2 (i + 1) z p).w)))
      (dp (tt (ratR.add (vk (i + 1)) (vk (i + 1)))) (tt (vk (i + 1))) p) := by
  obtain ⟨m, e⟩ := RatLow.pw_suc i
  have n : 2 ^ (i + 1) = (m + 1) * 2 := by
    show 2 ^ i * 2 = _
    rw [e]
  have v := vk_mul (i + 1)
  have v0 := vk_nn (i + 1)
  have a1 : 2 ^ (i + 1) * 2 ^ (i + 1) = (2 * m * m + 4 * m + 1 + 1) + (2 * m * m + 4 * m + 1 + 1) := by
    rw [n]
    lib_nat
  have a2 : 2 ^ (i + 1) * 2 ^ (i + 1) = 4 * m * m + 8 * m + 3 + 1 := by
    rw [n]
    lib_nat
  have a3 : 2 ^ (i + 1 + 1) * 2 ^ (i + 1) = (4 * m * m + 8 * m + 3 + 1) + (4 * m * m + 8 * m + 3 + 1) := by
    show 2 ^ (i + 1) * 2 * 2 ^ (i + 1) = _
    rw [n]
    lib_nat
  have b1 : ratO.le ratR.one (ratR.mul (cN ratR (2 * m * m + 4 * m + 1 + 1)) (ratR.add (vk (i + 1)) (vk (i + 1)))) := by
    rw [← SU2CharExp.cN_mul, a1, SU2Char.cN_add] at v
    refine R2aAbs.leq ratR ratO _ _ (v.symm.trans ?_)
    generalize cN ratR (2 * m * m + 4 * m + 1 + 1) = x
    generalize vk (i + 1) = y
    lib_ring
  have b2 : ratO.le ratR.one (ratR.mul (cN ratR (4 * m * m + 8 * m + 3 + 1)) (vk (i + 1))) := by
    rw [← SU2CharExp.cN_mul, a2] at v
    exact R2aAbs.leq ratR ratO _ _ v.symm
  obtain ⟨M1, P1, U1, D1⟩ := flux (ratR.add (vk (i + 1)) (vk (i + 1))) (UVRec.nn_add ratR ratO _ _ v0 v0) _ b1
  obtain ⟨M2, P2, U2, D2⟩ := flux (vk (i + 1)) v0 _ b2
  rw [← a1] at P1
  rw [← a3] at P2
  exact ⟨_, _, U1, U2, fun z p hz hp => wb_def (i + 1) _ _ M1 M2 P1 P2 D1 D2 z hz p hp⟩

end TwoBg

#print axioms TwoBg.plaq5
#print axioms TwoBg.plaq5_low
#print axioms TwoBg.wb_def
#print axioms TwoBg.def_sum
#print axioms TwoBg.exist

/-
  ym/BmpMean — T45, CL1-b3 (Band0, region of BandP, step 47m-15cw): the exact mean of the product function of a cell (ym/LinkBmp) over the configurations of n links.
  g_b(x) = Π_i ((1 + re (b_i* x_i)) / 2)^k, b a configuration, the base of the cell.
    one_link   the mean over one link is the moment a_k = ∫ ((1 + re)/2)^k for every base, when the sum over one link is invariant and of a degree of at least k
    mean       **the mean of g_b over n links is a_k^n, for every base b**
    gf_pr      g_b is the function pr of ym/LinkBmp for the list of the links
    ck_1, lo   **0 ≤ a_k ≤ 1 ≤ (k + 1)² a_k**
  So the hypotheses of ym/FunAve on the means of the cell functions hold with V = V' = a_k^n in the box and in the doubled box.
  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.LinkBmp
import ym.RectStokes
import ym.LinkMass
import ym.ChiConv
import ym.FibCut
import ym.HaarSum
import ym.StepCost
import ym.BoxLow

namespace BmpMean

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec (to_sub of_cert nn_add)
open TwistGap (H4 V3 qm qc qn)
open GaussSum (sm)
open CellLoss (sm_cg)
open CubeMono (I I_c I_cg I_nn I_mo)
open PushProd (ww px I_pr I_fg)
open PolyInv (Ri Li)
open SliceGp (Un Cf unG cfG vl vl_un)
open LinkInv (Pd co wn ln wn_nn)
open PolyMap (pd_le pd_cg pd_c pd_ad pd_sc pd_mu)
open LinkIntegral (pwR)
open SU2Char (cN)
open WedgeLoss (hf)
open LinkMass (ck ck_b hh1)
open LinkBmp (o1 pr)

theorem half0 (x : Q) (h : ratR.add x x = ratR.one) : ratO.le ratR.zero x := by
  have s := SphPos.sq0 x
  refine ratO.le_trans _ _ _ (nn_add ratR ratO _ _ s s) (R2aAbs.leq ratR ratO _ _ ?_)
  refine Eq.trans (b := ratR.mul x (ratR.add x x)) (by lib_ring) ?_
  rw [h]
  lib_ring
theorem hf0 : ratO.le ratR.zero hf := half0 hf hh1

/-- (1 + t)/2 -/
def zf (t : Q) : Q := ratR.mul hf (ratR.add ratR.one t)

theorem zf_0 (t : Q) (h : ratO.le (ratR.neg t) ratR.one) : ratO.le ratR.zero (zf t) := by
  refine ratO.mul_nonneg _ _ hf0 (of_cert ratR ratO _ _ _ (to_sub ratR ratO _ _ h) ?_)
  lib_ring
theorem half1 (x t : Q) (hx : ratR.add x x = ratR.one) (h : ratO.le t ratR.one) : ratO.le (ratR.mul x (ratR.add ratR.one t)) ratR.one := by
  refine of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ (half0 x hx) (to_sub ratR ratO _ _ h)) ?_
  refine Eq.trans (b := ratR.add (ratR.add x x) (ratR.neg (ratR.mul x (ratR.add ratR.one t)))) (by rw [hx]) ?_
  lib_ring
theorem zf_1 (t : Q) (h : ratO.le t ratR.one) : ratO.le (zf t) ratR.one := half1 hf t hh1 h

theorem re_1 (q : H4 Q) (h : qn ratR q = ratR.one) : ratO.le q.w ratR.one := StepCost.re_le ratR ratO o1 q h
theorem re_m (q : H4 Q) (h : qn ratR q = ratR.one) : ratO.le (ratR.neg q.w) ratR.one := re_1 (SheetSum.qg ratR q) ((BoxLow.qn_g q).trans h)

/-! ## one link -/

theorem vs_0 : MPIdent.VarsLt 4 (mpV 0) := fun t ht v hv => by
  cases ht with
  | head =>
    cases hv with
    | head => decide
    | tail _ h => exact nomatch h
  | tail _ h => exact nomatch h

theorem pd_w : Pd 1 (fun u : Un ratR => u.1.w) :=
  ⟨mpV 0, vs_0, HaarSum.dg_v 0, fun u => (HaarSum.ev_v (co u.1) 0).symm⟩

theorem pd_z : Pd 1 (fun u : Un ratR => zf u.1.w) := pd_sc 1 hf _ (pd_ad 1 _ _ (pd_c 1 ratR.one) pd_w)

theorem pd_p : ∀ k, Pd k (fun u : Un ratR => pwR ratR (zf u.1.w) k)
  | 0 => pd_c 0 ratR.one
  | k + 1 => pd_mu k 1 _ _ (pd_p k) pd_z

section
variable (w : Un ratR → Q) (l : List (Un ratR)) (D : Nat) (w0 : ∀ u, ratO.le ratR.zero (w u)) (w1 : sm ratR w l = ratR.one)
  (hq : ∀ f, Pd D f → Ri ratR (unG ratR) w l f ∧ Li ratR (unG ratR) w l f) (hx : ChiExp.Exa w l D)

theorem ck_e (k : Nat) : I ratR w l (fun u => pwR ratR (zf u.1.w) k) = ck w l k :=
  I_cg ratR w l _ _ (fun u => (FibCut.pwe (zf u.1.w) k).symm)

/-- the function of one link with the base b -/
def g1 (k : Nat) (b x : Un ratR) : Q := pwR ratR (zf (qm ratR (qc ratR b.1) x.1).w) k

include hq in
/-- **one link** -/
theorem one_link (k : Nat) (hk : k ≤ D) (b : Un ratR) : I ratR w l (g1 k b) = ck w l k :=
  ((hq _ (pd_le k D hk _ (pd_p k))).2 ((unG ratR).iv b)).trans (ck_e w l k)

include w0 in
theorem ck_nn (k : Nat) : ratO.le ratR.zero (ck w l k) := by
  rw [← ck_e]
  exact I_nn ratR ratO w l w0 _ (fun u => GapIterR.pw_nn _ (zf_0 _ (re_m u.1 u.2)) k)

include w0 w1 in
theorem ck_1 (k : Nat) : ratO.le (ck w l k) ratR.one := by
  rw [← ck_e]
  refine ratO.le_trans _ _ _ (I_mo ratR ratO w l w0 _ (fun _ => ratR.one) (fun u => GapClose.pw_le_one _ (zf_0 _ (re_m u.1 u.2)) (zf_1 _ (re_1 u.1 u.2)) k)) (R2aAbs.leq ratR ratO _ _ ?_)
  refine Eq.trans (sm_cg ratR _ w (fun u => ?_) l) w1
  show ratR.mul (w u) ratR.one = w u
  generalize w u = x
  lib_ring

theorem h2k : ∀ k, ratR.mul (PolyCut.pw ratR hf k) (cN ratR (2 ^ k)) = ratR.one
  | 0 => by decide
  | k + 1 => by
    have e : cN ratR (2 ^ (k + 1)) = ratR.add (cN ratR (2 ^ k)) (cN ratR (2 ^ k)) := by
      rw [← SU2Char.cN_add, ← Nat.mul_two]
      rfl
    rw [e]
    refine Eq.trans (b := ratR.mul (ratR.add hf hf) (ratR.mul (PolyCut.pw ratR hf k) (cN ratR (2 ^ k)))) ?_ ?_
    · show ratR.mul (ratR.mul hf (PolyCut.pw ratR hf k)) (ratR.add (cN ratR (2 ^ k)) (cN ratR (2 ^ k))) = _
      generalize PolyCut.pw ratR hf k = a
      generalize cN ratR (2 ^ k) = c
      generalize hf = x
      lib_ring
    · rw [h2k k, hh1]
      exact ratR.one_mul _

include hx in
/-- **from below** -/
theorem lo (k : Nat) (hk : k ≤ D) : ratO.le ratR.one (ratR.mul (cN ratR ((k + 1) * (k + 1))) (ck w l k)) := by
  have h := (PeakMom.peak_low ratR ratO o1 HaarGenS.one_ne PeakSU2.bs PeakSU2.mom_su2 o1 k).1
  have p : ratO.le ratR.zero (PolyCut.pw ratR hf k) := PolyCut.pw_nn ratR ratO o1 hf hf0 k
  have m := ratO.mul_nonneg _ _ p (to_sub ratR ratO _ _ h)
  have b0 : PeakSU2.bs 0 = ratR.one := by decide
  rw [b0] at m
  rw [ck_b w l D hx k hk]
  refine of_cert ratR ratO _ _ _ m ?_
  refine Eq.trans (b := ratR.add (ratR.mul (cN ratR ((k + 1) * (k + 1))) (ratR.mul (PolyCut.pw ratR hf k) (PeakMom.B ratR PeakSU2.bs k 0))) (ratR.neg (ratR.mul (PolyCut.pw ratR hf k) (cN ratR (2 ^ k))))) (by rw [h2k]) ?_
  generalize PolyCut.pw ratR hf k = a
  generalize cN ratR (2 ^ k) = c
  generalize cN ratR ((k + 1) * (k + 1)) = d
  generalize PeakMom.B ratR PeakSU2.bs k 0 = y
  lib_ring

/-! ## n links -/

/-- **the function of the cell with the base b** -/
def gf (k : Nat) : (n : Nat) → Cf ratR n → Cf ratR n → Q
  | 0, _, _ => ratR.one
  | n + 1, b, x => ratR.mul (g1 k b.1 x.1) (gf k n b.2 x.2)

include hq in
/-- **the mean does not depend on the base** -/
theorem mean (k : Nat) (hk : k ≤ D) : ∀ (n : Nat) (b : Cf ratR n), I ratR (wn w n) (ln l n) (gf k n b) = pwR ratR (ck w l k) n
  | 0, _ => PushProd.I_u ratR (fun _ => ratR.one)
  | n + 1, b => by
    have a := I_pr ratR w l (wn w n) (ln l n) (gf k (n + 1) b)
    refine Eq.trans a ?_
    refine Eq.trans (I_fg ratR w l (wn w n) (ln l n) (g1 k b.1) (gf k n b.2)) ?_
    rw [one_link w l D hq k hk b.1, mean k hk n b.2]
    exact ratR.mul_comm _ _
end

/-! ## the list of the links -/

def ix : Nat → List Nat
  | 0 => []
  | n + 1 => 0 :: (ix n).map (fun i => i + 1)

theorem mp_len {A B : Type} (f : A → B) : ∀ l : List A, (l.map f).length = l.length
  | [] => rfl
  | _ :: l => congrArg (· + 1) (mp_len f l)
theorem mp_mem {A B : Type} (f : A → B) (a : A) : ∀ l : List A, a ∈ l → f a ∈ l.map f
  | [], h => nomatch h
  | b :: l, h => by
    cases h with
    | head => exact List.Mem.head _
    | tail _ h => exact List.Mem.tail _ (mp_mem f a l h)

theorem ix_len : ∀ n, (ix n).length = n
  | 0 => rfl
  | n + 1 => congrArg (· + 1) ((mp_len _ (ix n)).trans (ix_len n))
theorem ix_mem : ∀ n i, i < n → i ∈ ix n
  | 0, i, h => absurd h (Nat.not_lt_zero i)
  | _ + 1, 0, _ => List.Mem.head _
  | n + 1, i + 1, h => List.Mem.tail _ (mp_mem (fun i => i + 1) i (ix n) (ix_mem n i (Nat.lt_of_succ_lt_succ h)))

theorem pr_mp {A B : Type} (k : Nat) (z : B → Q) (f : A → B) : ∀ l : List A, pr k z (l.map f) = pr k (fun a => z (f a)) l
  | [] => rfl
  | a :: l => congrArg (ratR.mul (pwR ratR (z (f a)) k)) (pr_mp k z f l)

/-- (1 + re (b_i* x_i))/2 at the link i -/
def zi (n : Nat) (b x : Cf ratR n) (i : Nat) : Q := zf (qm ratR (qc ratR (vl ratR n b i)) (vl ratR n x i)).w

theorem zi_un (n : Nat) (b x : Cf ratR n) (i : Nat) : qn ratR (qm ratR (qc ratR (vl ratR n b i)) (vl ratR n x i)) = ratR.one :=
  RectStokes.un_mul ratR _ _ ((RectStokes.qn_qc ratR _).trans (vl_un ratR n b i)) (vl_un ratR n x i)
theorem zi_0 (n : Nat) (b x : Cf ratR n) (i : Nat) : ratO.le ratR.zero (zi n b x i) := zf_0 _ (re_m _ (zi_un n b x i))
theorem zi_1 (n : Nat) (b x : Cf ratR n) (i : Nat) : ratO.le (zi n b x i) ratR.one := zf_1 _ (re_1 _ (zi_un n b x i))

/-- **the function of the cell as a product over the list of the links** -/
theorem gf_pr (k : Nat) : ∀ (n : Nat) (b x : Cf ratR n), gf k n b x = pr k (zi n b x) (ix n)
  | 0, _, _ => rfl
  | n + 1, b, x => by
    show ratR.mul (g1 k b.1 x.1) (gf k n b.2 x.2) = ratR.mul (pwR ratR (zi (n + 1) b x 0) k) (pr k (zi (n + 1) b x) ((ix n).map (fun i => i + 1)))
    rw [pr_mp, gf_pr k n b.2 x.2]
    rfl

theorem gf_nn (k n : Nat) (b x : Cf ratR n) : ratO.le ratR.zero (gf k n b x) := by
  rw [gf_pr]
  exact LinkBmp.pr_nn k _ (zi_0 n b x) _
theorem gf_1 (k n : Nat) (b x : Cf ratR n) : ratO.le (gf k n b x) ratR.one := by
  rw [gf_pr]
  exact LinkBmp.pr_1 k _ (zi_0 n b x) (zi_1 n b x) _

/-- **on the small cell** -/
theorem near (k n : Nat) (b x : Cf ratR n) (u : Q) (u1 : ratO.le u ratR.one) (h : ∀ i, ratO.le (ratR.add ratR.one (ratR.neg u)) (zi n b x i)) :
    ratO.le (ratR.add ratR.one (ratR.neg (ratR.mul (cN ratR n) (ratR.mul (cN ratR k) u)))) (gf k n b x) := by
  have a := LinkBmp.near k _ (zi_0 n b x) (zi_1 n b x) u u1 (ix n) (fun i _ => h i)
  rw [ix_len, ← gf_pr] at a
  exact a

/-- **outside the large cell** -/
theorem far (k1 k2 n : Nat) (b x : Cf ratR n) (u : Q) (u0 : ratO.le ratR.zero u) (hk : ratO.le ratR.one (ratR.mul (cN ratR k1) u)) (i : Nat) (hi : i < n)
    (h : ratO.le (zi n b x i) (ratR.add ratR.one (ratR.neg u))) : ratO.le (ratR.mul (pwR ratR (ratR.add ratR.one ratR.one) k2) (gf (k1 * k2) n b x)) ratR.one := by
  rw [gf_pr]
  exact LinkBmp.far k1 k2 _ (zi_0 n b x) (zi_1 n b x) u u0 hk (ix n) i (ix_mem n i hi) h

end BmpMean
#print axioms BmpMean.half0
#print axioms BmpMean.hf0
#print axioms BmpMean.zf_0
#print axioms BmpMean.half1
#print axioms BmpMean.zf_1
#print axioms BmpMean.re_1
#print axioms BmpMean.re_m
#print axioms BmpMean.pd_w
#print axioms BmpMean.pd_z
#print axioms BmpMean.pd_p
#print axioms BmpMean.ck_e
#print axioms BmpMean.one_link
#print axioms BmpMean.ck_nn
#print axioms BmpMean.ck_1
#print axioms BmpMean.h2k
#print axioms BmpMean.lo
#print axioms BmpMean.mean
#print axioms BmpMean.mp_len
#print axioms BmpMean.mp_mem
#print axioms BmpMean.ix_len
#print axioms BmpMean.ix_mem
#print axioms BmpMean.pr_mp
#print axioms BmpMean.zi_un
#print axioms BmpMean.zi_0
#print axioms BmpMean.zi_1
#print axioms BmpMean.gf_pr
#print axioms BmpMean.gf_nn
#print axioms BmpMean.gf_1
#print axioms BmpMean.near
#print axioms BmpMean.far
#print axioms BmpMean.vs_0

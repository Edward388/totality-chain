/-
  ym/LinkSum — T45, CL1-b3 (Band0, region of BandP, step 47m-15eb): **the grid sum of the function of the cell on one link**.
  The three numbers x, y, z of the grid give the point c(x, y, z) of SU(2), whose coordinates are near e + x h, e + y h, e + z h.  With P(t) = (1 + κ t²)^(−k) and the sum H of P from its peak:
    upper    **for every link u the sum of ((1 + re(c⁻¹ u))/2)^k over the grid is at most M^k (2 H)³**
    lower    **for links near 1 it is at least L³ / M'^k when each of the three sums of one variable is at least L**
  Here M and M' are near 1.  The comparison of the H of the two values of κ is not done here; BandP, Band0 and T45 stay open.  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.PeakFn
import ym.CkMono

namespace LinkSum

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec (to_sub of_cert nn_add)
open TwistGap (H4 V3 qm qc qn)
open WedgeLoss (hf)
open BmpMean (zf)
open LinkPeak (sq qa qa_0)
open PeakFn (ee)
open GridIt (mm sN_cg)
open BlockSum (sN)
open LinkIntegral (pwR)
open PeakSum (pt Su H sN_mo)

theorem dn_p (κ t : Q) (κ0 : ratO.le ratR.zero κ) : YMChain.Pos ratR ratO (PeakFn.dn κ t) := HomPos.pos_ge _ (of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ κ0 (SphPos.sq0 t)) (by
  unfold PeakFn.dn
  lib_ring))

theorem inv_nn (x i : Q) (h : ratR.mul x i = ratR.one) (x0 : ratO.le ratR.zero x) : ratO.le ratR.zero i := by
  refine ratO.le_trans _ _ _ (ratO.mul_nonneg _ _ x0 (SphPos.sq0 i)) (R2aAbs.leq ratR ratO _ _ ?_)
  refine Eq.trans (b := ratR.mul (ratR.mul x i) i) (by lib_ring) ?_
  rw [h, ratR.one_mul]

theorem sN_0 (f : Nat → Q) (h : ∀ a, ratO.le ratR.zero (f a)) : ∀ n, ratO.le ratR.zero (sN ratR f n)
  | 0 => ratO.le_refl _
  | n + 1 => nn_add ratR ratO _ _ (sN_0 f h n) (h n)

/-- 1/(1 + κ t²) -/
def fr (κ t : Q) : Q := invQ (PeakFn.dn κ t)
theorem fr_e (κ t : Q) (κ0 : ratO.le ratR.zero κ) : ratR.mul (PeakFn.dn κ t) (fr κ t) = ratR.one := mul_invQ _ (dn_p κ t κ0).2
theorem fr_0 (κ t : Q) (κ0 : ratO.le ratR.zero κ) : ratO.le ratR.zero (fr κ t) := inv_nn _ _ (fr_e κ t κ0) (dn_p κ t κ0).1

/-- **the function with one peak** -/
def P (κ : Q) (k : Nat) (t : Q) : Q := pwR ratR (fr κ t) k
theorem P_0 (κ : Q) (k : Nat) (κ0 : ratO.le ratR.zero κ) (t : Q) : ratO.le ratR.zero (P κ k t) := GapIterR.pw_nn _ (fr_0 κ t κ0) k
theorem P_e (κ : Q) (k : Nat) (t : Q) : P κ k (ratR.neg t) = P κ k t := by
  unfold P fr
  rw [PeakFn.ev]
theorem P_f (κ : Q) (k : Nat) (κ0 : ratO.le ratR.zero κ) (u v : Q) (h : ratO.le ratR.zero u) (g : ratO.le u v) : ratO.le (P κ k v) (P κ k u) :=
  CkMono.pwm _ _ (fr_0 κ v κ0) (PeakFn.fa κ u v _ _ κ0 (fr_e κ u κ0) (fr_e κ v κ0) (fr_0 κ u κ0) (fr_0 κ v κ0) h g) k

theorem pw_ml (x y : Q) : ∀ k, pwR ratR (ratR.mul x y) k = ratR.mul (pwR ratR x k) (pwR ratR y k)
  | 0 => by
    show ratR.one = ratR.mul ratR.one ratR.one
    lib_ring
  | k + 1 => by
    show ratR.mul (pwR ratR (ratR.mul x y) k) (ratR.mul x y) = ratR.mul (ratR.mul (pwR ratR x k) x) (ratR.mul (pwR ratR y k) y)
    rw [pw_ml x y k]
    generalize pwR ratR x k = a
    generalize pwR ratR y k = b
    lib_ring

/-- the sum over three numbers -/
def S3 (G : Nat) (f : Nat → Nat → Nat → Q) : Q := sN ratR (fun x => sN ratR (fun y => sN ratR (fun z => f x y z) G) G) G

theorem s3_mo (G : Nat) (f g : Nat → Nat → Nat → Q) (h : ∀ x y z, x < G → y < G → z < G → ratO.le (f x y z) (g x y z)) : ratO.le (S3 G f) (S3 G g) :=
  sN_mo _ _ G (fun x hx => sN_mo _ _ G (fun y hy => sN_mo _ _ G (fun z hz => h x y z hx hy hz)))

theorem s3_sc (G : Nat) (d : Q) (f : Nat → Nat → Nat → Q) : S3 G (fun x y z => ratR.mul d (f x y z)) = ratR.mul d (S3 G f) := by
  refine Eq.trans (sN_cg _ _ (fun x => ?_) G) (GridCmp.sN_c ratR d _ G)
  refine Eq.trans (sN_cg _ _ (fun y => ?_) G) (GridCmp.sN_c ratR d _ G)
  exact GridCmp.sN_c ratR d _ G

/-- the sum of a product -/
theorem s3_pr (G : Nat) (a b c : Nat → Q) : S3 G (fun x y z => ratR.mul (ratR.mul (a x) (b y)) (c z)) = ratR.mul (ratR.mul (sN ratR a G) (sN ratR b G)) (sN ratR c G) := by
  have e : S3 G (fun x y z => ratR.mul (ratR.mul (a x) (b y)) (c z)) = sN ratR (fun x => ratR.mul (ratR.mul (sN ratR b G) (sN ratR c G)) (a x)) G := sN_cg _ _ (fun x => by
    refine Eq.trans (sN_cg _ (fun y => ratR.mul (ratR.mul (a x) (sN ratR c G)) (b y)) (fun y => ?_) G) ?_
    · refine (GridCmp.sN_c ratR (ratR.mul (a x) (b y)) c G).trans ?_
      generalize sN ratR c G = s
      generalize a x = u
      generalize b y = v
      lib_ring
    · refine (GridCmp.sN_c ratR (ratR.mul (a x) (sN ratR c G)) b G).trans ?_
      generalize sN ratR c G = s
      generalize sN ratR b G = t
      generalize a x = u
      lib_ring) G
  rw [e, GridCmp.sN_c]
  generalize sN ratR a G = u
  generalize sN ratR b G = v
  generalize sN ratR c G = s
  lib_ring

theorem su_e (F : Q → Q) (h e u : Q) (G : Nat) : sN ratR (fun x => F (ratR.add (pt h e x) (ratR.neg u))) G = Su F h (ratR.add e (ratR.neg u)) G := by
  refine sN_cg _ _ (fun x => congrArg F ?_) G
  unfold pt
  generalize SU2Char.cN ratR x = c
  lib_ring

section
variable (c : Nat → Nat → Nat → H4 Q) (G : Nat) (h e d θ i : Q) (u : H4 Q)
  (h0 : ratO.le ratR.zero h) (θ0 : ratO.le ratR.zero θ) (i0 : ratO.le ratR.zero i) (hi : ratR.mul θ i = ratR.one) (hu : qn ratR u = ratR.one)
  (hc : ∀ x y z, qn ratR (c x y z) = ratR.one)
  (hd : ∀ x y z, x < G → y < G → z < G → ratO.le (sq (pt h e x) (c x y z).v.x) d ∧ ratO.le (sq (pt h e y) (c x y z).v.y) d ∧ ratO.le (sq (pt h e z) (c x y z).v.z) d)

/-- (1 + e)³ -/
def M3 (i d : Q) : Q := ratR.mul (ratR.mul (ratR.add ratR.one (ee i d)) (ratR.add ratR.one (ee i d))) (ratR.add ratR.one (ee i d))
theorem m3_0 (i d : Q) (i0 : ratO.le ratR.zero i) (d0 : ratO.le ratR.zero d) : ratO.le ratR.zero (M3 i d) := by
  have a := nn_add ratR ratO _ _ RootLow.o1 (ratO.mul_nonneg _ _ (nn_add ratR ratO _ _ RootLow.o1 i0) (ratO.mul_nonneg _ _ PeakFn.qq d0))
  exact ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ a a) a
/-- the grid sum of the function of the link -/
def Sm (k : Nat) : Q := S3 G (fun x y z => pwR ratR (zf (qm ratR (qc ratR (c x y z)) u).w) k)

theorem zf_n (a b : H4 Q) (ha : qn ratR a = ratR.one) (hb : qn ratR b = ratR.one) : ratO.le ratR.zero (zf (qm ratR (qc ratR a) b).w) :=
  BmpMean.zf_0 _ (BmpMean.re_m _ (RectStokes.un_mul ratR _ _ ((RectStokes.qn_qc ratR _).trans ha) hb))

theorem three (κ : Q) (k : Nat) (a b f : Q) : pwR ratR (ratR.mul (ratR.mul (fr κ a) (fr κ b)) (fr κ f)) k = ratR.mul (ratR.mul (P κ k a) (P κ k b)) (P κ k f) := by
  rw [pw_ml, pw_ml]
  rfl

include h0 θ0 i0 hi hu hc hd in
/-- **from above, for every link** -/
theorem upper (d0 : ratO.le ratR.zero d) (κ : Q) (κ0 : ratO.le ratR.zero κ) (hκ : ratR.mul κ (ratR.add ratR.one θ) = ratR.mul hf hf) (k : Nat) :
    ratO.le (Sm c G u k) (ratR.mul (pwR ratR (M3 i d) k) (ratR.mul (ratR.mul (ratR.add (H (P κ k) h G) (H (P κ k) h G)) (ratR.add (H (P κ k) h G) (H (P κ k) h G))) (ratR.add (H (P κ k) h G) (H (P κ k) h G)))) := by
  refine ratO.le_trans _ (S3 G (fun x y z => ratR.mul (pwR ratR (M3 i d) k) (ratR.mul (ratR.mul (P κ k (ratR.add (pt h e x) (ratR.neg u.v.x))) (P κ k (ratR.add (pt h e y) (ratR.neg u.v.y)))) (P κ k (ratR.add (pt h e z) (ratR.neg u.v.z)))))) _
    (s3_mo G _ _ (fun x y z hx hy hz => ?_)) ?_
  · obtain ⟨d1, d2, d3⟩ := hd x y z hx hy hz
    have t := PeakFn.up (c x y z) u (hc x y z) hu ⟨pt h e x, pt h e y, pt h e z⟩ θ i d θ0 i0 hi d1 d2 d3 κ _ _ _ κ0 hκ (fr_e κ _ κ0) (fr_e κ _ κ0) (fr_e κ _ κ0) (fr_0 κ _ κ0) (fr_0 κ _ κ0) (fr_0 κ _ κ0)
    have p := CkMono.pwm _ _ (zf_n _ _ (hc x y z) hu) t k
    rw [pw_ml, three] at p
    exact p
  · rw [s3_sc, s3_pr, su_e, su_e, su_e]
    have w := fun s => PeakSum.upper (P κ k) h h0 (P_0 κ k κ0) (P_e κ k) (P_f κ k κ0) s G
    have w0 : ∀ s, ratO.le ratR.zero (Su (P κ k) h s G) := fun s => sN_0 _ (fun _ => P_0 κ k κ0 _) G
    have wu := fun s => ratO.le_trans _ _ _ (w0 s) (w s)
    have m0 : ratO.le ratR.zero (pwR ratR (M3 i d) k) := GapIterR.pw_nn _ (m3_0 i d i0 d0) k
    exact ExpProdTail.mul_le_l ratR ratO _ m0 (mm _ _ _ _ (ratO.mul_nonneg _ _ (w0 _) (w0 _)) (wu ratR.zero) (mm _ _ _ _ (w0 _) (wu ratR.zero) (w _) (w _)) (w _))

include θ0 i0 hi hu hc hd in
/-- **from below, for links near 1** -/
theorem lower (k : Nat) (g L : Q) (L0 : ratO.le ratR.zero L)
    (hz : ∀ x y z, x < G → y < G → z < G → ratO.le ratR.one (ratR.mul (ratR.mul (ratR.add ratR.one g) (zf (qm ratR (qc ratR (c x y z)) u).w))
      (ratR.mul (ratR.mul (ratR.add ratR.one (qa (c x y z).v.x u.v.x)) (ratR.add ratR.one (qa (c x y z).v.y u.v.y))) (ratR.add ratR.one (qa (c x y z).v.z u.v.z)))))
    (l1 : ratO.le L (Su (P (ratR.mul (ratR.add ratR.one θ) (ratR.mul hf hf)) k) h (ratR.add e (ratR.neg u.v.x)) G))
    (l2 : ratO.le L (Su (P (ratR.mul (ratR.add ratR.one θ) (ratR.mul hf hf)) k) h (ratR.add e (ratR.neg u.v.y)) G))
    (l3 : ratO.le L (Su (P (ratR.mul (ratR.add ratR.one θ) (ratR.mul hf hf)) k) h (ratR.add e (ratR.neg u.v.z)) G)) :
    ratO.le (ratR.mul (ratR.mul L L) L) (ratR.mul (pwR ratR (ratR.mul (M3 i d) (ratR.add ratR.one g)) k) (Sm c G u k)) := by
  have κ0 : ratO.le ratR.zero (ratR.mul (ratR.add ratR.one θ) (ratR.mul hf hf)) := ratO.mul_nonneg _ _ (nn_add ratR ratO _ _ RootLow.o1 θ0) PeakFn.qq
  generalize hκ : ratR.mul (ratR.add ratR.one θ) (ratR.mul hf hf) = κ at κ0 l1 l2 l3
  refine ratO.le_trans _ _ _ (mm _ _ _ _ (ratO.mul_nonneg _ _ L0 L0) (ratO.le_trans _ _ _ L0 l3) (mm _ _ _ _ L0 (ratO.le_trans _ _ _ L0 l2) l1 l2) l3) ?_
  rw [← su_e, ← su_e, ← su_e, ← s3_pr]
  unfold Sm
  rw [← s3_sc]
  refine s3_mo G _ _ (fun x y z hx hy hz' => ?_)
  obtain ⟨d1, d2, d3⟩ := hd x y z hx hy hz'
  have o : ∀ a b : Q, YMChain.Pos ratR ratO (ratR.add ratR.one (qa a b)) := fun a b => HomPos.pos_ge _ (of_cert ratR ratO _ _ _ (qa_0 a b) (by
    generalize qa a b = q
    lib_ring))
  have oe := fun a b => mul_invQ _ (o a b).2
  have on := fun a b => inv_nn _ _ (oe a b) (o a b).1
  have t := PeakFn.lo (c x y z) u ⟨pt h e x, pt h e y, pt h e z⟩ θ i d θ0 i0 hi d1 d2 d3 (fr κ (ratR.add (pt h e x) (ratR.neg u.v.x))) (fr κ (ratR.add (pt h e y) (ratR.neg u.v.y))) (fr κ (ratR.add (pt h e z) (ratR.neg u.v.z))) _ _ _ g
    (by rw [hκ]; exact fr_e κ _ κ0) (by rw [hκ]; exact fr_e κ _ κ0) (by rw [hκ]; exact fr_e κ _ κ0) (fr_0 κ _ κ0) (fr_0 κ _ κ0) (fr_0 κ _ κ0) (oe _ _) (oe _ _) (oe _ _) (on _ _) (on _ _) (on _ _) (hz x y z hx hy hz')
  have p := CkMono.pwm _ _ (ratO.mul_nonneg _ _ (ratO.mul_nonneg _ _ (fr_0 κ _ κ0) (fr_0 κ _ κ0)) (fr_0 κ _ κ0)) t k
  rw [three] at p
  refine ratO.le_trans _ _ _ p (R2aAbs.leq ratR ratO _ _ ?_)
  rw [← pw_ml]
  refine congrArg (fun s => pwR ratR s k) ?_
  show ratR.mul (M3 i d) (ratR.mul (ratR.add ratR.one g) (zf (qm ratR (qc ratR (c x y z)) u).w)) = _
  exact (ratR.mul_assoc _ _ _).symm
end

end LinkSum
#print axioms LinkSum.dn_p
#print axioms LinkSum.inv_nn
#print axioms LinkSum.fr_e
#print axioms LinkSum.fr_0
#print axioms LinkSum.P_0
#print axioms LinkSum.P_e
#print axioms LinkSum.P_f
#print axioms LinkSum.pw_ml
#print axioms LinkSum.s3_mo
#print axioms LinkSum.s3_sc
#print axioms LinkSum.s3_pr
#print axioms LinkSum.su_e
#print axioms LinkSum.m3_0
#print axioms LinkSum.zf_n
#print axioms LinkSum.three
#print axioms LinkSum.upper
#print axioms LinkSum.lower
#print axioms LinkSum.sN_0

/-
  ym/GramCorr — T45, CL1-b3 step 4b, route (2): correlations at half the period from the two by two minors, without eigenvalues.
  For a kernel K on a time slice let D(x, y) = K(x, x) K(y, y) − K(x, y)².  For K = K_(2(n+1)) this is nonnegative (ym/SliceDbl.minor),
  and its integral is exactly z² − Z2 with z = tr K and Z2 = ∬ K(x, y)²: the loss of the time doubling.
    gap_eq   ∬ D = z² − Z2
    corr1    |∬ w(x) w(y) K(x, y)² − a²| ≤ c² (z² − Z2),  a = ∫ w(x) K(x, x), for |w| ≤ c
    corr2    |∬ w(x) K(x, y)² − a z| ≤ c (z² − Z2)
    corr     **|N Z2 − T²| ≤ 4 c² z² (z² − Z2)**, N and T the two integrals on the left
    corr_kp  the same for the kernel of 2(n+1) steps of a symmetric kernel, with no further hypothesis
  N / Z2 is the correlation of w with itself at half the period and T / Z2 the mean of w.  So the connected part is at most 4 c² u (u − 1)
  if z² ≤ u Z2.  The observable is w(x, x) for a polynomial w in two blocks.  Statements for the kernels at a fixed truncation; the
  observable is not yet a plaquette of the lattice.  Lean 4 core only, no axioms.
-/
import ym.SliceDbl
import ym.HomPos

namespace GramCorr

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.RatORing HaarGenP HaarGenI SphPos IntPos LinkOut SlabInt SliceKer SliceFlux
open IntCS (lin ev_lin)
open RadMom (ab ab_add ab_le)

/-! ## bounds of absolute values -/

theorem ng (x b : Q) (h : ab ratR ratO x b) : ab ratR ratO (ratR.neg x) b := ⟨h.2, by
  rw [show ratR.neg (ratR.neg x) = x from by lib_ring]
  exact h.1⟩

theorem self (x : Q) (h : ratO.le ratR.zero x) : ab ratR ratO x x := ⟨ratO.le_refl x, by
  apply UVRec.of_sub ratR ratO
  refine ratO.le_trans _ _ _ (ratO.add_le_add _ _ _ _ h h) (R2aAbs.leq ratR ratO _ _ ?_) |> fun q => ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ ?_) q
  · lib_ring
  · lib_ring⟩

/-- the algebra of the three estimates -/
theorem fin (a z G c N T : Q) (hc : ratO.le ratR.zero c) (hG : ratO.le ratR.zero G) (hZ : ratO.le ratR.zero (ratR.add (ratR.mul z z) (ratR.neg G)))
    (e1 : ab ratR ratO (ratR.add N (ratR.neg (ratR.mul a a))) (ratR.mul (ratR.mul c c) G))
    (e2 : ab ratR ratO (ratR.add T (ratR.neg (ratR.mul a z))) (ratR.mul c G))
    (e3 : ab ratR ratO a (ratR.mul c z)) (hz : ratO.le ratR.zero z) :
    ab ratR ratO (ratR.add (ratR.mul N (ratR.add (ratR.mul z z) (ratR.neg G))) (ratR.neg (ratR.mul T T)))
      (ratR.add (ratR.add (ratR.mul (ratR.mul (ratR.mul c c) (ratR.mul z z)) G) (ratR.mul (ratR.mul (ratR.mul c c) (ratR.mul z z)) G))
        (ratR.add (ratR.mul (ratR.mul (ratR.mul c c) (ratR.mul z z)) G) (ratR.mul (ratR.mul (ratR.mul c c) (ratR.mul z z)) G))) := by
  have t1 := HomPos.ab_mul2 _ _ _ _ e1 (self _ hZ)
  have t2 := ng _ _ (HomPos.ab_mul2 _ _ _ _ (HomPos.ab_mul2 _ _ _ _ e3 e3) (self _ hG))
  have t3 := HomPos.ab_mul2 _ _ _ _ e3 (self _ hz)
  have t4 := ng _ _ (HomPos.ab_mul2 _ _ _ _ (ab_add ratR ratO _ _ _ _ t3 t3) e2)
  have t5 := ng _ _ (HomPos.ab_mul2 _ _ _ _ e2 e2)
  have s := ab_add ratR ratO _ _ _ _ (ab_add ratR ratO _ _ _ _ t1 t2) (ab_add ratR ratO _ _ _ _ t4 t5)
  have x1 : ∀ x x' b b' : Q, x = x' → b = b' → ab ratR ratO x b → ab ratR ratO x' b' := fun x x' b b' p q h => by
    rw [← p, ← q]
    exact h
  refine x1 _ _ _ _ ?_ ?_ s
  · lib_ring
  · lib_ring

/-! ## integrals -/

theorem mr (c d x : Q) (h : ratO.le c d) (hx : ratO.le ratR.zero x) : ratO.le (ratR.mul c x) (ratR.mul d x) := by
  apply UVRec.of_sub ratR ratO
  refine ratO.le_trans _ _ _ (ratO.mul_nonneg _ _ (UVRec.to_sub ratR ratO _ _ h) hx) (R2aAbs.leq ratR ratO _ _ ?_)
  lib_ring

theorem int_l (n : Nat) (d c : Q) (A B : MP) : integN SU2 haarSU2 n (lin d c A B) = ratR.add (ratR.mul d (integN SU2 haarSU2 n A)) (ratR.mul c (integN SU2 haarSU2 n B)) := by
  unfold lin
  rw [HaarGenS.integN_app, HaarGenS.integN_scale, HaarGenS.integN_scale]
  rfl

/-- **a bounded function against a nonnegative weight** -/
theorem wt (n : Nat) (F D : MP) (b : Q) (hF : ∀ c : Cf, c.length = n → UC c → ab ratR ratO (evC SU2.N F c) b)
    (hD : ∀ c : Cf, c.length = n → UC c → ratO.le ratR.zero (evC SU2.N D c)) :
    ab ratR ratO (integN SU2 haarSU2 n (mpMul F D)) (ratR.mul b (integN SU2 haarSU2 n D)) := by
  have e : ratR.mul b (integN SU2 haarSU2 n D) = integN SU2 haarSU2 n (mpScale b [] D) := (HaarGenS.integN_scale SU2 haarSU2 n b D).symm
  have e' : ratR.neg (integN SU2 haarSU2 n (mpMul F D)) = integN SU2 haarSU2 n (mpScale (ratR.neg ratR.one) [] (mpMul F D)) := by
    refine Eq.trans ?_ (HaarGenS.integN_scale SU2 haarSU2 n (ratR.neg ratR.one) (mpMul F D)).symm
    show _ = ratR.mul (ratR.neg ratR.one) (integN SU2 haarSU2 n (mpMul F D))
    lib_ring
  constructor
  · rw [e]
    refine int_mono n _ _ (fun c hc uc => ?_)
    rw [HaarGenE.evC_scale0 SU2, evC_mul SU2]
    exact mr _ _ _ (hF c hc uc).1 (hD c hc uc)
  · rw [e, e']
    refine int_mono n _ _ (fun c hc uc => ?_)
    rw [HaarGenE.evC_scale0 SU2, HaarGenE.evC_scale0 SU2, evC_mul SU2]
    refine ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ ?_) (mr _ _ _ (hF c hc uc).2 (hD c hc uc))
    show ratR.mul (ratR.neg ratR.one) (ratR.mul (evC SU2.N F c) (evC SU2.N D c)) = _
    lib_ring

section
variable (S : Nat)

theorem pv (A : MP) (x y : Cf) (hx : x.length = S) (hy : y.length = S) :
    evC SU2.N (pk S 2 0 0 A) (cat [x, y]) = evC SU2.N A (cat [x, x]) ∧ evC SU2.N (pk S 2 1 1 A) (cat [x, y]) = evC SU2.N A (cat [y, y]) := by
  have b2 : Bk S [x, y] := bk_cons hx (bk_cons hy (bk_nil S))
  exact ⟨pk_val S [x, y] 0 0 A b2 (Nat.succ_pos 1) (Nat.succ_pos 1) hx hx, pk_val S [x, y] 1 1 A b2 (Nat.lt_succ_self 1) (Nat.lt_succ_self 1) hy hy⟩

/-- the integral over both blocks of a product -/
theorem int_two2 (A B : MP) : integN SU2 haarSU2 (S + S) (mpMul (pk S 2 1 1 B) (pk S 2 0 0 A)) = ratR.mul (tr S B) (tr S A) := by
  have p2 : ∀ (C : MP) (z y : Cf) (i : Nat) (hi : i < 2), z.length = S → y.length = S → (nb [z, y] i).length = S →
      evC SU2.N (pk S 2 i i C) (z ++ y) = evC SU2.N C (cat [nb [z, y] i, nb [z, y] i]) := fun C z y i hi hz hy h => by
    have p : evC SU2.N (pk S 2 i i C) (z ++ (y ++ [])) = _ := pk_val S [z, y] i i C (bk_cons hz (bk_cons hy (bk_nil S))) hi hi h h
    rw [apnil] at p
    exact p
  rw [int_iL S S, int_eq S _ (mpScale (tr S A) [] (pk S 1 0 0 B)) (fun y hy uy => ?_), HaarGenS.integN_scale]
  · exact ratR.mul_comm _ _
  · rw [iL_mul S (pk S 2 1 1 B) _ y (evC SU2.N B (cat [y, y])) (fun z hz _ => p2 B z y 1 (Nat.lt_succ_self 1) hz hy hy), HaarGenE.evC_scale0 SU2, pk1 S B y hy]
    refine (ratR.mul_comm _ _).trans (congrArg (fun t => ratR.mul t _) ?_)
    rw [iL_fz]
    refine int_eq S _ _ (fun z hz _ => ?_)
    rw [fz_val S y z _ hz, pk1 S A z hz]
    exact p2 A z y 0 (Nat.succ_pos 1) hz hy hz

/-- a kernel with nonnegative diagonal and nonnegative two by two minors -/
def Gr (K : MP) : Prop := ∀ x y : Cf, x.length = S → y.length = S → UC x → UC y → ratO.le ratR.zero (evC SU2.N K (cat [x, x])) ∧
  ratO.le (ratR.mul (evC SU2.N K (cat [x, y])) (evC SU2.N K (cat [x, y]))) (ratR.mul (evC SU2.N K (cat [x, x])) (evC SU2.N K (cat [y, y])))

/-- the two terms of the minor -/
def Pd (K : MP) : MP := mpMul (pk S 2 1 1 K) (pk S 2 0 0 K)
def Dg (K : MP) : MP := lin ratR.one (ratR.neg ratR.one) (Pd S K) (mpMul K K)

/-- ∬ K(x, y)² -/
def Zz (K : MP) : Q := integN SU2 haarSU2 (S + S) (mpMul K K)
/-- z² − ∬ K(x, y)² -/
def Gp (K : MP) : Q := ratR.add (ratR.mul (tr S K) (tr S K)) (ratR.neg (Zz S K))

theorem gap_eq (K : MP) : integN SU2 haarSU2 (S + S) (Dg S K) = Gp S K := by
  unfold Dg Gp Zz Pd
  rw [int_l, int_two2]
  generalize ratR.mul (tr S K) (tr S K) = x
  generalize integN SU2 haarSU2 (S + S) (mpMul K K) = y
  lib_ring

theorem split_int (F K : MP) : integN SU2 haarSU2 (S + S) (mpMul F (Dg S K)) =
    ratR.add (integN SU2 haarSU2 (S + S) (mpMul F (Pd S K))) (ratR.neg (integN SU2 haarSU2 (S + S) (mpMul F (mpMul K K)))) := by
  rw [int_eq (S + S) (mpMul F (Dg S K)) (lin ratR.one (ratR.neg ratR.one) (mpMul F (Pd S K)) (mpMul F (mpMul K K))) (fun c _ _ => ?_), int_l]
  · generalize integN SU2 haarSU2 (S + S) (mpMul F (Pd S K)) = x
    generalize integN SU2 haarSU2 (S + S) (mpMul F (mpMul K K)) = y
    lib_ring
  · unfold Dg
    rw [ev_lin, evC_mul SU2, evC_mul SU2, evC_mul SU2 F (mpMul K K), ev_lin]
    show ratR.mul (evC SU2.N F c) _ = ratR.add (ratR.mul ratR.one (ratR.mul _ _)) (ratR.mul (ratR.neg ratR.one) (ratR.mul _ _))
    lib_ring

theorem dg_nn (K : MP) (h : Gr S K) (c : Cf) (hc : c.length = S + S) (uc : UC c) : ratO.le ratR.zero (evC SU2.N (Dg S K) c) := by
  obtain ⟨x, y, e, hx, hy, ux, uy⟩ := split S S c hc uc
  have ec : c = cat [x, y] := by
    show c = x ++ (y ++ [])
    rw [apnil]
    exact e
  obtain ⟨p0, p1⟩ := pv S K x y hx hy
  unfold Dg Pd
  rw [ev_lin, evC_mul SU2, evC_mul SU2, ec, p0, p1]
  refine ratO.le_trans _ _ _ (UVRec.to_sub ratR ratO _ _ (h x y hx hy ux uy).2) (R2aAbs.leq ratR ratO _ _ ?_)
  show _ = ratR.add (ratR.mul ratR.one (ratR.mul _ _)) (ratR.mul (ratR.neg ratR.one) (ratR.mul _ _))
  lib_ring

section
variable (K w : MP) (h : Gr S K) (c : Q) (hw : ∀ x : Cf, x.length = S → UC x → ab ratR ratO (evC SU2.N w (cat [x, x])) c)

/-- ∫ w(x) K(x, x) -/
def av : Q := tr S (mpMul w K)
/-- ∬ w(x) w(y) K(x, y)² -/
def Nc : Q := integN SU2 haarSU2 (S + S) (mpMul (mpMul (pk S 2 1 1 w) (pk S 2 0 0 w)) (mpMul K K))
/-- ∬ w(x) K(x, y)² -/
def Tc : Q := integN SU2 haarSU2 (S + S) (mpMul (pk S 2 0 0 w) (mpMul K K))

include h in
theorem gp_nn : ratO.le ratR.zero (Gp S K) := by
  rw [← gap_eq]
  exact int_pos _ _ (dg_nn S K h)

include hw in
theorem two_bd (c' : Cf) (hc : c'.length = S + S) (uc : UC c') : ab ratR ratO (evC SU2.N (pk S 2 1 1 w) c') c ∧ ab ratR ratO (evC SU2.N (pk S 2 0 0 w) c') c := by
  obtain ⟨x, y, e, hx, hy, ux, uy⟩ := split S S c' hc uc
  have ec : c' = cat [x, y] := by
    show c' = x ++ (y ++ [])
    rw [apnil]
    exact e
  obtain ⟨p0, p1⟩ := pv S w x y hx hy
  rw [ec, p0, p1]
  exact ⟨hw y hy uy, hw x hx ux⟩

theorem flip (x y b : Q) (q : ab ratR ratO (ratR.add x (ratR.neg y)) b) : ab ratR ratO (ratR.add y (ratR.neg x)) b := by
  have r := ng _ _ q
  rw [show ratR.neg (ratR.add x (ratR.neg y)) = ratR.add y (ratR.neg x) from by lib_ring] at r
  exact r

include h hw in
theorem corr1 : ab ratR ratO (ratR.add (Nc S K w) (ratR.neg (ratR.mul (av S K w) (av S K w)))) (ratR.mul (ratR.mul c c) (Gp S K)) := by
  have q := wt (S + S) (mpMul (pk S 2 1 1 w) (pk S 2 0 0 w)) (Dg S K) (ratR.mul c c) (fun c' hc uc => by
    rw [evC_mul SU2]
    exact HomPos.ab_mul2 _ _ _ _ (two_bd S w c hw c' hc uc).1 (two_bd S w c hw c' hc uc).2) (dg_nn S K h)
  rw [split_int, gap_eq] at q
  have e : integN SU2 haarSU2 (S + S) (mpMul (mpMul (pk S 2 1 1 w) (pk S 2 0 0 w)) (Pd S K)) = ratR.mul (av S K w) (av S K w) := by
    unfold av
    rw [← int_two2 S (mpMul w K) (mpMul w K)]
    refine int_eq _ _ _ (fun c' hc uc => ?_)
    obtain ⟨x, y, e, hx, hy, ux, uy⟩ := split S S c' hc uc
    have ec : c' = cat [x, y] := by
      show c' = x ++ (y ++ [])
      rw [apnil]
      exact e
    unfold Pd
    rw [evC_mul SU2, evC_mul SU2, evC_mul SU2, evC_mul SU2, ec, (pv S w x y hx hy).1, (pv S w x y hx hy).2, (pv S K x y hx hy).1, (pv S K x y hx hy).2,
      (pv S (mpMul w K) x y hx hy).1, (pv S (mpMul w K) x y hx hy).2, evC_mul SU2, evC_mul SU2]
    generalize evC SU2.N w (cat [x, x]) = a1
    generalize evC SU2.N w (cat [y, y]) = a2
    generalize evC SU2.N K (cat [x, x]) = a3
    generalize evC SU2.N K (cat [y, y]) = a4
    show ratR.mul (ratR.mul a2 a1) (ratR.mul a4 a3) = ratR.mul (ratR.mul a2 a4) (ratR.mul a1 a3)
    lib_ring
  rw [e] at q
  exact flip _ _ _ q

include h hw in
theorem corr2 : ab ratR ratO (ratR.add (Tc S K w) (ratR.neg (ratR.mul (av S K w) (tr S K)))) (ratR.mul c (Gp S K)) := by
  have q := wt (S + S) (pk S 2 0 0 w) (Dg S K) c (fun c' hc uc => (two_bd S w c hw c' hc uc).2) (dg_nn S K h)
  rw [split_int, gap_eq] at q
  have e : integN SU2 haarSU2 (S + S) (mpMul (pk S 2 0 0 w) (Pd S K)) = ratR.mul (av S K w) (tr S K) := by
    unfold av
    rw [ratR.mul_comm, ← int_two2 S (mpMul w K) K]
    refine int_eq _ _ _ (fun c' hc uc => ?_)
    obtain ⟨x, y, e, hx, hy, ux, uy⟩ := split S S c' hc uc
    have ec : c' = cat [x, y] := by
      show c' = x ++ (y ++ [])
      rw [apnil]
      exact e
    unfold Pd
    rw [evC_mul SU2, evC_mul SU2, evC_mul SU2, ec, (pv S w x y hx hy).1, (pv S K x y hx hy).1, (pv S K x y hx hy).2, (pv S (mpMul w K) x y hx hy).1, evC_mul SU2]
    generalize evC SU2.N w (cat [x, x]) = a1
    generalize evC SU2.N K (cat [x, x]) = a3
    generalize evC SU2.N K (cat [y, y]) = a4
    show ratR.mul a1 (ratR.mul a4 a3) = ratR.mul a4 (ratR.mul a1 a3)
    lib_ring
  rw [e] at q
  exact flip _ _ _ q

include h hw in
theorem av_bd : ab ratR ratO (av S K w) (ratR.mul c (tr S K)) := by
  have q := wt S (pk S 1 0 0 w) (pk S 1 0 0 K) c (fun x hx ux => by
    rw [pk1 S w x hx]
    exact hw x hx ux) (fun x hx ux => by
    rw [pk1 S K x hx]
    exact (h x x hx hx ux ux).1)
  have e : integN SU2 haarSU2 S (mpMul (pk S 1 0 0 w) (pk S 1 0 0 K)) = av S K w := int_eq S _ _ (fun x hx _ => by
    rw [evC_mul SU2, pk1 S w x hx, pk1 S K x hx, pk1 S (mpMul w K) x hx, evC_mul SU2])
  rw [e] at q
  exact q

include h in
theorem tr_nn : ratO.le ratR.zero (tr S K) := int_pos S _ (fun x hx ux => by
  rw [pk1 S K x hx]
  exact (h x x hx hx ux ux).1)

include h hw in
/-- **the connected correlation at half the period** -/
theorem corr (hc : ratO.le ratR.zero c) : ab ratR ratO (ratR.add (ratR.mul (Nc S K w) (Zz S K)) (ratR.neg (ratR.mul (Tc S K w) (Tc S K w))))
      (ratR.add (ratR.add (ratR.mul (ratR.mul (ratR.mul c c) (ratR.mul (tr S K) (tr S K))) (Gp S K)) (ratR.mul (ratR.mul (ratR.mul c c) (ratR.mul (tr S K) (tr S K))) (Gp S K)))
        (ratR.add (ratR.mul (ratR.mul (ratR.mul c c) (ratR.mul (tr S K) (tr S K))) (Gp S K)) (ratR.mul (ratR.mul (ratR.mul c c) (ratR.mul (tr S K) (tr S K))) (Gp S K)))) := by
  have e : ratR.add (ratR.mul (tr S K) (tr S K)) (ratR.neg (Gp S K)) = Zz S K := by
    unfold Gp
    generalize ratR.mul (tr S K) (tr S K) = x
    generalize Zz S K = y
    lib_ring
  have q := fin (av S K w) (tr S K) (Gp S K) c (Nc S K w) (Tc S K w) hc (gp_nn S K h) (by
    rw [e]
    exact IntCS.int_sq (S + S) K) (corr1 S K w h c hw) (corr2 S K w h c hw) (av_bd S K w h c hw) (tr_nn S K h)
  rw [e] at q
  exact q

end

theorem gr_kp (V : MP) (hV : Sy S V) (n : Nat) : Gr S (kp S V (n + n + 1)) := fun x y hx hy ux uy => by
  refine ⟨?_, SliceDbl.minor S V hV n x y hx hy ux uy⟩
  rw [SliceDbl.gram S V hV n x x hx hx ux ux]
  exact IntCS.int_sq S _

/-- **for the kernel of 2(n+1) steps** -/
theorem corr_kp (V : MP) (hV : Sy S V) (n : Nat) (w : MP) (c : Q) (hc : ratO.le ratR.zero c)
    (hw : ∀ x : Cf, x.length = S → UC x → ab ratR ratO (evC SU2.N w (cat [x, x])) c) :
    ab ratR ratO (ratR.add (ratR.mul (Nc S (kp S V (n + n + 1)) w) (Zz S (kp S V (n + n + 1)))) (ratR.neg (ratR.mul (Tc S (kp S V (n + n + 1)) w) (Tc S (kp S V (n + n + 1)) w))))
      (ratR.add (ratR.add (ratR.mul (ratR.mul (ratR.mul c c) (ratR.mul (tr S (kp S V (n + n + 1))) (tr S (kp S V (n + n + 1))))) (Gp S (kp S V (n + n + 1))))
        (ratR.mul (ratR.mul (ratR.mul c c) (ratR.mul (tr S (kp S V (n + n + 1))) (tr S (kp S V (n + n + 1))))) (Gp S (kp S V (n + n + 1)))))
        (ratR.add (ratR.mul (ratR.mul (ratR.mul c c) (ratR.mul (tr S (kp S V (n + n + 1))) (tr S (kp S V (n + n + 1))))) (Gp S (kp S V (n + n + 1))))
        (ratR.mul (ratR.mul (ratR.mul c c) (ratR.mul (tr S (kp S V (n + n + 1))) (tr S (kp S V (n + n + 1))))) (Gp S (kp S V (n + n + 1)))))) :=
  corr S _ w (gr_kp S V hV n) c hw hc

/-- ∬ K(x, y)² is the trace at twice the time -/
theorem zz_tr (V : MP) (hV : Sy S V) (n : Nat) : Zz S (kp S V (n + n + 1)) = tr S (kp S V (n + n + 1 + (n + n + 1) + 1)) := by
  rw [tr_ext S _ _ (kp_add S V (n + n + 1) (n + n + 1)), tr_cmp S _ _ (kp_sym S V hV (n + n + 1))]
  rfl

end

end GramCorr

#print axioms GramCorr.fin
#print axioms GramCorr.wt
#print axioms GramCorr.int_two2
#print axioms GramCorr.gap_eq
#print axioms GramCorr.split_int
#print axioms GramCorr.dg_nn
#print axioms GramCorr.corr1
#print axioms GramCorr.corr2
#print axioms GramCorr.av_bd
#print axioms GramCorr.corr
#print axioms GramCorr.corr_kp
#print axioms GramCorr.zz_tr

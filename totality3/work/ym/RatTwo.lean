/-
  ym/RatTwo — T45, CL1-b3 (Band0, region of BandP, step 47m-15eo): **one grid for two boxes, and the mean of the function of a link**.
  The comparison of ym/WtLoss for two boxes needs the same grid and the same one-link sum S₁ for both.
    haar     **G³ ck ≤ ρ S₁**, with ck the mean of the function of a link: the mean of the grid sum over the link is G³ ck exactly
    s1       1 ≤ 2 S₁
    two      **for two boxes with at most N links, one grid with Σ_t g(t⁻¹ y) ≤ 2 S₁^links everywhere, S₁^links ≤ 2 Σ_t g(t⁻¹ y) near the centre, and G³ ck ≤ 2 S₁**
  BandP, Band0 and T45 stay open.  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.CellRat
import ym.TreeWt
import ym.WtAve

namespace RatTwo

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec (of_cert)
open TwistGap (H4 qm qc qn)
open BmpMean (zf gf g1 one_link)
open SliceGp (Un Cf unG cfG)
open LinkIntegral (pwR)
open LinkMass (ck)
open SU2Char (cN)
open BlockSum (sN)
open GaussSum (sm)
open CubeMono (I I_cg)
open GridAve (I_ad I_ml I_mo)
open PolyInv (Ri Li)
open LinkInv (Pd)
open PeakSum (pt)
open PivFun (fe)
open ExpWei (xv)
open GridCfg (tv pts)
open BoxShift TreeAll
open AxOne (Sg)
open LinkSum (Sm)
open LinkNear (mn an sb)
open RatPick (Nx sm_0)
open RatPow (o1)
open CellSum (cg c_un)
open CellRat (e1 e1_u one_l self hi lo Nb Pc)
open GridIt (pl mm)

theorem pw_up (ρ : Q) (h : ratO.le ratR.one ρ) (b : Nat) : ∀ d, ratO.le (pwR ratR ρ b) (pwR ratR ρ (b + d))
  | 0 => ratO.le_refl _
  | d + 1 => by
    have r0 := ratO.le_trans _ _ _ o1 h
    refine ratO.le_trans _ _ _ (pw_up ρ h b d) ?_
    show ratO.le _ (ratR.mul (pwR ratR ρ (b + d)) ρ)
    refine of_cert ratR ratO _ _ _ (mn (GapIterR.pw_nn ρ r0 (b + d)) (sb h)) ?_
    generalize pwR ratR ρ (b + d) = x
    lib_ring

/-- a smaller power -/
theorem up2 (ρ : Q) (r0 : ratO.le ratR.zero ρ) (b N : Nat) (h : b ≤ N) (k : ratO.le (pwR ratR ρ N) (ratR.add ratR.one ratR.one)) : ratO.le (pwR ratR ρ b) (ratR.add ratR.one ratR.one) := by
  cases ratO.le_total ρ ratR.one with
  | inl q =>
    have t := CkMono.pwm _ _ r0 q b
    rw [LinkIntegral.pw_one' ratR b] at t
    refine ratO.le_trans _ _ _ t (of_cert ratR ratO _ _ _ o1 (by lib_ring))
  | inr q =>
    obtain ⟨d, e⟩ := BasePlain.le_ex b N h
    rw [e] at k
    exact ratO.le_trans _ _ _ (pw_up ρ q b d) k

theorem sN_k (c : Q) : ∀ n, sN ratR (fun _ => c) n = ratR.mul (cN ratR n) c
  | 0 => by
    show ratR.zero = ratR.mul ratR.zero c
    lib_ring
  | n + 1 => by
    show ratR.add (sN ratR (fun _ => c) n) c = ratR.mul (ratR.add ratR.one (cN ratR n)) c
    rw [sN_k c n]
    generalize cN ratR n = x
    lib_ring

section
variable (w : Un ratR → Q) (l : List (Un ratR)) (D : Nat) (w0 : ∀ u, ratO.le ratR.zero (w u)) (w1 : sm ratR w l = ratR.one)
  (hq : ∀ f, Pd D f → Ri ratR (unG ratR) w l f ∧ Li ratR (unG ratR) w l f)

/-- the mean of a finite sum -/
theorem I_sN (F : Nat → Un ratR → Q) : ∀ n, I ratR w l (fun u => sN ratR (fun a => F a u) n) = sN ratR (fun a => I ratR w l (F a)) n
  | 0 => WtAve.I_0 w l
  | n + 1 => by
    refine Eq.trans (I_ad w l (fun u => sN ratR (fun a => F a u) n) (F n)) ?_
    rw [I_sN F n]
    rfl

include hq in
/-- **the mean of the grid sum** -/
theorem mean (h e : Q) (G k : Nat) (hk : k ≤ D) : I ratR w l (fun u => Sm (cg h e) G u.1 k) = ratR.mul (cN ratR G) (ratR.mul (cN ratR G) (ratR.mul (cN ratR G) (ck w l k))) := by
  refine Eq.trans (I_sN w l (fun x u => sN ratR (fun y => sN ratR (fun z => pwR ratR (zf (qm ratR (qc ratR (cg h e x y z)) u.1).w) k) G) G) G) ?_
  refine Eq.trans (GridIt.sN_cg _ _ (fun x => ?_) G) (sN_k _ G)
  refine Eq.trans (I_sN w l (fun y u => sN ratR (fun z => pwR ratR (zf (qm ratR (qc ratR (cg h e x y z)) u.1).w) k) G) G) ?_
  refine Eq.trans (GridIt.sN_cg _ _ (fun y => ?_) G) (sN_k _ G)
  refine Eq.trans (I_sN w l (fun z u => pwR ratR (zf (qm ratR (qc ratR (cg h e x y z)) u.1).w) k) G) ?_
  exact Eq.trans (GridIt.sN_cg _ _ (fun z => one_link w l D hq k hk ⟨cg h e x y z, c_un h e x y z⟩) G) (sN_k _ G)

include w0 w1 hq in
/-- **the mean of the function of a link against the sum** -/
theorem haar (h e : Q) (G k : Nat) (hk : k ≤ D) (B : Q) (H : ∀ u : H4 Q, qn ratR u = ratR.one → ratO.le (Sm (cg h e) G u k) B) :
    ratO.le (ratR.mul (cN ratR G) (ratR.mul (cN ratR G) (ratR.mul (cN ratR G) (ck w l k)))) B := by
  rw [← mean w l D hq h e G k hk]
  have t := I_mo w l w0 (fun u => Sm (cg h e) G u.1 k) (fun _ => B) (fun u _ => H u.1 u.2)
  rw [TreeWt.cs1 w l w1] at t
  exact t
end

/-- **one grid for two boxes** -/
theorem two {i j i' j' : Nat} {T : Trs i j} {T2 : Trs i' j'} (S : Sg T) (S2 : Sg T2) (N m K : Nat) (N1 : 1 ≤ N) (n1 : S.b ≤ N) (n2 : S2.b ≤ N) (hm : 280 * N ≤ m) (hK : 4 * (48 * m * (48 * m)) * (4 * (48 * m * (48 * m))) * (4 * (48 * m * (48 * m))) ≤ K * K) :
    ∃ (G : Nat) (h e v S1 : Q), 1 ≤ G ∧ (e = ratR.neg (ratR.add (ratR.add v v) v) ∧ ratR.add e (ratR.mul (cN ratR G) h) = ratR.add (ratR.add v v) v) ∧ ratO.le ratR.zero v ∧ ratR.mul (cN ratR K) (ratR.add v v) = cN ratR (48 * m) ∧ ratO.le ratR.one (ratR.mul (ratR.add ratR.one ratR.one) S1) ∧ ratO.le ratR.zero S1 ∧
      (∀ x, x < G → ratO.le (ratR.mul (pt h e x) (pt h e x)) (ratR.mul (ratR.add (ratR.add v v) (ratR.add v v)) (ratR.add (ratR.add v v) (ratR.add v v)))) ∧
      (∀ b y : Cf ratR S.b, ratO.le (sm ratR (fun z => gf (K * K) S.b b ((cfG ratR S.b).mu ((cfG ratR S.b).iv (tv S (fe (T.b + S.b) (xv h e (T.b + S.b) z)))) y)) (pts G (T.b + S.b))) (ratR.mul (ratR.add ratR.one ratR.one) (pl S1 S.b))) ∧
      (∀ b y : Cf ratR S.b, Nb v S b y → ratO.le (pl S1 S.b) (ratR.mul (ratR.add ratR.one ratR.one) (sm ratR (fun z => gf (K * K) S.b b ((cfG ratR S.b).mu ((cfG ratR S.b).iv (tv S (fe (T.b + S.b) (xv h e (T.b + S.b) z)))) y)) (pts G (T.b + S.b))))) ∧
      (∀ b y : Cf ratR S2.b, ratO.le (sm ratR (fun z => gf (K * K) S2.b b ((cfG ratR S2.b).mu ((cfG ratR S2.b).iv (tv S2 (fe (T2.b + S2.b) (xv h e (T2.b + S2.b) z)))) y)) (pts G (T2.b + S2.b))) (ratR.mul (ratR.add ratR.one ratR.one) (pl S1 S2.b))) ∧
      ∀ (w : Un ratR → Q) (l : List (Un ratR)) (D : Nat), (∀ u, ratO.le ratR.zero (w u)) → sm ratR w l = ratR.one → (∀ f, Pd D f → Ri ratR (unG ratR) w l f ∧ Li ratR (unG ratR) w l f) → K * K ≤ D →
        ratO.le (ratR.mul (cN ratR G) (ratR.mul (cN ratR G) (ratR.mul (cN ratR G) (ck w l (K * K))))) (ratR.mul (ratR.add ratR.one ratR.one) S1) := by
  obtain ⟨G, h, e, v, ρ, G1, hcv, v0, hv, ρ0, h2, hp, H⟩ := RatPick.pick N m K N1 hm hK
  have s0 := sm_0 (cg h e) (c_un h e) G e1 e1_u (K * K)
  have r2 : ratO.le ρ (ratR.add ratR.one ratR.one) := by
    have t := up2 ρ ρ0 1 N N1 h2
    change ratO.le (ratR.mul ratR.one ρ) _ at t
    rw [ratR.one_mul] at t
    exact t
  have b : ∀ u : H4 Q, qn ratR u = ratR.one → ratO.le (Sm (cg h e) G u (K * K)) (ratR.mul (ratR.add ratR.one ratR.one) (Sm (cg h e) G e1 (K * K))) := fun u hu =>
    ratO.le_trans _ _ _ (one_l h e v ρ G (K * K) v0 H u hu) (mm _ _ _ _ ρ0 s0 r2 (ratO.le_refl _))
  exact ⟨G, h, e, v, Sm (cg h e) G e1 (K * K), G1, hcv, v0, hv, ratO.le_trans _ _ _ (self h e G (K * K) G1) (b _ (c_un h e 0 0 0)), s0, hp,
    fun b y => hi h e v ρ G (K * K) v0 ρ0 H S (up2 ρ ρ0 _ N n1 h2) b y, fun b y hn => lo h e v ρ G (K * K) H S (up2 ρ ρ0 _ N n1 h2) b y hn,
    fun b y => hi h e v ρ G (K * K) v0 ρ0 H S2 (up2 ρ ρ0 _ N n2 h2) b y,
    fun w l D w0 w1 hq hk => haar w l D w0 w1 hq h e G (K * K) hk _ b⟩

end RatTwo
#print axioms RatTwo.pw_up
#print axioms RatTwo.up2
#print axioms RatTwo.sN_k
#print axioms RatTwo.I_sN
#print axioms RatTwo.mean
#print axioms RatTwo.haar
#print axioms RatTwo.two

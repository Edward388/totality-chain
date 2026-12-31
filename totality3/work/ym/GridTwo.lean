/-
  ym/GridTwo — T45, CL1-b3 (Band0, region of BandP, step 47m-15ez): **two grids of one step for the two boxes, and the mean of the function of a link**.
  The first box has the short grid of ym/PickTwo, the doubled box the long grid.  S₁ is the sum of the link 1 over the short grid.
    hi2    the grid sum of the doubled box over the long grid is at most 2 S₁^links
    two    **the four facts of ym/RatTwo.two for the two grids**: the bounds above for both boxes, the bound below near the centre for the first box, and G³ ck ≤ 2 S₁ for the short grid
  These are the hypotheses on the grids in ym/LatWt.  BandP, Band0 and T45 stay open.  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.RatTwo
import ym.PickTwo

namespace GridTwo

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

open RatTwo (up2 haar)

/-- **the sum over another grid, from above** -/
theorem hi2 {i j : Nat} {T : Trs i j} (S : Sg T) (h e ρ s : Q) (G k : Nat) (ρ0 : ratO.le ratR.zero ρ) (s0 : ratO.le ratR.zero s) (H : ∀ u : H4 Q, qn ratR u = ratR.one → ratO.le (Sm (cg h e) G u k) (ratR.mul ρ s))
    (h2 : ratO.le (pwR ratR ρ S.b) (ratR.add ratR.one ratR.one)) (b y : Cf ratR S.b) :
    ratO.le (sm ratR (fun z => gf k S.b b ((cfG ratR S.b).mu ((cfG ratR S.b).iv (tv S (fe (T.b + S.b) (xv h e (T.b + S.b) z)))) y)) (pts G (T.b + S.b))) (ratR.mul (ratR.add ratR.one ratR.one) (pl s S.b)) := by
  rw [CellSum.sum]
  have a := GridBlk.pn_hi (fun m => Sm (cg h e) G (CellSum.uu S b y m) k) _ (mn ρ0 s0) (fun m => ⟨sm_0 _ (c_un h e) G _ (CellSum.uu_1 S b y m) k, H _ (CellSum.uu_1 S b y m)⟩) S.b
  rw [CellRat.pl_mu, CellRat.pl_pw ρ] at a
  exact ratO.le_trans _ _ _ a (mm _ _ _ _ (GapIterR.pw_nn _ ρ0 S.b) (GridIt.pl_nn _ s0 S.b) h2 (ratO.le_refl _))

/-- the short grid -/
def lo3 (v : Q) : Q := ratR.neg (ratR.add (ratR.add v v) v)

set_option maxHeartbeats 1000000 in
/-- **the two grids for the two boxes** -/
theorem two {i j i' j' : Nat} {T : Trs i j} {T2 : Trs i' j'} (S : Sg T) (S2 : Sg T2) (N m m2 r K : Nat) (N1 : 1 ≤ N) (n1 : S.b ≤ N) (n2 : S2.b ≤ N) (hm : 280 * N ≤ m) (hm2 : m ≤ m2) (hr : 2 * m ≤ r)
    (hK : 4 * (48 * m2 * (48 * m2)) * (4 * (48 * m2 * (48 * m2))) * (4 * (48 * m2 * (48 * m2))) ≤ K * K) :
    ∃ (G G2 : Nat) (h v v2 S1 : Q), 1 ≤ G ∧ ratO.le ratR.zero h ∧ ratR.mul (ratR.mul (cN ratR K) (cN ratR (r + 2))) h = ratR.one ∧
      ratR.add (lo3 v) (ratR.mul (cN ratR G) h) = ratR.add (ratR.add v v) v ∧ ratR.add (lo3 v2) (ratR.mul (cN ratR G2) h) = ratR.add (ratR.add v2 v2) v2 ∧
      ratO.le ratR.zero v ∧ ratR.mul (cN ratR K) (ratR.add v v) = cN ratR (48 * m) ∧ ratR.mul (cN ratR K) (ratR.add v2 v2) = cN ratR (48 * m2) ∧
      G = 48 * m * (r + 2) + 48 * m * (r + 2) + 48 * m * (r + 2) ∧ ratO.le ratR.one (ratR.mul (ratR.add ratR.one ratR.one) S1) ∧ ratO.le ratR.zero S1 ∧
      (∀ x, x < G → ratO.le (ratR.mul (pt h (lo3 v) x) (pt h (lo3 v) x)) (ratR.mul (ratR.add (ratR.add v v) (ratR.add v v)) (ratR.add (ratR.add v v) (ratR.add v v)))) ∧
      (∀ b y : Cf ratR S.b, ratO.le (sm ratR (fun z => gf (K * K) S.b b ((cfG ratR S.b).mu ((cfG ratR S.b).iv (tv S (fe (T.b + S.b) (xv h (lo3 v) (T.b + S.b) z)))) y)) (pts G (T.b + S.b))) (ratR.mul (ratR.add ratR.one ratR.one) (pl S1 S.b))) ∧
      (∀ b y : Cf ratR S.b, Nb v S b y → ratO.le (pl S1 S.b) (ratR.mul (ratR.add ratR.one ratR.one) (sm ratR (fun z => gf (K * K) S.b b ((cfG ratR S.b).mu ((cfG ratR S.b).iv (tv S (fe (T.b + S.b) (xv h (lo3 v) (T.b + S.b) z)))) y)) (pts G (T.b + S.b))))) ∧
      (∀ b y : Cf ratR S2.b, ratO.le (sm ratR (fun z => gf (K * K) S2.b b ((cfG ratR S2.b).mu ((cfG ratR S2.b).iv (tv S2 (fe (T2.b + S2.b) (xv h (lo3 v2) (T2.b + S2.b) z)))) y)) (pts G2 (T2.b + S2.b))) (ratR.mul (ratR.add ratR.one ratR.one) (pl S1 S2.b))) ∧
      ∀ (w : Un ratR → Q) (l : List (Un ratR)) (D : Nat), (∀ u, ratO.le ratR.zero (w u)) → sm ratR w l = ratR.one → (∀ f, Pd D f → Ri ratR (unG ratR) w l f ∧ Li ratR (unG ratR) w l f) → K * K ≤ D →
        ratO.le (ratR.mul (cN ratR G) (ratR.mul (cN ratR G) (ratR.mul (cN ratR G) (ck w l (K * K))))) (ratR.mul (ratR.add ratR.one ratR.one) S1) := by
  obtain ⟨G, G2, h, v, v2, ρ, G1, h0, hh, c1, c2, v0, kv, kv2, ρ0, h2, eG, hp, H, H2⟩ := PickTwo.pick N m m2 r K N1 hm hm2 hr hK
  have s0 := sm_0 (cg h (lo3 v)) (c_un h (lo3 v)) G e1 e1_u (K * K)
  have n0 := CellRat.nx_0 v v0
  have r2 : ratO.le ρ (ratR.add ratR.one ratR.one) := by
    have t := up2 ρ ρ0 1 N N1 h2
    change ratO.le (ratR.mul ratR.one ρ) _ at t
    rw [ratR.one_mul] at t
    exact t
  have b : ∀ u : H4 Q, qn ratR u = ratR.one → ratO.le (Sm (cg h (lo3 v)) G u (K * K)) (ratR.mul (ratR.add ratR.one ratR.one) (Sm (cg h (lo3 v)) G e1 (K * K))) := fun u hu =>
    ratO.le_trans _ _ _ (one_l h (lo3 v) v ρ G (K * K) v0 H u hu) (mm _ _ _ _ ρ0 s0 r2 (ratO.le_refl _))
  exact ⟨G, G2, h, v, v2, Sm (cg h (lo3 v)) G e1 (K * K), G1, h0, hh, c1, c2, v0, kv, kv2, eG, ratO.le_trans _ _ _ (self h (lo3 v) G (K * K) G1) (b _ (c_un h (lo3 v) 0 0 0)), s0, hp,
    fun b y => hi h (lo3 v) v ρ G (K * K) v0 ρ0 H S (up2 ρ ρ0 _ N n1 h2) b y, fun b y hn => lo h (lo3 v) v ρ G (K * K) H S (up2 ρ ρ0 _ N n1 h2) b y hn,
    fun b y => hi2 S2 h (lo3 v2) ρ _ G2 (K * K) ρ0 s0 (fun u hu => H2 u e1 hu e1_u o1 n0 n0 n0) (up2 ρ ρ0 _ N n2 h2) b y,
    fun w l D w0 w1 hq hk => haar w l D w0 w1 hq h (lo3 v) G (K * K) hk _ b⟩

end GridTwo
#print axioms GridTwo.hi2
#print axioms GridTwo.two

/-
  ym/CellRat — T45, CL1-b3 (Band0, region of BandP, step 47m-15em): **the grid sum of the function of a cell is the same number up to a factor 2**.
  With the numbers of ym/RatPick for the N links of the box, P the N-th power of the sum of the link 1:
    hi       **Σ_t g(t⁻¹ y) ≤ 2 P for every y**
    lo       **P ≤ 2 Σ_t g(t⁻¹ y) when every link of y b⁻¹ is near 1**
    pos      1 ≤ 2 P
    all      the three together, with the numbers chosen
  These are the hypotheses on the sums in ym/WtAve.  BandP, Band0 and T45 stay open.  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.RatPick

namespace CellRat

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec (of_cert)
open TwistGap (H4 V3 qm qc qn)
open BmpMean (zf gf)
open SliceGp (Cf cfG)
open LinkIntegral (pwR)
open SU2Char (cN)
open BlockSum (sN)
open GaussSum (sm)
open PeakSum (pt)
open PivFun (fe)
open ExpWei (xv)
open GridCfg (tv pts)
open BoxShift TreeAll
open AxOne (Sg)
open LinkSum (Sm S3)
open LinkNear (mn an sb)
open RatPick (Nx sm_0)
open RatPow (o1)
open CellSum (cg c_un uu uu_1)
open GridBlk (Pn pn_hi pn_lo)
open GridIt (pl pl_nn mm)

/-- the link 1 -/
def e1 : H4 Q := ⟨ratR.one, ⟨ratR.zero, ratR.zero, ratR.zero⟩⟩
theorem e1_u : qn ratR e1 = ratR.one := by
  dsimp only [e1, qn, TwistGap.nr, TwistGap.dot]
  lib_ring

theorem pl_pw (c : Q) : ∀ n, pl c n = pwR ratR c n
  | 0 => rfl
  | n + 1 => by
    show ratR.mul c (pl c n) = ratR.mul (pwR ratR c n) c
    rw [pl_pw c n]
    exact ratR.mul_comm _ _
theorem pl_mu (a b : Q) : ∀ n, pl (ratR.mul a b) n = ratR.mul (pl a n) (pl b n)
  | 0 => (ratR.one_mul _).symm
  | n + 1 => by
    show ratR.mul (ratR.mul a b) (pl (ratR.mul a b) n) = ratR.mul (ratR.mul a (pl a n)) (ratR.mul b (pl b n))
    rw [pl_mu a b n]
    generalize pl a n = x
    generalize pl b n = y
    lib_ring

/-- the first term of a sum -/
theorem s_1 (f : Nat → Q) (f0 : ∀ a, ratO.le ratR.zero (f a)) (n : Nat) : ratO.le (f 0) (sN ratR f (n + 1)) := by
  rw [PeakSum.sN_f]
  refine of_cert ratR ratO _ _ _ (LinkSum.sN_0 (fun a => f (a + 1)) (fun a => f0 (a + 1)) n) ?_
  generalize sN ratR (fun a => f (a + 1)) n = x
  generalize f 0 = y
  lib_ring

set_option maxRecDepth 100000 in
/-- the sum of a link which is a point of the grid -/
theorem self (h e : Q) (G k : Nat) (G1 : 1 ≤ G) : ratO.le ratR.one (Sm (cg h e) G (cg h e 0 0 0) k) := by
  cases G with
  | zero => exact absurd G1 (Nat.not_succ_le_zero 0)
  | succ n =>
    have nn : ∀ x y z, ratO.le ratR.zero (pwR ratR (zf (qm ratR (qc ratR (cg h e x y z)) (cg h e 0 0 0)).w) k) := fun x y z => GapIterR.pw_nn _ (LinkSum.zf_n _ _ (c_un h e x y z) (c_un h e 0 0 0)) k
    have t : pwR ratR (zf (qm ratR (qc ratR (cg h e 0 0 0)) (cg h e 0 0 0)).w) k = ratR.one := by
      have q : (qm ratR (qc ratR (cg h e 0 0 0)) (cg h e 0 0 0)).w = ratR.one := by
        refine Eq.trans ?_ (c_un h e 0 0 0)
        generalize cg h e 0 0 0 = a
        cases a with | mk a v =>
        cases v
        dsimp only [qm, qc, qn, TwistGap.nr, TwistGap.dot, TwistGap.ng]
        lib_ring
      rw [q]
      have z : zf ratR.one = ratR.one := by
        unfold zf
        refine Eq.trans ?_ LinkMass.hh1
        generalize WedgeLoss.hf = z
        lib_ring
      rw [z]
      exact LinkIntegral.pw_one' ratR k
    refine ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ t.symm) ?_
    exact ratO.le_trans _ _ _ (s_1 (fun z => pwR ratR (zf (qm ratR (qc ratR (cg h e 0 0 z)) (cg h e 0 0 0)).w) k) (fun z => nn 0 0 z) n)
      (ratO.le_trans _ _ _ (s_1 (fun y => sN ratR (fun z => pwR ratR (zf (qm ratR (qc ratR (cg h e 0 y z)) (cg h e 0 0 0)).w) k) (n + 1)) (fun y => LinkSum.sN_0 _ (fun z => nn 0 y z) _) n)
        (s_1 (fun x => sN ratR (fun y => sN ratR (fun z => pwR ratR (zf (qm ratR (qc ratR (cg h e x y z)) (cg h e 0 0 0)).w) k) (n + 1)) (n + 1)) (fun x => LinkSum.sN_0 _ (fun y => LinkSum.sN_0 _ (fun z => nn x y z) _) _) n))

section
variable (h e v ρ : Q) (G k : Nat) (v0 : ratO.le ratR.zero v) (ρ0 : ratO.le ratR.zero ρ)
  (H : ∀ u u' : H4 Q, qn ratR u = ratR.one → qn ratR u' = ratR.one → ratO.le ratR.zero u'.w → Nx v u'.v.x → Nx v u'.v.y → Nx v u'.v.z → ratO.le (Sm (cg h e) G u k) (ratR.mul ρ (Sm (cg h e) G u' k)))

/-- the number P -/
def Pc (N : Nat) : Q := pl (Sm (cg h e) G e1 k) N
theorem pc_0 (N : Nat) : ratO.le ratR.zero (Pc h e G k N) := pl_nn _ (sm_0 _ (c_un h e) G e1 e1_u k) N

include v0 in
theorem nx_0 : Nx v ratR.zero := ⟨of_cert ratR ratO _ _ _ v0 (by lib_ring), v0⟩

include v0 H in
theorem one_l (u : H4 Q) (hu : qn ratR u = ratR.one) : ratO.le (Sm (cg h e) G u k) (ratR.mul ρ (Sm (cg h e) G e1 k)) :=
  H u e1 hu e1_u o1 (nx_0 v v0) (nx_0 v v0) (nx_0 v v0)

include v0 ρ0 H in
/-- **P is not small** -/
theorem pos (G1 : 1 ≤ G) (N : Nat) (h2 : ratO.le (pwR ratR ρ N) (ratR.add ratR.one ratR.one)) : ratO.le ratR.one (ratR.mul (ratR.add ratR.one ratR.one) (Pc h e G k N)) := by
  have a := ratO.le_trans _ _ _ (self h e G k G1) (one_l h e v ρ G k v0 H _ (c_un h e 0 0 0))
  have b := CkMono.pwm _ _ o1 a N
  rw [LinkIntegral.pw_one' ratR N, ← pl_pw, pl_mu, pl_pw ρ] at b
  exact ratO.le_trans _ _ _ b (mm _ _ _ _ (GapIterR.pw_nn _ ρ0 N) (pc_0 h e G k N) h2 (ratO.le_refl _))

variable {i j : Nat} {T : Trs i j} (S : Sg T) (h2 : ratO.le (pwR ratR ρ S.b) (ratR.add ratR.one ratR.one)) (b y : Cf ratR S.b)

include v0 ρ0 H h2 in
/-- **from above, for every configuration** -/
theorem hi : ratO.le (sm ratR (fun z => gf k S.b b ((cfG ratR S.b).mu ((cfG ratR S.b).iv (tv S (fe (T.b + S.b) (xv h e (T.b + S.b) z)))) y)) (pts G (T.b + S.b))) (ratR.mul (ratR.add ratR.one ratR.one) (Pc h e G k S.b)) := by
  rw [CellSum.sum]
  have s0 := sm_0 (cg h e) (c_un h e) G e1 e1_u k
  have a := pn_hi (fun m => Sm (cg h e) G (uu S b y m) k) _ (mn ρ0 s0) (fun m => ⟨sm_0 _ (c_un h e) G _ (uu_1 S b y m) k, one_l h e v ρ G k v0 H _ (uu_1 S b y m)⟩) S.b
  rw [pl_mu, pl_pw ρ] at a
  exact ratO.le_trans _ _ _ a (mm _ _ _ _ (GapIterR.pw_nn _ ρ0 S.b) (pc_0 h e G k S.b) h2 (ratO.le_refl _))

theorem pn_sc (c : Q) (g : Nat → Q) : ∀ N, Pn (fun m => ratR.mul c (g m)) N = ratR.mul (pl c N) (Pn g N)
  | 0 => (ratR.one_mul _).symm
  | N + 1 => by
    show ratR.mul (ratR.mul c (g N)) (Pn (fun m => ratR.mul c (g m)) N) = ratR.mul (ratR.mul c (pl c N)) (ratR.mul (g N) (Pn g N))
    rw [pn_sc c g N]
    generalize pl c N = x
    generalize Pn g N = y
    lib_ring
theorem pn_0 (g : Nat → Q) (g0 : ∀ m, ratO.le ratR.zero (g m)) : ∀ N, ratO.le ratR.zero (Pn g N)
  | 0 => o1
  | N + 1 => mn (g0 N) (pn_0 g g0 N)

/-- the configuration is near b -/
def Nb : Prop := ∀ m, m < S.b → ratO.le ratR.zero (uu S b y m).w ∧ Nx v (uu S b y m).v.x ∧ Nx v (uu S b y m).v.y ∧ Nx v (uu S b y m).v.z

include H h2 in
/-- **from below, near b** -/
theorem lo (hn : Nb v S b y) : ratO.le (Pc h e G k S.b) (ratR.mul (ratR.add ratR.one ratR.one) (sm ratR (fun z => gf k S.b b ((cfG ratR S.b).mu ((cfG ratR S.b).iv (tv S (fe (T.b + S.b) (xv h e (T.b + S.b) z)))) y)) (pts G (T.b + S.b)))) := by
  rw [CellSum.sum]
  have a := pn_lo (fun m => ratR.mul ρ (Sm (cg h e) G (uu S b y m) k)) _ (sm_0 _ (c_un h e) G e1 e1_u k) S.b (fun m hm => by
    obtain ⟨w0, x1, x2, x3⟩ := hn m hm
    exact H e1 _ e1_u (uu_1 S b y m) w0 x1 x2 x3)
  rw [pn_sc, pl_pw ρ] at a
  have p0 := pn_0 (fun m => Sm (cg h e) G (uu S b y m) k) (fun m => sm_0 _ (c_un h e) G _ (uu_1 S b y m) k) S.b
  exact ratO.le_trans _ _ _ a (of_cert ratR ratO _ _ _ (mn (sb h2) p0) (by
    generalize Pn _ S.b = x
    generalize pwR ratR ρ S.b = r
    lib_ring))
end

/-- **the three together** -/
theorem all {i j : Nat} {T : Trs i j} (S : Sg T) (m K : Nat) (N1 : 1 ≤ S.b) (hm : 280 * S.b ≤ m) (hK : 4 * (48 * m * (48 * m)) * (4 * (48 * m * (48 * m))) * (4 * (48 * m * (48 * m))) ≤ K * K) :
    ∃ (G : Nat) (h e v P : Q), 1 ≤ G ∧ (e = ratR.neg (ratR.add (ratR.add v v) v) ∧ ratR.add e (ratR.mul (cN ratR G) h) = ratR.add (ratR.add v v) v) ∧ ratO.le ratR.zero v ∧ ratR.mul (cN ratR K) (ratR.add v v) = cN ratR (48 * m) ∧ ratO.le ratR.one (ratR.mul (ratR.add ratR.one ratR.one) P) ∧
      (∀ x, x < G → ratO.le (ratR.mul (pt h e x) (pt h e x)) (ratR.mul (ratR.add (ratR.add v v) (ratR.add v v)) (ratR.add (ratR.add v v) (ratR.add v v)))) ∧
      (∀ b y : Cf ratR S.b, ratO.le (sm ratR (fun z => gf (K * K) S.b b ((cfG ratR S.b).mu ((cfG ratR S.b).iv (tv S (fe (T.b + S.b) (xv h e (T.b + S.b) z)))) y)) (pts G (T.b + S.b))) (ratR.mul (ratR.add ratR.one ratR.one) P)) ∧
      ∀ b y : Cf ratR S.b, Nb v S b y → ratO.le P (ratR.mul (ratR.add ratR.one ratR.one) (sm ratR (fun z => gf (K * K) S.b b ((cfG ratR S.b).mu ((cfG ratR S.b).iv (tv S (fe (T.b + S.b) (xv h e (T.b + S.b) z)))) y)) (pts G (T.b + S.b)))) := by
  obtain ⟨G, h, e, v, ρ, G1, hcv, v0, hv, ρ0, h2, hp, H⟩ := RatPick.pick S.b m K N1 hm hK
  exact ⟨G, h, e, v, Pc h e G (K * K) S.b, G1, hcv, v0, hv, pos h e v ρ G (K * K) v0 ρ0 H G1 S.b h2, hp, fun b y => hi h e v ρ G (K * K) v0 ρ0 H S h2 b y, fun b y hn => lo h e v ρ G (K * K) H S h2 b y hn⟩

end CellRat
#print axioms CellRat.e1_u
#print axioms CellRat.pl_pw
#print axioms CellRat.pl_mu
#print axioms CellRat.s_1
#print axioms CellRat.self
#print axioms CellRat.pc_0
#print axioms CellRat.nx_0
#print axioms CellRat.one_l
#print axioms CellRat.pos
#print axioms CellRat.hi
#print axioms CellRat.pn_sc
#print axioms CellRat.pn_0
#print axioms CellRat.lo
#print axioms CellRat.all

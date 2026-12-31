/-
  ym/ModeRat — T45, CL1-b3 (Band0, region of BandP, step 47m-15ah): the ratio of the determinants for the numbered modes of a slice, all masses raised by μ > 0.
    list_r   the modes of the shells and the mode (0,0,0) together (ym/NearDir.ratio, ym/MassUp.both)
    num_r    **∏_k (dt(m_k + μ) + 4) ≤ (C (1 + c))² ∏_k dt(m_k + μ)** over the numbered modes k of a slice, dt the determinant of the periodic ring of length
             n = 2 T, c n² μ ≥ 4, with C depending only on the ratio p + 1 of the sides
  No condition on the size of the slice.  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.ProdNum
import ym.MassUp

namespace ModeRat

open YMChain QBinom UVRec GaussLoss GaussSum ModeMass
open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open OrthSys HalfOb RingForm RingMode AddRing
open NumSys (Nm' nj)
open TwShell (sh en2 ms)
open TwGroup (pw_nn)
open SU2Char (cN)

/-- the constants of ym/NearDir.ratio -/
def k1 (p : Nat) : Q := TwGroup.pw ratR (cN ratR 3) ((p + 1) * (4 * ((p + 1) * (p + 1))))
def k2 (p : Nat) : Q := ratR.mul (TwGroup.pw ratR (cN ratR 16) ((p + 1) * (4 * ((p + 1) * (p + 1))))) (TwGroup.pw ratR (ratR.add ratR.one (ratR.mul (cN ratR (p + 1)) (cN ratR (p + 1)))) ((p + 1) * (26 * ((p + 1) * (p + 1)))))

/-- the determinant of the ring of length n with the mass m + μ -/
def du (n : Nat) (μ m : Q) : Q := dt ratR (ratR.add m μ) n

theorem o1 : ratO.le ratR.zero ratR.one := GaussPos.one_nn ratR ratO

theorem k1_nn (p : Nat) : ratO.le ratR.zero (k1 p) := pw_nn ratR ratO o1 _ (SU2CharExp.cN_nn ratR ratO o1 3) _

theorem k2_nn (p : Nat) : ratO.le ratR.zero (k2 p) := by
  have a := SU2CharExp.cN_nn ratR ratO o1 (p + 1)
  exact ratO.mul_nonneg _ _ (pw_nn ratR ratO o1 _ (SU2CharExp.cN_nn ratR ratO o1 16) _) (pw_nn ratR ratO o1 _ (nn_add ratR ratO _ _ o1 (ratO.mul_nonneg _ _ a a)) _)

theorem fo_p : YMChain.Pos ratR ratO (fo ratR) := HomPos.pos_ge _ (of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ o1 (nn_add ratR ratO _ _ o1 o1)) (by
  unfold fo tw
  lib_ring))

/-- positive determinants -/
theorem du_p (n : Nat) (hn : 0 < n) (μ : Q) (hμ : YMChain.Pos ratR ratO μ) (m : Q) (hm : ratO.le ratR.zero m) : YMChain.Pos ratR ratO (du n μ m) := by
  have cn := ActLog.cN_pos n hn
  have l := HomPos.pos_mul _ _ (HomPos.pos_mul _ _ cn cn) hμ
  have a := ratO.le_trans _ _ _ (dt_low ratR ratO o1 μ hμ.1 n) (MassUp.dt_up ratR ratO o1 μ (ratR.add m μ) hμ.1 (of_cert ratR ratO _ _ _ hm (by lib_ring)) n)
  exact ⟨ratO.le_trans _ _ _ l.1 a, fun z => l.2 (ratO.le_antisymm _ _ (by
    unfold du at z
    rw [z] at a
    exact a) l.1)⟩

theorem lp_pos {A : Type} (f : A → Q) : ∀ l : List A, (∀ a, a ∈ l → YMChain.Pos ratR ratO (f a)) → YMChain.Pos ratR ratO (GaussLoss.pr ratR f l)
  | [], _ => HomPos.pos_ge _ (ratO.le_refl _)
  | a :: l, h => HomPos.pos_mul _ _ (h a (List.Mem.head _)) (lp_pos f l (fun b hb => h b (List.Mem.tail _ hb)))

/-- the masses in the shells are positive -/
theorem fl_pos (A B C : Nat → Q) (h : Nat) (hh : 0 < h) (DA : NearDir.Drn ratR ratO h A) (DB : NearDir.Drn ratR ratO h B) (DC : NearDir.Drn ratR ratO h C) :
    ∀ J, J ≤ h → ∀ m, m ∈ flat (sh (en2 h) (ms ratR A B C)) J → YMChain.Pos ratR ratO m
  | 0, _, _, hm => nomatch hm
  | J + 1, hJ, m, hm => by
    cases TorusComb.mem_ap m _ _ hm with
    | inr x => exact fl_pos A B C h hh DA DB DC J (Nat.le_of_succ_le hJ) m x
    | inl x =>
      obtain ⟨a, b⟩ := NearDir.low ratR ratO A B C o1 h DA DB DC J hJ m x
      refine ⟨a, fun z => ?_⟩
      have cj := ActLog.cN_pos (J + 1) (Nat.succ_pos J)
      have l := HomPos.pos_mul _ _ fo_p (HomPos.pos_mul _ _ cj cj)
      rw [z] at b
      refine l.2 (ratO.le_antisymm _ _ (ratO.le_trans _ _ _ b (R2aAbs.leq ratR ratO _ _ ?_)) l.1)
      show ratR.mul (ratR.mul (cN ratR (h + h + (h + h))) (cN ratR (h + h + (h + h)))) ratR.zero = ratR.zero
      generalize cN ratR (h + h + (h + h)) = y
      lib_ring

theorem ms0 (A B C : Nat → Q) (a b c : Nat) : ratO.le ratR.zero (ms ratR A B C a b c) := TwShell.ms_nn ratR ratO A B C a b c

/-- **the shells and the mode (0,0,0)** -/
theorem list_r (p g T : Nat) (hT : 4 * g + 4 * g ≤ T) (hg : 0 < (p + 1) * g) (A B C : Nat → Q) (DA : NearDir.Drn ratR ratO ((p + 1) * g) A) (DB : NearDir.Drn ratR ratO ((p + 1) * g) B)
    (DC : NearDir.Drn ratR ratO ((p + 1) * g) C) (μ c : Q) (hμ : YMChain.Pos ratR ratO μ) (c0 : ratO.le ratR.zero c) (hc : ratO.le (fo ratR) (ratR.mul c (ratR.mul (ratR.mul (cN ratR (T + T)) (cN ratR (T + T))) μ))) :
    ratO.le (ratR.mul (k1 p) (ratR.mul (ratR.add (du (T + T) μ (ms ratR A B C 0 0 0)) (fo ratR)) (GaussLoss.pr ratR (fun m => ratR.add (du (T + T) μ m) (fo ratR)) (flat (sh (en2 ((p + 1) * g)) (ms ratR A B C)) ((p + 1) * g)))))
      (ratR.mul (ratR.mul (k2 p) (ratR.add ratR.one c)) (ratR.mul (du (T + T) μ (ms ratR A B C 0 0 0)) (GaussLoss.pr ratR (du (T + T) μ) (flat (sh (en2 ((p + 1) * g)) (ms ratR A B C)) ((p + 1) * g))))) := by
  have rp : ∀ j, YMChain.Pos ratR ratO (cN ratR (j + 1)) := fun j => ActLog.cN_pos (j + 1) (Nat.succ_pos j)
  have q3 := HomPos.pos_mul _ _ fo_p (HomPos.pos_mul _ _ fo_p fo_p)
  have tp : 0 < T + T := by
    have g0 : 0 < g := by
      cases g with
      | zero =>
        rw [Nat.mul_zero] at hg
        exact absurd hg (Nat.lt_irrefl 0)
      | succ g => exact Nat.succ_pos g
    have a : 0 < 4 * g + 4 * g := Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le g0 (Nat.le_of_eq (Nat.one_mul g).symm)) (Nat.le_trans (Nat.mul_le_mul_right g (Nat.succ_le_succ (Nat.zero_le 3))) (Nat.le_add_right _ _))
    exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le a hT) (Nat.le_add_right T T)
  have R := (NearDir.ratio ratR ratO o1 (fun j => invQ (cN ratR (j + 1))) (fun j => mul_invQ _ (rp j).2) (fun j => (SphPos.inv_pos _ (rp j)).1) (invQ (ratR.mul (fo ratR) (ratR.mul (fo ratR) (fo ratR)))) (mul_invQ _ q3.2) (SphPos.inv_pos _ q3).1
    p g T hT A B C DA DB DC (fun _ => fo ratR) (fun _ => fo_p.1) (fun _ => ratO.le_refl _)).2
  have fp := fl_pos A B C ((p + 1) * g) hg DA DB DC ((p + 1) * g) (Nat.le_refl _)
  have pp : YMChain.Pos ratR ratO (GaussLoss.pr ratR (fun m => dt ratR m (T + T)) (flat (sh (en2 ((p + 1) * g)) (ms ratR A B C)) ((p + 1) * g))) := lp_pos _ _ (fun m hm => by
    have cn := ActLog.cN_pos (T + T) tp
    have l := HomPos.pos_mul _ _ (HomPos.pos_mul _ _ cn cn) (fp m hm)
    have a := dt_low ratR ratO o1 m (fp m hm).1 (T + T)
    exact ⟨ratO.le_trans _ _ _ l.1 a, fun z => l.2 (ratO.le_antisymm _ _ (by
      rw [z] at a
      exact a) l.1)⟩)
  have BB := MassUp.both ratR ratO o1 (T + T) μ c hμ.1 c0 hc (fun _ => fo ratR) (fun _ => fo_p.1) (fun _ => ratO.le_refl _) (flat (sh (en2 ((p + 1) * g)) (ms ratR A B C)) ((p + 1) * g)) [ms ratR A B C 0 0 0]
    (fun m hm => (fp m hm).1) (fun m hm => by
      cases hm with
      | head => exact ms0 A B C 0 0 0
      | tail _ x => exact nomatch x) pp (k1 p) (k2 p) (k1_nn p) (k2_nn p) R
  have B' : ratO.le (ratR.mul (k1 p) (ratR.mul (GaussLoss.pr ratR (fun m => ratR.add (du (T + T) μ m) (fo ratR)) (flat (sh (en2 ((p + 1) * g)) (ms ratR A B C)) ((p + 1) * g))) (ratR.mul (ratR.add (du (T + T) μ (ms ratR A B C 0 0 0)) (fo ratR)) ratR.one)))
      (ratR.mul (ratR.mul (k2 p) (TwGroup.pw ratR (ratR.add ratR.one c) 1)) (ratR.mul (GaussLoss.pr ratR (du (T + T) μ) (flat (sh (en2 ((p + 1) * g)) (ms ratR A B C)) ((p + 1) * g))) (ratR.mul (du (T + T) μ (ms ratR A B C 0 0 0)) ratR.one))) := BB
  have pe : TwGroup.pw ratR (ratR.add ratR.one c) 1 = ratR.add ratR.one c := ratR.one_mul _
  rw [pe] at B'
  refine of_cert ratR ratO _ _ _ (to_sub ratR ratO _ _ B') ?_
  generalize GaussLoss.pr ratR (du (T + T) μ) (flat (sh (en2 ((p + 1) * g)) (ms ratR A B C)) ((p + 1) * g)) = x1
  generalize GaussLoss.pr ratR (fun m => ratR.add (du (T + T) μ m) (fo ratR)) (flat (sh (en2 ((p + 1) * g)) (ms ratR A B C)) ((p + 1) * g)) = x2
  generalize du (T + T) μ (ms ratR A B C 0 0 0) = x3
  generalize fo ratR = x4
  lib_ring

/-- the masses of the numbered modes -/
def mk (j : Nat) (s1 s2 s3 : Nat → Q) (κ : Nat → Sum (Pt (j + 1) × (Pt (j + 1) × Pt (j + 1))) (Pt (j + 1) × (Pt (j + 1) × Pt (j + 1)))) (k : Nat) : Q :=
  mm (RingDir.qm j s1) (mm (RingDir.qm j s2) (RingDir.qm j s3)) (pl (κ k))

/-- **the ratio for the numbered modes** -/
theorem num_r (j p g T : Nat) (hH : nj j 1 = (p + 1) * g) (hT : 4 * g + 4 * g ≤ T) (s1 s2 s3 : Nat → Q) (D1 : RingDir.Dn j s1) (D2 : RingDir.Dn j s2) (D3 : RingDir.Dn j s3)
    (μ c : Q) (hμ : YMChain.Pos ratR ratO μ) (c0 : ratO.le ratR.zero c) (hc : ratO.le (fo ratR) (ratR.mul c (ratR.mul (ratR.mul (cN ratR (T + T)) (cN ratR (T + T))) μ))) (V : Nat)
    (κ : Nat → Sum (Pt (j + 1) × (Pt (j + 1) × Pt (j + 1))) (Pt (j + 1) × (Pt (j + 1) × Pt (j + 1)))) (κ' : Sum (Pt (j + 1) × (Pt (j + 1) × Pt (j + 1))) (Pt (j + 1) × (Pt (j + 1) × Pt (j + 1))) → Nat)
    (hV : V = nj (j + 1) (nj (j + 1) (nj (j + 1) 1)) + nj (j + 1) (nj (j + 1) (nj (j + 1) 1)))
    (hN : Nm' (sd (sp (ps (j + 1)) (sp (ps (j + 1)) (ps (j + 1)))) (sp (ps (j + 1)) (sp (ps (j + 1)) (ps (j + 1))))) V κ κ') :
    ratO.le (ratR.mul (ratR.mul (k1 p) (k1 p)) (PivGau.pr (fun k => ratR.add (du (T + T) μ (mk j s1 s2 s3 κ k)) (fo ratR)) V))
      (ratR.mul (ratR.mul (ratR.mul (k2 p) (ratR.add ratR.one c)) (ratR.mul (k2 p) (ratR.add ratR.one c))) (PivGau.pr (fun k => du (T + T) μ (mk j s1 s2 s3 κ k)) V)) := by
  have hg : 0 < (p + 1) * g := by
    rw [← hH]
    exact OnePt.nj_1 j
  have g0 : 0 < g := by
    cases g with
    | zero =>
      rw [Nat.mul_zero] at hg
      exact absurd hg (Nat.lt_irrefl 0)
    | succ g => exact Nat.succ_pos g
  have tp : 0 < T + T := by
    have a : 0 < 4 * g + 4 * g := Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le g0 (Nat.le_of_eq (Nat.one_mul g).symm)) (Nat.le_trans (Nat.mul_le_mul_right g (Nat.succ_le_succ (Nat.zero_le 3))) (Nat.le_add_right _ _))
    exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le a hT) (Nat.le_add_right T T)
  have dp := fun a b c => du_p (T + T) tp μ hμ _ (ms0 s1 s2 s3 a b c)
  have a := ProdNum.slice_pr j (fun m => ratR.add (du (T + T) μ m) (fo ratR)) s1 s2 s3 (fun a b c => by
    have x := dp a b c
    refine ⟨nn_add ratR ratO _ _ x.1 fo_p.1, fun z => fo_p.2 (ratO.le_antisymm _ _ (of_cert ratR ratO _ _ _ x.1 ?_) fo_p.1)⟩
    refine Eq.trans (b := ratR.add (du (T + T) μ (ms ratR s1 s2 s3 a b c)) (ratR.neg (ratR.add (du (T + T) μ (ms ratR s1 s2 s3 a b c)) (fo ratR)))) (by lib_ring) ?_
    have z' : ratR.add (du (T + T) μ (ms ratR s1 s2 s3 a b c)) (fo ratR) = ratR.zero := z
    rw [z']
    lib_ring) V κ κ' hV hN
  have b := ProdNum.slice_pr j (du (T + T) μ) s1 s2 s3 dp V κ κ' hV hN
  unfold mk
  rw [a, b]
  unfold RingDir.Dn at D1 D2 D3
  rw [hH] at D1 D2 D3 ⊢
  have L := list_r p g T hT hg s1 s2 s3 D1 D2 D3 μ c hμ c0 hc
  have x0 : ratO.le ratR.zero (ratR.mul (k1 p) (ratR.mul (ratR.add (du (T + T) μ (ms ratR s1 s2 s3 0 0 0)) (fo ratR)) (GaussLoss.pr ratR (fun m => ratR.add (du (T + T) μ m) (fo ratR)) (flat (sh (en2 ((p + 1) * g)) (ms ratR s1 s2 s3)) ((p + 1) * g))))) := by
    refine ratO.mul_nonneg _ _ (k1_nn p) (ratO.mul_nonneg _ _ (nn_add ratR ratO _ _ (dp 0 0 0).1 fo_p.1) (GaussLoss.pr_nn ratR ratO o1 _ _ (fun m hm => ?_)))
    exact nn_add ratR ratO _ _ (du_p (T + T) tp μ hμ m (fl_pos s1 s2 s3 ((p + 1) * g) hg D1 D2 D3 ((p + 1) * g) (Nat.le_refl _) m hm).1).1 fo_p.1
  have M := TwGroup.mul2 ratR ratO _ _ _ _ x0 x0 L L
  refine of_cert ratR ratO _ _ _ (to_sub ratR ratO _ _ M) ?_
  generalize GaussLoss.pr ratR (du (T + T) μ) (flat (sh (en2 ((p + 1) * g)) (ms ratR s1 s2 s3)) ((p + 1) * g)) = x1
  generalize GaussLoss.pr ratR (fun m => ratR.add (du (T + T) μ m) (fo ratR)) (flat (sh (en2 ((p + 1) * g)) (ms ratR s1 s2 s3)) ((p + 1) * g)) = x2
  generalize du (T + T) μ (ms ratR s1 s2 s3 0 0 0) = x3
  generalize fo ratR = x4
  generalize k1 p = x5
  generalize k2 p = x6
  lib_ring

end ModeRat
#print axioms ModeRat.o1
#print axioms ModeRat.k1_nn
#print axioms ModeRat.k2_nn
#print axioms ModeRat.fo_p
#print axioms ModeRat.du_p
#print axioms ModeRat.lp_pos
#print axioms ModeRat.fl_pos
#print axioms ModeRat.ms0
#print axioms ModeRat.list_r
#print axioms ModeRat.num_r
